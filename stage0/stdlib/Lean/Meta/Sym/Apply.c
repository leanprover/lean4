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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_get(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Pattern_unify_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_instantiateLevelParams(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
size_t lean_array_size(lean_object*);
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
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Sym_mkPatternFromExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Meta_Sym_mkPatternFromDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__0;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_mkBackwardRuleFromExpr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0_value),((lean_object*)&l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "rule is not applicable to goal"};
static const lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1;
static const lean_string_object l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "rule:"};
static const lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_x_24_) == 0)
{
lean_object* v___x_25_; 
v___x_25_ = lean_box(0);
return v___x_25_;
}
else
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
static lean_object* _init_l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__0(void){
_start:
{
lean_object* v___x_35_; lean_object* v_dummy_36_; 
v___x_35_ = lean_box(0);
v_dummy_36_ = l_Lean_Expr_sort___override(v___x_35_);
return v_dummy_36_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg(lean_object* v_args_37_, lean_object* v_pattern_38_, lean_object* v_offset_39_, lean_object* v_upperBound_40_, lean_object* v___y_41_, lean_object* v_a_42_, lean_object* v_b_43_){
_start:
{
lean_object* v_a_45_; lean_object* v___y_50_; uint8_t v___x_53_; 
v___x_53_ = lean_nat_dec_lt(v_a_42_, v_upperBound_40_);
if (v___x_53_ == 0)
{
lean_dec(v_a_42_);
lean_dec(v_offset_39_);
return v_b_43_;
}
else
{
lean_object* v___x_54_; 
v___x_54_ = l_Lean_instInhabitedExpr;
if (lean_obj_tag(v___y_41_) == 1)
{
lean_object* v_val_58_; lean_object* v___x_59_; uint8_t v___x_60_; 
v_val_58_ = lean_ctor_get(v___y_41_, 0);
v___x_59_ = lean_array_get_size(v_val_58_);
v___x_60_ = lean_nat_dec_lt(v_a_42_, v___x_59_);
if (v___x_60_ == 0)
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = lean_box(0);
lean_inc(v_offset_39_);
v___x_62_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(v___x_54_, v_args_37_, v_a_42_, v_pattern_38_, v_offset_39_, v_b_43_, v___x_61_);
v___y_50_ = v___x_62_;
goto v___jp_49_;
}
else
{
lean_object* v___x_63_; uint8_t v_isProof_64_; 
v___x_63_ = lean_array_fget_borrowed(v_val_58_, v_a_42_);
v_isProof_64_ = lean_ctor_get_uint8(v___x_63_, 0);
if (v_isProof_64_ == 0)
{
goto v___jp_55_;
}
else
{
lean_object* v___x_65_; uint8_t v___x_66_; 
v___x_65_ = lean_unsigned_to_nat(0u);
v___x_66_ = lean_nat_dec_eq(v_offset_39_, v___x_65_);
if (v___x_66_ == 0)
{
v_a_45_ = v_b_43_;
goto v___jp_44_;
}
else
{
lean_object* v___x_67_; uint8_t v___x_68_; 
v___x_67_ = lean_array_get_borrowed(v___x_54_, v_args_37_, v_a_42_);
v___x_68_ = l_Lean_Expr_isBVar(v___x_67_);
if (v___x_68_ == 0)
{
v_a_45_ = v_b_43_;
goto v___jp_44_;
}
else
{
goto v___jp_55_;
}
}
}
}
}
else
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = lean_box(0);
lean_inc(v_offset_39_);
v___x_70_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(v___x_54_, v_args_37_, v_a_42_, v_pattern_38_, v_offset_39_, v_b_43_, v___x_69_);
v___y_50_ = v___x_70_;
goto v___jp_49_;
}
v___jp_55_:
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = lean_box(0);
lean_inc(v_offset_39_);
v___x_57_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(v___x_54_, v_args_37_, v_a_42_, v_pattern_38_, v_offset_39_, v_b_43_, v___x_56_);
v___y_50_ = v___x_57_;
goto v___jp_49_;
}
}
v___jp_44_:
{
lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_46_ = lean_unsigned_to_nat(1u);
v___x_47_ = lean_nat_add(v_a_42_, v___x_46_);
lean_dec(v_a_42_);
v_a_42_ = v___x_47_;
v_b_43_ = v_a_45_;
goto _start;
}
v___jp_49_:
{
if (lean_obj_tag(v___y_50_) == 0)
{
lean_object* v_a_51_; 
lean_dec(v_a_42_);
lean_dec(v_offset_39_);
v_a_51_ = lean_ctor_get(v___y_50_, 0);
lean_inc(v_a_51_);
lean_dec_ref_known(v___y_50_, 1);
return v_a_51_;
}
else
{
lean_object* v_a_52_; 
v_a_52_ = lean_ctor_get(v___y_50_, 0);
lean_inc(v_a_52_);
lean_dec_ref_known(v___y_50_, 1);
v_a_45_ = v_a_52_;
goto v___jp_44_;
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
lean_dec_ref(v_e_81_);
return v_found_83_;
}
else
{
switch(lean_obj_tag(v_e_81_))
{
case 0:
{
lean_object* v_deBruijnIndex_92_; uint8_t v___x_93_; 
v_deBruijnIndex_92_ = lean_ctor_get(v_e_81_, 0);
lean_inc(v_deBruijnIndex_92_);
lean_dec_ref_known(v_e_81_, 1);
v___x_93_ = lean_nat_dec_le(v_offset_82_, v_deBruijnIndex_92_);
if (v___x_93_ == 0)
{
lean_dec(v_deBruijnIndex_92_);
lean_dec(v_offset_82_);
return v_found_83_;
}
else
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_94_ = lean_array_get_size(v_found_83_);
v___x_95_ = lean_nat_sub(v_deBruijnIndex_92_, v_offset_82_);
lean_dec(v_offset_82_);
lean_dec(v_deBruijnIndex_92_);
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
lean_object* v_f_101_; lean_object* v_dummy_102_; lean_object* v_nargs_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v_args_107_; lean_object* v___y_109_; lean_object* v___x_114_; 
v_f_101_ = l_Lean_Expr_getAppFn(v_e_81_);
v_dummy_102_ = lean_obj_once(&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__0, &l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__0_once, _init_l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__0);
v_nargs_103_ = l_Lean_Expr_getAppNumArgs(v_e_81_);
lean_inc(v_nargs_103_);
v___x_104_ = lean_mk_array(v_nargs_103_, v_dummy_102_);
v___x_105_ = lean_unsigned_to_nat(1u);
v___x_106_ = lean_nat_sub(v_nargs_103_, v___x_105_);
lean_dec(v_nargs_103_);
v_args_107_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_81_, v___x_104_, v___x_106_);
v___x_114_ = l_Lean_Expr_constName_x3f(v_f_101_);
if (lean_obj_tag(v___x_114_) == 0)
{
lean_object* v___x_115_; 
v___x_115_ = lean_box(0);
v___y_109_ = v___x_115_;
goto v___jp_108_;
}
else
{
lean_object* v_val_116_; lean_object* v_fnInfos_117_; lean_object* v___x_118_; 
v_val_116_ = lean_ctor_get(v___x_114_, 0);
lean_inc(v_val_116_);
lean_dec_ref_known(v___x_114_, 1);
v_fnInfos_117_ = lean_ctor_get(v_pattern_80_, 4);
v___x_118_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___redArg(v_val_116_, v_fnInfos_117_);
lean_dec(v_val_116_);
v___y_109_ = v___x_118_;
goto v___jp_108_;
}
v___jp_108_:
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v_found_112_; lean_object* v___x_113_; 
v___x_110_ = lean_array_get_size(v_args_107_);
v___x_111_ = lean_unsigned_to_nat(0u);
lean_inc(v_offset_82_);
v_found_112_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(v_pattern_80_, v_f_101_, v_offset_82_, v_found_83_);
v___x_113_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg(v_args_107_, v_pattern_80_, v_offset_82_, v___x_110_, v___y_109_, v___x_111_, v_found_112_);
lean_dec(v___y_109_);
lean_dec_ref(v_args_107_);
return v___x_113_;
}
}
case 7:
{
lean_object* v_binderType_119_; lean_object* v_body_120_; 
v_binderType_119_ = lean_ctor_get(v_e_81_, 1);
lean_inc_ref(v_binderType_119_);
v_body_120_ = lean_ctor_get(v_e_81_, 2);
lean_inc_ref(v_body_120_);
lean_dec_ref_known(v_e_81_, 3);
v_d_85_ = v_binderType_119_;
v_b_86_ = v_body_120_;
goto v___jp_84_;
}
case 6:
{
lean_object* v_binderType_121_; lean_object* v_body_122_; 
v_binderType_121_ = lean_ctor_get(v_e_81_, 1);
lean_inc_ref(v_binderType_121_);
v_body_122_ = lean_ctor_get(v_e_81_, 2);
lean_inc_ref(v_body_122_);
lean_dec_ref_known(v_e_81_, 3);
v_d_85_ = v_binderType_121_;
v_b_86_ = v_body_122_;
goto v___jp_84_;
}
case 10:
{
lean_object* v_expr_123_; 
v_expr_123_ = lean_ctor_get(v_e_81_, 1);
lean_inc_ref(v_expr_123_);
lean_dec_ref_known(v_e_81_, 2);
v_e_81_ = v_expr_123_;
goto _start;
}
case 8:
{
lean_object* v___x_125_; lean_object* v___x_126_; 
lean_dec_ref_known(v_e_81_, 4);
lean_dec_ref(v_found_83_);
lean_dec(v_offset_82_);
v___x_125_ = lean_obj_once(&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4, &l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4_once, _init_l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4);
v___x_126_ = l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2(v___x_125_);
return v___x_126_;
}
case 11:
{
lean_object* v___x_127_; lean_object* v___x_128_; 
lean_dec_ref_known(v_e_81_, 3);
lean_dec_ref(v_found_83_);
lean_dec(v_offset_82_);
v___x_127_ = lean_obj_once(&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4, &l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4_once, _init_l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4);
v___x_128_ = l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2(v___x_127_);
return v___x_128_;
}
default: 
{
lean_dec(v_offset_82_);
lean_dec_ref(v_e_81_);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(lean_object* v___x_129_, lean_object* v_args_130_, lean_object* v_a_131_, lean_object* v_pattern_132_, lean_object* v_offset_133_, lean_object* v_b_134_, lean_object* v_____r_135_){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_136_ = lean_array_get_borrowed(v___x_129_, v_args_130_, v_a_131_);
lean_inc(v___x_136_);
v___x_137_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(v_pattern_132_, v___x_136_, v_offset_133_, v_b_134_);
v___x_138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_138_, 0, v___x_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0___boxed(lean_object* v___x_139_, lean_object* v_args_140_, lean_object* v_a_141_, lean_object* v_pattern_142_, lean_object* v_offset_143_, lean_object* v_b_144_, lean_object* v_____r_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(v___x_139_, v_args_140_, v_a_141_, v_pattern_142_, v_offset_143_, v_b_144_, v_____r_145_);
lean_dec_ref(v_pattern_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_args_140_);
lean_dec_ref(v___x_139_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___boxed(lean_object* v_args_147_, lean_object* v_pattern_148_, lean_object* v_offset_149_, lean_object* v_upperBound_150_, lean_object* v___y_151_, lean_object* v_a_152_, lean_object* v_b_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg(v_args_147_, v_pattern_148_, v_offset_149_, v_upperBound_150_, v___y_151_, v_a_152_, v_b_153_);
lean_dec(v___y_151_);
lean_dec(v_upperBound_150_);
lean_dec_ref(v_pattern_148_);
lean_dec_ref(v_args_147_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___boxed(lean_object* v_pattern_155_, lean_object* v_e_156_, lean_object* v_offset_157_, lean_object* v_found_158_){
_start:
{
lean_object* v_res_159_; 
v_res_159_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(v_pattern_155_, v_e_156_, v_offset_157_, v_found_158_);
lean_dec_ref(v_pattern_155_);
return v_res_159_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0(lean_object* v_args_160_, lean_object* v_pattern_161_, lean_object* v_offset_162_, lean_object* v_upperBound_163_, lean_object* v___y_164_, lean_object* v_inst_165_, lean_object* v_R_166_, lean_object* v_a_167_, lean_object* v_b_168_, lean_object* v_c_169_){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg(v_args_160_, v_pattern_161_, v_offset_162_, v_upperBound_163_, v___y_164_, v_a_167_, v_b_168_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___boxed(lean_object* v_args_171_, lean_object* v_pattern_172_, lean_object* v_offset_173_, lean_object* v_upperBound_174_, lean_object* v___y_175_, lean_object* v_inst_176_, lean_object* v_R_177_, lean_object* v_a_178_, lean_object* v_b_179_, lean_object* v_c_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0(v_args_171_, v_pattern_172_, v_offset_173_, v_upperBound_174_, v___y_175_, v_inst_176_, v_R_177_, v_a_178_, v_b_179_, v_c_180_);
lean_dec(v___y_175_);
lean_dec(v_upperBound_174_);
lean_dec_ref(v_pattern_172_);
lean_dec_ref(v_args_171_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1(lean_object* v_00_u03b2_182_, lean_object* v_a_183_, lean_object* v_x_184_){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___redArg(v_a_183_, v_x_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___boxed(lean_object* v_00_u03b2_186_, lean_object* v_a_187_, lean_object* v_x_188_){
_start:
{
lean_object* v_res_189_; 
v_res_189_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1(v_00_u03b2_186_, v_a_187_, v_x_188_);
lean_dec(v_x_188_);
lean_dec(v_a_187_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4(size_t v_sz_190_, size_t v_i_191_, lean_object* v_bs_192_){
_start:
{
uint8_t v___x_193_; 
v___x_193_ = lean_usize_dec_lt(v_i_191_, v_sz_190_);
if (v___x_193_ == 0)
{
return v_bs_192_;
}
else
{
lean_object* v_v_194_; uint8_t v_isInstance_195_; lean_object* v___x_196_; lean_object* v_bs_x27_197_; size_t v___x_198_; size_t v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v_v_194_ = lean_array_uget_borrowed(v_bs_192_, v_i_191_);
v_isInstance_195_ = lean_ctor_get_uint8(v_v_194_, 1);
v___x_196_ = lean_unsigned_to_nat(0u);
v_bs_x27_197_ = lean_array_uset(v_bs_192_, v_i_191_, v___x_196_);
v___x_198_ = ((size_t)1ULL);
v___x_199_ = lean_usize_add(v_i_191_, v___x_198_);
v___x_200_ = lean_box(v_isInstance_195_);
v___x_201_ = lean_array_uset(v_bs_x27_197_, v_i_191_, v___x_200_);
v_i_191_ = v___x_199_;
v_bs_192_ = v___x_201_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4___boxed(lean_object* v_sz_203_, lean_object* v_i_204_, lean_object* v_bs_205_){
_start:
{
size_t v_sz_boxed_206_; size_t v_i_boxed_207_; lean_object* v_res_208_; 
v_sz_boxed_206_ = lean_unbox_usize(v_sz_203_);
lean_dec(v_sz_203_);
v_i_boxed_207_ = lean_unbox_usize(v_i_204_);
lean_dec(v_i_204_);
v_res_208_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4(v_sz_boxed_206_, v_i_boxed_207_, v_bs_205_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(size_t v_sz_212_, size_t v_i_213_, lean_object* v_bs_214_){
_start:
{
uint8_t v___x_215_; 
v___x_215_ = lean_usize_dec_lt(v_i_213_, v_sz_212_);
if (v___x_215_ == 0)
{
return v_bs_214_;
}
else
{
lean_object* v_auxPrefix_216_; lean_object* v___x_217_; lean_object* v_bs_x27_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; size_t v___x_222_; size_t v___x_223_; lean_object* v___x_224_; 
v_auxPrefix_216_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___closed__1));
v___x_217_ = lean_unsigned_to_nat(0u);
v_bs_x27_218_ = lean_array_uset(v_bs_214_, v_i_213_, v___x_217_);
v___x_219_ = lean_usize_to_nat(v_i_213_);
v___x_220_ = l_Lean_Name_num___override(v_auxPrefix_216_, v___x_219_);
v___x_221_ = l_Lean_mkFVar(v___x_220_);
v___x_222_ = ((size_t)1ULL);
v___x_223_ = lean_usize_add(v_i_213_, v___x_222_);
v___x_224_ = lean_array_uset(v_bs_x27_218_, v_i_213_, v___x_221_);
v_i_213_ = v___x_223_;
v_bs_214_ = v___x_224_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___boxed(lean_object* v_sz_226_, lean_object* v_i_227_, lean_object* v_bs_228_){
_start:
{
size_t v_sz_boxed_229_; size_t v_i_boxed_230_; lean_object* v_res_231_; 
v_sz_boxed_229_ = lean_unbox_usize(v_sz_226_);
lean_dec(v_sz_226_);
v_i_boxed_230_ = lean_unbox_usize(v_i_227_);
lean_dec(v_i_227_);
v_res_231_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(v_sz_boxed_229_, v_i_boxed_230_, v_bs_228_);
return v_res_231_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg(lean_object* v_upperBound_232_, lean_object* v_found_233_, lean_object* v_argTypes_234_, lean_object* v___x_235_, lean_object* v_next_236_, lean_object* v_upperBound_237_, lean_object* v_a_238_, uint8_t v_b_239_){
_start:
{
uint8_t v_a_241_; uint8_t v___x_245_; 
v___x_245_ = lean_nat_dec_lt(v_a_238_, v_upperBound_232_);
if (v___x_245_ == 0)
{
lean_dec(v_a_238_);
return v_b_239_;
}
else
{
uint8_t v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; uint8_t v___x_249_; 
v___x_246_ = 0;
v___x_247_ = lean_box(v___x_246_);
v___x_248_ = lean_array_get(v___x_247_, v_found_233_, v_a_238_);
lean_dec(v___x_247_);
v___x_249_ = lean_unbox(v___x_248_);
lean_dec(v___x_248_);
if (v___x_249_ == 0)
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_250_ = l_Lean_instInhabitedExpr;
v___x_251_ = lean_array_get_borrowed(v___x_250_, v_argTypes_234_, v_a_238_);
v___x_252_ = l_Lean_Expr_fvarId_x21(v___x_235_);
v___x_253_ = l_Lean_Expr_containsFVar(v___x_251_, v___x_252_);
lean_dec(v___x_252_);
if (v___x_253_ == 0)
{
v_a_241_ = v_b_239_;
goto v___jp_240_;
}
else
{
uint8_t v___x_254_; 
lean_dec(v_a_238_);
v___x_254_ = lean_nat_dec_lt(v_next_236_, v_upperBound_237_);
return v___x_254_;
}
}
else
{
v_a_241_ = v_b_239_;
goto v___jp_240_;
}
}
v___jp_240_:
{
lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_242_ = lean_unsigned_to_nat(1u);
v___x_243_ = lean_nat_add(v_a_238_, v___x_242_);
lean_dec(v_a_238_);
v_a_238_ = v___x_243_;
v_b_239_ = v_a_241_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg___boxed(lean_object* v_upperBound_255_, lean_object* v_found_256_, lean_object* v_argTypes_257_, lean_object* v___x_258_, lean_object* v_next_259_, lean_object* v_upperBound_260_, lean_object* v_a_261_, lean_object* v_b_262_){
_start:
{
uint8_t v_b_boxed_263_; uint8_t v_res_264_; lean_object* v_r_265_; 
v_b_boxed_263_ = lean_unbox(v_b_262_);
v_res_264_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg(v_upperBound_255_, v_found_256_, v_argTypes_257_, v___x_258_, v_next_259_, v_upperBound_260_, v_a_261_, v_b_boxed_263_);
lean_dec(v_upperBound_260_);
lean_dec(v_next_259_);
lean_dec_ref(v___x_258_);
lean_dec_ref(v_argTypes_257_);
lean_dec_ref(v_found_256_);
lean_dec(v_upperBound_255_);
v_r_265_ = lean_box(v_res_264_);
return v_r_265_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(lean_object* v_upperBound_266_, lean_object* v_found_267_, lean_object* v_numArgs_268_, lean_object* v_auxVars_269_, lean_object* v_argTypes_270_, lean_object* v_a_271_, lean_object* v_b_272_){
_start:
{
lean_object* v_a_274_; uint8_t v___x_278_; 
v___x_278_ = lean_nat_dec_lt(v_a_271_, v_upperBound_266_);
if (v___x_278_ == 0)
{
lean_dec(v_a_271_);
return v_b_272_;
}
else
{
lean_object* v_fst_279_; lean_object* v_snd_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_305_; 
v_fst_279_ = lean_ctor_get(v_b_272_, 0);
v_snd_280_ = lean_ctor_get(v_b_272_, 1);
v_isSharedCheck_305_ = !lean_is_exclusive(v_b_272_);
if (v_isSharedCheck_305_ == 0)
{
v___x_282_ = v_b_272_;
v_isShared_283_ = v_isSharedCheck_305_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_snd_280_);
lean_inc(v_fst_279_);
lean_dec(v_b_272_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_305_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
uint8_t v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_284_ = 0;
v___x_285_ = lean_box(v___x_284_);
v___x_286_ = lean_array_get(v___x_285_, v_found_267_, v_a_271_);
lean_dec(v___x_285_);
v___x_287_ = lean_unbox(v___x_286_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; uint8_t v___x_292_; uint8_t v___x_293_; 
v___x_288_ = l_Lean_instInhabitedExpr;
v___x_289_ = lean_unsigned_to_nat(1u);
v___x_290_ = lean_nat_add(v_a_271_, v___x_289_);
v___x_291_ = lean_array_get_borrowed(v___x_288_, v_auxVars_269_, v_a_271_);
v___x_292_ = lean_unbox(v___x_286_);
lean_dec(v___x_286_);
v___x_293_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg(v_numArgs_268_, v_found_267_, v_argTypes_270_, v___x_291_, v_a_271_, v_upperBound_266_, v___x_290_, v___x_292_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_296_; 
lean_inc(v_a_271_);
v___x_294_ = lean_array_push(v_snd_280_, v_a_271_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 1, v___x_294_);
v___x_296_ = v___x_282_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_fst_279_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v___x_294_);
v___x_296_ = v_reuseFailAlloc_297_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
v_a_274_ = v___x_296_;
goto v___jp_273_;
}
}
else
{
lean_object* v___x_298_; lean_object* v___x_300_; 
lean_inc(v_a_271_);
v___x_298_ = lean_array_push(v_fst_279_, v_a_271_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 0, v___x_298_);
v___x_300_ = v___x_282_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_298_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_snd_280_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
v_a_274_ = v___x_300_;
goto v___jp_273_;
}
}
}
else
{
lean_object* v___x_303_; 
lean_dec(v___x_286_);
if (v_isShared_283_ == 0)
{
v___x_303_ = v___x_282_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_fst_279_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_snd_280_);
v___x_303_ = v_reuseFailAlloc_304_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
v_a_274_ = v___x_303_;
goto v___jp_273_;
}
}
}
}
v___jp_273_:
{
lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_275_ = lean_unsigned_to_nat(1u);
v___x_276_ = lean_nat_add(v_a_271_, v___x_275_);
lean_dec(v_a_271_);
v_a_271_ = v___x_276_;
v_b_272_ = v_a_274_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg___boxed(lean_object* v_upperBound_306_, lean_object* v_found_307_, lean_object* v_numArgs_308_, lean_object* v_auxVars_309_, lean_object* v_argTypes_310_, lean_object* v_a_311_, lean_object* v_b_312_){
_start:
{
lean_object* v_res_313_; 
v_res_313_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(v_upperBound_306_, v_found_307_, v_numArgs_308_, v_auxVars_309_, v_argTypes_310_, v_a_311_, v_b_312_);
lean_dec_ref(v_argTypes_310_);
lean_dec_ref(v_auxVars_309_);
lean_dec(v_numArgs_308_);
lean_dec_ref(v_found_307_);
lean_dec(v_upperBound_306_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(lean_object* v_auxVars_314_, size_t v_sz_315_, size_t v_i_316_, lean_object* v_bs_317_){
_start:
{
uint8_t v___x_318_; 
v___x_318_ = lean_usize_dec_lt(v_i_316_, v_sz_315_);
if (v___x_318_ == 0)
{
return v_bs_317_;
}
else
{
lean_object* v___x_319_; lean_object* v_v_320_; lean_object* v_bs_x27_321_; lean_object* v___x_322_; lean_object* v___x_323_; size_t v___x_324_; size_t v___x_325_; lean_object* v___x_326_; 
v___x_319_ = lean_unsigned_to_nat(0u);
v_v_320_ = lean_array_uget(v_bs_317_, v_i_316_);
v_bs_x27_321_ = lean_array_uset(v_bs_317_, v_i_316_, v___x_319_);
v___x_322_ = lean_usize_to_nat(v_i_316_);
v___x_323_ = lean_expr_instantiate_rev_range(v_v_320_, v___x_319_, v___x_322_, v_auxVars_314_);
lean_dec(v___x_322_);
lean_dec(v_v_320_);
v___x_324_ = ((size_t)1ULL);
v___x_325_ = lean_usize_add(v_i_316_, v___x_324_);
v___x_326_ = lean_array_uset(v_bs_x27_321_, v_i_316_, v___x_323_);
v_i_316_ = v___x_325_;
v_bs_317_ = v___x_326_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg___boxed(lean_object* v_auxVars_328_, lean_object* v_sz_329_, lean_object* v_i_330_, lean_object* v_bs_331_){
_start:
{
size_t v_sz_boxed_332_; size_t v_i_boxed_333_; lean_object* v_res_334_; 
v_sz_boxed_332_ = lean_unbox_usize(v_sz_329_);
lean_dec(v_sz_329_);
v_i_boxed_333_ = lean_unbox_usize(v_i_330_);
lean_dec(v_i_330_);
v_res_334_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(v_auxVars_328_, v_sz_boxed_332_, v_i_boxed_333_, v_bs_331_);
lean_dec_ref(v_auxVars_328_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(lean_object* v_pattern_339_){
_start:
{
lean_object* v_varTypes_340_; lean_object* v_varInfos_x3f_341_; lean_object* v_pattern_342_; lean_object* v_numArgs_343_; lean_object* v___y_345_; 
v_varTypes_340_ = lean_ctor_get(v_pattern_339_, 1);
lean_inc_ref(v_varTypes_340_);
v_varInfos_x3f_341_ = lean_ctor_get(v_pattern_339_, 2);
v_pattern_342_ = lean_ctor_get(v_pattern_339_, 3);
lean_inc_ref(v_pattern_342_);
v_numArgs_343_ = lean_array_get_size(v_varTypes_340_);
if (lean_obj_tag(v_varInfos_x3f_341_) == 1)
{
lean_object* v_val_358_; size_t v_sz_359_; size_t v___x_360_; lean_object* v___x_361_; 
v_val_358_ = lean_ctor_get(v_varInfos_x3f_341_, 0);
v_sz_359_ = lean_array_size(v_val_358_);
v___x_360_ = ((size_t)0ULL);
lean_inc(v_val_358_);
v___x_361_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4(v_sz_359_, v___x_360_, v_val_358_);
v___y_345_ = v___x_361_;
goto v___jp_344_;
}
else
{
uint8_t v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_362_ = 0;
v___x_363_ = lean_box(v___x_362_);
v___x_364_ = lean_mk_array(v_numArgs_343_, v___x_363_);
v___y_345_ = v___x_364_;
goto v___jp_344_;
}
v___jp_344_:
{
size_t v_sz_346_; size_t v___x_347_; lean_object* v_auxVars_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v_found_351_; lean_object* v_argTypes_352_; lean_object* v___x_353_; lean_object* v_fst_354_; lean_object* v_snd_355_; lean_object* v___x_356_; lean_object* v___x_357_; 
v_sz_346_ = lean_array_size(v_varTypes_340_);
v___x_347_ = ((size_t)0ULL);
lean_inc_ref(v_varTypes_340_);
v_auxVars_348_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(v_sz_346_, v___x_347_, v_varTypes_340_);
v___x_349_ = lean_unsigned_to_nat(0u);
v___x_350_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__1));
v_found_351_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(v_pattern_339_, v_pattern_342_, v___x_349_, v___y_345_);
lean_dec_ref(v_pattern_339_);
v_argTypes_352_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(v_auxVars_348_, v_sz_346_, v___x_347_, v_varTypes_340_);
v___x_353_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(v_numArgs_343_, v_found_351_, v_numArgs_343_, v_auxVars_348_, v_argTypes_352_, v___x_349_, v___x_350_);
lean_dec_ref(v_argTypes_352_);
lean_dec_ref(v_auxVars_348_);
lean_dec_ref(v_found_351_);
v_fst_354_ = lean_ctor_get(v___x_353_, 0);
lean_inc(v_fst_354_);
v_snd_355_ = lean_ctor_get(v___x_353_, 1);
lean_inc(v_snd_355_);
lean_dec_ref(v___x_353_);
v___x_356_ = l_Array_append___redArg(v_snd_355_, v_fst_354_);
lean_dec(v_fst_354_);
v___x_357_ = lean_array_to_list(v___x_356_);
return v___x_357_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0(lean_object* v_as_365_, size_t v_sz_366_, size_t v_i_367_, lean_object* v_bs_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(v_sz_366_, v_i_367_, v_bs_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___boxed(lean_object* v_as_370_, lean_object* v_sz_371_, lean_object* v_i_372_, lean_object* v_bs_373_){
_start:
{
size_t v_sz_boxed_374_; size_t v_i_boxed_375_; lean_object* v_res_376_; 
v_sz_boxed_374_ = lean_unbox_usize(v_sz_371_);
lean_dec(v_sz_371_);
v_i_boxed_375_ = lean_unbox_usize(v_i_372_);
lean_dec(v_i_372_);
v_res_376_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0(v_as_370_, v_sz_boxed_374_, v_i_boxed_375_, v_bs_373_);
lean_dec_ref(v_as_370_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1(lean_object* v_auxVars_377_, lean_object* v_as_378_, size_t v_sz_379_, size_t v_i_380_, lean_object* v_bs_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(v_auxVars_377_, v_sz_379_, v_i_380_, v_bs_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___boxed(lean_object* v_auxVars_383_, lean_object* v_as_384_, lean_object* v_sz_385_, lean_object* v_i_386_, lean_object* v_bs_387_){
_start:
{
size_t v_sz_boxed_388_; size_t v_i_boxed_389_; lean_object* v_res_390_; 
v_sz_boxed_388_ = lean_unbox_usize(v_sz_385_);
lean_dec(v_sz_385_);
v_i_boxed_389_ = lean_unbox_usize(v_i_386_);
lean_dec(v_i_386_);
v_res_390_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1(v_auxVars_383_, v_as_384_, v_sz_boxed_388_, v_i_boxed_389_, v_bs_387_);
lean_dec_ref(v_as_384_);
lean_dec_ref(v_auxVars_383_);
return v_res_390_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2(lean_object* v_upperBound_391_, lean_object* v_found_392_, lean_object* v_argTypes_393_, lean_object* v___x_394_, lean_object* v_next_395_, lean_object* v_upperBound_396_, lean_object* v_inst_397_, lean_object* v_R_398_, lean_object* v_a_399_, uint8_t v_b_400_, lean_object* v_c_401_){
_start:
{
uint8_t v___x_402_; 
v___x_402_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg(v_upperBound_391_, v_found_392_, v_argTypes_393_, v___x_394_, v_next_395_, v_upperBound_396_, v_a_399_, v_b_400_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___boxed(lean_object* v_upperBound_403_, lean_object* v_found_404_, lean_object* v_argTypes_405_, lean_object* v___x_406_, lean_object* v_next_407_, lean_object* v_upperBound_408_, lean_object* v_inst_409_, lean_object* v_R_410_, lean_object* v_a_411_, lean_object* v_b_412_, lean_object* v_c_413_){
_start:
{
uint8_t v_b_boxed_414_; uint8_t v_res_415_; lean_object* v_r_416_; 
v_b_boxed_414_ = lean_unbox(v_b_412_);
v_res_415_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2(v_upperBound_403_, v_found_404_, v_argTypes_405_, v___x_406_, v_next_407_, v_upperBound_408_, v_inst_409_, v_R_410_, v_a_411_, v_b_boxed_414_, v_c_413_);
lean_dec(v_upperBound_408_);
lean_dec(v_next_407_);
lean_dec_ref(v___x_406_);
lean_dec_ref(v_argTypes_405_);
lean_dec_ref(v_found_404_);
lean_dec(v_upperBound_403_);
v_r_416_ = lean_box(v_res_415_);
return v_r_416_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3(lean_object* v_upperBound_417_, lean_object* v_found_418_, lean_object* v_numArgs_419_, lean_object* v_auxVars_420_, lean_object* v_argTypes_421_, lean_object* v_inst_422_, lean_object* v_R_423_, lean_object* v_a_424_, lean_object* v_b_425_, lean_object* v_c_426_){
_start:
{
lean_object* v___x_427_; 
v___x_427_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(v_upperBound_417_, v_found_418_, v_numArgs_419_, v_auxVars_420_, v_argTypes_421_, v_a_424_, v_b_425_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___boxed(lean_object* v_upperBound_428_, lean_object* v_found_429_, lean_object* v_numArgs_430_, lean_object* v_auxVars_431_, lean_object* v_argTypes_432_, lean_object* v_inst_433_, lean_object* v_R_434_, lean_object* v_a_435_, lean_object* v_b_436_, lean_object* v_c_437_){
_start:
{
lean_object* v_res_438_; 
v_res_438_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3(v_upperBound_428_, v_found_429_, v_numArgs_430_, v_auxVars_431_, v_argTypes_432_, v_inst_433_, v_R_434_, v_a_435_, v_b_436_, v_c_437_);
lean_dec_ref(v_argTypes_432_);
lean_dec_ref(v_auxVars_431_);
lean_dec(v_numArgs_430_);
lean_dec_ref(v_found_429_);
lean_dec(v_upperBound_428_);
return v_res_438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromDecl(lean_object* v_declName_439_, lean_object* v_num_x3f_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_){
_start:
{
lean_object* v___x_446_; 
lean_inc(v_declName_439_);
v___x_446_ = l_Lean_Meta_Sym_mkPatternFromDecl(v_declName_439_, v_num_x3f_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_);
if (lean_obj_tag(v___x_446_) == 0)
{
lean_object* v_a_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_458_; 
v_a_447_ = lean_ctor_get(v___x_446_, 0);
v_isSharedCheck_458_ = !lean_is_exclusive(v___x_446_);
if (v_isSharedCheck_458_ == 0)
{
v___x_449_ = v___x_446_;
v_isShared_450_ = v_isSharedCheck_458_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_a_447_);
lean_dec(v___x_446_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_458_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_456_; 
lean_inc(v_a_447_);
v___x_451_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(v_a_447_);
v___x_452_ = lean_box(0);
v___x_453_ = l_Lean_mkConst(v_declName_439_, v___x_452_);
v___x_454_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_454_, 0, v___x_453_);
lean_ctor_set(v___x_454_, 1, v_a_447_);
lean_ctor_set(v___x_454_, 2, v___x_451_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v___x_454_);
v___x_456_ = v___x_449_;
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
lean_object* v_a_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_466_; 
lean_dec(v_declName_439_);
v_a_459_ = lean_ctor_get(v___x_446_, 0);
v_isSharedCheck_466_ = !lean_is_exclusive(v___x_446_);
if (v_isSharedCheck_466_ == 0)
{
v___x_461_ = v___x_446_;
v_isShared_462_ = v_isSharedCheck_466_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_a_459_);
lean_dec(v___x_446_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_466_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_464_; 
if (v_isShared_462_ == 0)
{
v___x_464_ = v___x_461_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v_a_459_);
v___x_464_ = v_reuseFailAlloc_465_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
return v___x_464_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromDecl___boxed(lean_object* v_declName_467_, lean_object* v_num_x3f_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l_Lean_Meta_Sym_mkBackwardRuleFromDecl(v_declName_467_, v_num_x3f_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_);
lean_dec(v_a_472_);
lean_dec_ref(v_a_471_);
lean_dec(v_a_470_);
lean_dec_ref(v_a_469_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_mkBackwardRuleFromExpr_spec__0(lean_object* v_a_475_, lean_object* v_a_476_){
_start:
{
if (lean_obj_tag(v_a_475_) == 0)
{
lean_object* v___x_477_; 
v___x_477_ = l_List_reverse___redArg(v_a_476_);
return v___x_477_;
}
else
{
lean_object* v_head_478_; lean_object* v_tail_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_488_; 
v_head_478_ = lean_ctor_get(v_a_475_, 0);
v_tail_479_ = lean_ctor_get(v_a_475_, 1);
v_isSharedCheck_488_ = !lean_is_exclusive(v_a_475_);
if (v_isSharedCheck_488_ == 0)
{
v___x_481_ = v_a_475_;
v_isShared_482_ = v_isSharedCheck_488_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_tail_479_);
lean_inc(v_head_478_);
lean_dec(v_a_475_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_488_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_483_; lean_object* v___x_485_; 
v___x_483_ = l_Lean_mkLevelParam(v_head_478_);
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 1, v_a_476_);
lean_ctor_set(v___x_481_, 0, v___x_483_);
v___x_485_ = v___x_481_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v___x_483_);
lean_ctor_set(v_reuseFailAlloc_487_, 1, v_a_476_);
v___x_485_ = v_reuseFailAlloc_487_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
v_a_475_ = v_tail_479_;
v_a_476_ = v___x_485_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromExpr(lean_object* v_e_489_, lean_object* v_levelParams_490_, lean_object* v_num_x3f_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_){
_start:
{
lean_object* v___x_497_; 
lean_inc_ref(v_e_489_);
v___x_497_ = l_Lean_Meta_Sym_mkPatternFromExpr(v_e_489_, v_levelParams_490_, v_num_x3f_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_);
if (lean_obj_tag(v___x_497_) == 0)
{
lean_object* v_a_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_511_; 
v_a_498_ = lean_ctor_get(v___x_497_, 0);
v_isSharedCheck_511_ = !lean_is_exclusive(v___x_497_);
if (v_isSharedCheck_511_ == 0)
{
v___x_500_ = v___x_497_;
v_isShared_501_ = v_isSharedCheck_511_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_a_498_);
lean_dec(v___x_497_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_511_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v_levelParams_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_509_; 
v_levelParams_502_ = lean_ctor_get(v_a_498_, 0);
lean_inc(v_a_498_);
v___x_503_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(v_a_498_);
v___x_504_ = lean_box(0);
lean_inc(v_levelParams_502_);
v___x_505_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_mkBackwardRuleFromExpr_spec__0(v_levelParams_502_, v___x_504_);
v___x_506_ = l_Lean_Expr_instantiateLevelParams(v_e_489_, v_levelParams_490_, v___x_505_);
lean_dec(v___x_505_);
lean_dec_ref(v_e_489_);
v___x_507_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
lean_ctor_set(v___x_507_, 1, v_a_498_);
lean_ctor_set(v___x_507_, 2, v___x_503_);
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 0, v___x_507_);
v___x_509_ = v___x_500_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v___x_507_);
v___x_509_ = v_reuseFailAlloc_510_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
return v___x_509_;
}
}
}
else
{
lean_object* v_a_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_519_; 
lean_dec_ref(v_e_489_);
v_a_512_ = lean_ctor_get(v___x_497_, 0);
v_isSharedCheck_519_ = !lean_is_exclusive(v___x_497_);
if (v_isSharedCheck_519_ == 0)
{
v___x_514_ = v___x_497_;
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_a_512_);
lean_dec(v___x_497_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_517_; 
if (v_isShared_515_ == 0)
{
v___x_517_ = v___x_514_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_a_512_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
return v___x_517_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromExpr___boxed(lean_object* v_e_520_, lean_object* v_levelParams_521_, lean_object* v_num_x3f_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_Lean_Meta_Sym_mkBackwardRuleFromExpr(v_e_520_, v_levelParams_521_, v_num_x3f_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_);
lean_dec(v_a_526_);
lean_dec_ref(v_a_525_);
lean_dec(v_a_524_);
lean_dec_ref(v_a_523_);
lean_dec(v_levelParams_521_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(lean_object* v_expr_529_, lean_object* v_pattern_530_, lean_object* v_result_531_){
_start:
{
if (lean_obj_tag(v_expr_529_) == 4)
{
lean_object* v_us_538_; 
v_us_538_ = lean_ctor_get(v_expr_529_, 1);
if (lean_obj_tag(v_us_538_) == 0)
{
lean_object* v_declName_539_; lean_object* v_us_540_; lean_object* v_args_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
v_declName_539_ = lean_ctor_get(v_expr_529_, 0);
lean_inc(v_declName_539_);
lean_dec_ref_known(v_expr_529_, 2);
v_us_540_ = lean_ctor_get(v_result_531_, 0);
lean_inc(v_us_540_);
v_args_541_ = lean_ctor_get(v_result_531_, 1);
lean_inc_ref(v_args_541_);
lean_dec_ref(v_result_531_);
v___x_542_ = l_Lean_mkConst(v_declName_539_, v_us_540_);
v___x_543_ = l_Lean_mkAppN(v___x_542_, v_args_541_);
lean_dec_ref(v_args_541_);
return v___x_543_;
}
else
{
goto v___jp_532_;
}
}
else
{
goto v___jp_532_;
}
v___jp_532_:
{
lean_object* v_levelParams_533_; lean_object* v_us_534_; lean_object* v_args_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
v_levelParams_533_ = lean_ctor_get(v_pattern_530_, 0);
v_us_534_ = lean_ctor_get(v_result_531_, 0);
lean_inc(v_us_534_);
v_args_535_ = lean_ctor_get(v_result_531_, 1);
lean_inc_ref(v_args_535_);
lean_dec_ref(v_result_531_);
v___x_536_ = l_Lean_Expr_instantiateLevelParams(v_expr_529_, v_levelParams_533_, v_us_534_);
lean_dec(v_us_534_);
lean_dec_ref(v_expr_529_);
v___x_537_ = l_Lean_mkAppN(v___x_536_, v_args_535_);
lean_dec_ref(v_args_535_);
return v___x_537_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue___boxed(lean_object* v_expr_544_, lean_object* v_pattern_545_, lean_object* v_result_546_){
_start:
{
lean_object* v_res_547_; 
v_res_547_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(v_expr_544_, v_pattern_545_, v_result_546_);
lean_dec_ref(v_pattern_545_);
return v_res_547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl(lean_object* v_x_548_){
_start:
{
lean_object* v___x_549_; 
v___x_549_ = lean_obj_tag_nat(v_x_548_);
return v___x_549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl___boxed(lean_object* v_x_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl(v_x_550_);
lean_dec(v_x_550_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(lean_object* v_t_552_, lean_object* v_k_553_){
_start:
{
if (lean_obj_tag(v_t_552_) == 0)
{
return v_k_553_;
}
else
{
lean_object* v_mvarIds_554_; lean_object* v___x_555_; 
v_mvarIds_554_ = lean_ctor_get(v_t_552_, 0);
lean_inc(v_mvarIds_554_);
lean_dec_ref_known(v_t_552_, 1);
v___x_555_ = lean_apply_1(v_k_553_, v_mvarIds_554_);
return v___x_555_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim(lean_object* v_motive_556_, lean_object* v_ctorIdx_557_, lean_object* v_t_558_, lean_object* v_h_559_, lean_object* v_k_560_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_558_, v_k_560_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim___boxed(lean_object* v_motive_562_, lean_object* v_ctorIdx_563_, lean_object* v_t_564_, lean_object* v_h_565_, lean_object* v_k_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = l_Lean_Meta_Sym_ApplyResult_ctorElim(v_motive_562_, v_ctorIdx_563_, v_t_564_, v_h_565_, v_k_566_);
lean_dec(v_ctorIdx_563_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_failed_elim___redArg(lean_object* v_t_568_, lean_object* v_failed_569_){
_start:
{
lean_object* v___x_570_; 
v___x_570_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_568_, v_failed_569_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_failed_elim(lean_object* v_motive_571_, lean_object* v_t_572_, lean_object* v_h_573_, lean_object* v_failed_574_){
_start:
{
lean_object* v___x_575_; 
v___x_575_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_572_, v_failed_574_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_goals_elim___redArg(lean_object* v_t_576_, lean_object* v_goals_577_){
_start:
{
lean_object* v___x_578_; 
v___x_578_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_576_, v_goals_577_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_goals_elim(lean_object* v_motive_579_, lean_object* v_t_580_, lean_object* v_h_581_, lean_object* v_goals_582_){
_start:
{
lean_object* v___x_583_; 
v___x_583_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_580_, v_goals_582_);
return v___x_583_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_keys_584_, lean_object* v_i_585_, lean_object* v_k_586_){
_start:
{
lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_587_ = lean_array_get_size(v_keys_584_);
v___x_588_ = lean_nat_dec_lt(v_i_585_, v___x_587_);
if (v___x_588_ == 0)
{
lean_dec(v_i_585_);
return v___x_588_;
}
else
{
lean_object* v_k_x27_589_; uint8_t v___x_590_; 
v_k_x27_589_ = lean_array_fget_borrowed(v_keys_584_, v_i_585_);
v___x_590_ = l_Lean_instBEqMVarId_beq(v_k_586_, v_k_x27_589_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_591_ = lean_unsigned_to_nat(1u);
v___x_592_ = lean_nat_add(v_i_585_, v___x_591_);
lean_dec(v_i_585_);
v_i_585_ = v___x_592_;
goto _start;
}
else
{
lean_dec(v_i_585_);
return v___x_588_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_keys_594_, lean_object* v_i_595_, lean_object* v_k_596_){
_start:
{
uint8_t v_res_597_; lean_object* v_r_598_; 
v_res_597_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_594_, v_i_595_, v_k_596_);
lean_dec(v_k_596_);
lean_dec_ref(v_keys_594_);
v_r_598_ = lean_box(v_res_597_);
return v_r_598_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_x_599_, size_t v_x_600_, lean_object* v_x_601_){
_start:
{
if (lean_obj_tag(v_x_599_) == 0)
{
lean_object* v_es_602_; lean_object* v___x_603_; size_t v___x_604_; size_t v___x_605_; lean_object* v_j_606_; lean_object* v___x_607_; 
v_es_602_ = lean_ctor_get(v_x_599_, 0);
v___x_603_ = lean_box(2);
v___x_604_ = ((size_t)31ULL);
v___x_605_ = lean_usize_land(v_x_600_, v___x_604_);
v_j_606_ = lean_usize_to_nat(v___x_605_);
v___x_607_ = lean_array_get_borrowed(v___x_603_, v_es_602_, v_j_606_);
lean_dec(v_j_606_);
switch(lean_obj_tag(v___x_607_))
{
case 0:
{
lean_object* v_key_608_; uint8_t v___x_609_; 
v_key_608_ = lean_ctor_get(v___x_607_, 0);
v___x_609_ = l_Lean_instBEqMVarId_beq(v_x_601_, v_key_608_);
return v___x_609_;
}
case 1:
{
lean_object* v_node_610_; size_t v___x_611_; size_t v___x_612_; 
v_node_610_ = lean_ctor_get(v___x_607_, 0);
v___x_611_ = ((size_t)5ULL);
v___x_612_ = lean_usize_shift_right(v_x_600_, v___x_611_);
v_x_599_ = v_node_610_;
v_x_600_ = v___x_612_;
goto _start;
}
default: 
{
uint8_t v___x_614_; 
v___x_614_ = 0;
return v___x_614_;
}
}
}
else
{
lean_object* v_ks_615_; lean_object* v___x_616_; uint8_t v___x_617_; 
v_ks_615_ = lean_ctor_get(v_x_599_, 0);
v___x_616_ = lean_unsigned_to_nat(0u);
v___x_617_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_ks_615_, v___x_616_, v_x_601_);
return v___x_617_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_618_, lean_object* v_x_619_, lean_object* v_x_620_){
_start:
{
size_t v_x_932__boxed_621_; uint8_t v_res_622_; lean_object* v_r_623_; 
v_x_932__boxed_621_ = lean_unbox_usize(v_x_619_);
lean_dec(v_x_619_);
v_res_622_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_618_, v_x_932__boxed_621_, v_x_620_);
lean_dec(v_x_620_);
lean_dec_ref(v_x_618_);
v_r_623_ = lean_box(v_res_622_);
return v_r_623_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(lean_object* v_x_624_, lean_object* v_x_625_){
_start:
{
uint64_t v___x_626_; size_t v___x_627_; uint8_t v___x_628_; 
v___x_626_ = l_Lean_instHashableMVarId_hash(v_x_625_);
v___x_627_ = lean_uint64_to_usize(v___x_626_);
v___x_628_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_624_, v___x_627_, v_x_625_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_629_, lean_object* v_x_630_){
_start:
{
uint8_t v_res_631_; lean_object* v_r_632_; 
v_res_631_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_x_629_, v_x_630_);
lean_dec(v_x_630_);
lean_dec_ref(v_x_629_);
v_r_632_ = lean_box(v_res_631_);
return v_r_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(lean_object* v_mvarId_633_, lean_object* v___y_634_){
_start:
{
lean_object* v___x_636_; lean_object* v_mctx_637_; lean_object* v_eAssignment_638_; uint8_t v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_636_ = lean_st_ref_get(v___y_634_);
v_mctx_637_ = lean_ctor_get(v___x_636_, 0);
lean_inc_ref(v_mctx_637_);
lean_dec(v___x_636_);
v_eAssignment_638_ = lean_ctor_get(v_mctx_637_, 8);
lean_inc_ref(v_eAssignment_638_);
lean_dec_ref(v_mctx_637_);
v___x_639_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_eAssignment_638_, v_mvarId_633_);
lean_dec_ref(v_eAssignment_638_);
v___x_640_ = lean_box(v___x_639_);
v___x_641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_641_, 0, v___x_640_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg___boxed(lean_object* v_mvarId_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_642_, v___y_643_);
lean_dec(v___y_643_);
lean_dec(v_mvarId_642_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(lean_object* v_arg_646_, lean_object* v_mvarCounter_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_){
_start:
{
if (lean_obj_tag(v_arg_646_) == 2)
{
lean_object* v_mvarId_653_; lean_object* v___x_654_; lean_object* v_a_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_685_; 
v_mvarId_653_ = lean_ctor_get(v_arg_646_, 0);
lean_inc(v_mvarId_653_);
lean_dec_ref_known(v_arg_646_, 1);
v___x_654_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_653_, v_a_649_);
v_a_655_ = lean_ctor_get(v___x_654_, 0);
v_isSharedCheck_685_ = !lean_is_exclusive(v___x_654_);
if (v_isSharedCheck_685_ == 0)
{
v___x_657_ = v___x_654_;
v_isShared_658_ = v_isSharedCheck_685_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_a_655_);
lean_dec(v___x_654_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_685_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_659_; 
lean_inc(v_mvarId_653_);
v___x_659_ = l_Lean_MVarId_getDecl(v_mvarId_653_, v_a_648_, v_a_649_, v_a_650_, v_a_651_);
if (lean_obj_tag(v___x_659_) == 0)
{
lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_676_; 
v_a_660_ = lean_ctor_get(v___x_659_, 0);
v_isSharedCheck_676_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_676_ == 0)
{
v___x_662_ = v___x_659_;
v_isShared_663_ = v_isSharedCheck_676_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_dec(v___x_659_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_676_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
uint8_t v___x_669_; 
v___x_669_ = lean_unbox(v_a_655_);
lean_dec(v_a_655_);
if (v___x_669_ == 0)
{
lean_object* v_index_670_; uint8_t v___x_671_; 
v_index_670_ = lean_ctor_get(v_a_660_, 6);
lean_inc(v_index_670_);
lean_dec(v_a_660_);
v___x_671_ = lean_nat_dec_lt(v_index_670_, v_mvarCounter_647_);
lean_dec(v_index_670_);
if (v___x_671_ == 0)
{
lean_object* v___x_672_; lean_object* v___x_674_; 
lean_del_object(v___x_662_);
v___x_672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_672_, 0, v_mvarId_653_);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 0, v___x_672_);
v___x_674_ = v___x_657_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_672_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
return v___x_674_;
}
}
else
{
lean_del_object(v___x_657_);
lean_dec(v_mvarId_653_);
goto v___jp_664_;
}
}
else
{
lean_dec(v_a_660_);
lean_del_object(v___x_657_);
lean_dec(v_mvarId_653_);
goto v___jp_664_;
}
v___jp_664_:
{
lean_object* v___x_665_; lean_object* v___x_667_; 
v___x_665_ = lean_box(0);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 0, v___x_665_);
v___x_667_ = v___x_662_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_665_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
}
}
else
{
lean_object* v_a_677_; lean_object* v___x_679_; uint8_t v_isShared_680_; uint8_t v_isSharedCheck_684_; 
lean_del_object(v___x_657_);
lean_dec(v_a_655_);
lean_dec(v_mvarId_653_);
v_a_677_ = lean_ctor_get(v___x_659_, 0);
v_isSharedCheck_684_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_684_ == 0)
{
v___x_679_ = v___x_659_;
v_isShared_680_ = v_isSharedCheck_684_;
goto v_resetjp_678_;
}
else
{
lean_inc(v_a_677_);
lean_dec(v___x_659_);
v___x_679_ = lean_box(0);
v_isShared_680_ = v_isSharedCheck_684_;
goto v_resetjp_678_;
}
v_resetjp_678_:
{
lean_object* v___x_682_; 
if (v_isShared_680_ == 0)
{
v___x_682_ = v___x_679_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v_a_677_);
v___x_682_ = v_reuseFailAlloc_683_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
return v___x_682_;
}
}
}
}
}
else
{
lean_object* v___x_686_; lean_object* v___x_687_; 
lean_dec_ref(v_arg_646_);
v___x_686_ = lean_box(0);
v___x_687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_687_, 0, v___x_686_);
return v___x_687_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f___boxed(lean_object* v_arg_688_, lean_object* v_mvarCounter_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(v_arg_688_, v_mvarCounter_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec(v_a_691_);
lean_dec_ref(v_a_690_);
lean_dec(v_mvarCounter_689_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0(lean_object* v_mvarId_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_){
_start:
{
lean_object* v___x_702_; 
v___x_702_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_696_, v___y_698_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___boxed(lean_object* v_mvarId_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
lean_object* v_res_709_; 
v_res_709_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0(v_mvarId_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
lean_dec(v_mvarId_703_);
return v_res_709_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0(lean_object* v_00_u03b2_710_, lean_object* v_x_711_, lean_object* v_x_712_){
_start:
{
uint8_t v___x_713_; 
v___x_713_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_x_711_, v_x_712_);
return v___x_713_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_714_, lean_object* v_x_715_, lean_object* v_x_716_){
_start:
{
uint8_t v_res_717_; lean_object* v_r_718_; 
v_res_717_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0(v_00_u03b2_714_, v_x_715_, v_x_716_);
lean_dec(v_x_716_);
lean_dec_ref(v_x_715_);
v_r_718_ = lean_box(v_res_717_);
return v_r_718_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_719_, lean_object* v_x_720_, size_t v_x_721_, lean_object* v_x_722_){
_start:
{
uint8_t v___x_723_; 
v___x_723_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_720_, v_x_721_, v_x_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_724_, lean_object* v_x_725_, lean_object* v_x_726_, lean_object* v_x_727_){
_start:
{
size_t v_x_1096__boxed_728_; uint8_t v_res_729_; lean_object* v_r_730_; 
v_x_1096__boxed_728_ = lean_unbox_usize(v_x_726_);
lean_dec(v_x_726_);
v_res_729_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1(v_00_u03b2_724_, v_x_725_, v_x_1096__boxed_728_, v_x_727_);
lean_dec(v_x_727_);
lean_dec_ref(v_x_725_);
v_r_730_ = lean_box(v_res_729_);
return v_r_730_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_731_, lean_object* v_keys_732_, lean_object* v_vals_733_, lean_object* v_heq_734_, lean_object* v_i_735_, lean_object* v_k_736_){
_start:
{
uint8_t v___x_737_; 
v___x_737_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_732_, v_i_735_, v_k_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_738_, lean_object* v_keys_739_, lean_object* v_vals_740_, lean_object* v_heq_741_, lean_object* v_i_742_, lean_object* v_k_743_){
_start:
{
uint8_t v_res_744_; lean_object* v_r_745_; 
v_res_744_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_738_, v_keys_739_, v_vals_740_, v_heq_741_, v_i_742_, v_k_743_);
lean_dec(v_k_743_);
lean_dec_ref(v_vals_740_);
lean_dec_ref(v_keys_739_);
v_r_745_ = lean_box(v_res_744_);
return v_r_745_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(lean_object* v_mvarCounter_746_, lean_object* v_as_747_, size_t v_i_748_, size_t v_stop_749_, lean_object* v_b_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
lean_object* v_a_757_; uint8_t v___x_761_; 
v___x_761_ = lean_usize_dec_eq(v_i_748_, v_stop_749_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_762_ = lean_array_uget_borrowed(v_as_747_, v_i_748_);
lean_inc(v___x_762_);
v___x_763_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(v___x_762_, v_mvarCounter_746_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
if (lean_obj_tag(v___x_763_) == 0)
{
lean_object* v_a_764_; 
v_a_764_ = lean_ctor_get(v___x_763_, 0);
lean_inc(v_a_764_);
lean_dec_ref_known(v___x_763_, 1);
if (lean_obj_tag(v_a_764_) == 0)
{
v_a_757_ = v_b_750_;
goto v___jp_756_;
}
else
{
lean_object* v_val_765_; lean_object* v___x_766_; 
v_val_765_ = lean_ctor_get(v_a_764_, 0);
lean_inc(v_val_765_);
lean_dec_ref_known(v_a_764_, 1);
v___x_766_ = lean_array_push(v_b_750_, v_val_765_);
v_a_757_ = v___x_766_;
goto v___jp_756_;
}
}
else
{
lean_object* v_a_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_774_; 
lean_dec_ref(v_b_750_);
v_a_767_ = lean_ctor_get(v___x_763_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v___x_763_);
if (v_isSharedCheck_774_ == 0)
{
v___x_769_ = v___x_763_;
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_a_767_);
lean_dec(v___x_763_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_772_; 
if (v_isShared_770_ == 0)
{
v___x_772_ = v___x_769_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_a_767_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
}
}
else
{
lean_object* v___x_775_; 
v___x_775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_775_, 0, v_b_750_);
return v___x_775_;
}
v___jp_756_:
{
size_t v___x_758_; size_t v___x_759_; 
v___x_758_ = ((size_t)1ULL);
v___x_759_ = lean_usize_add(v_i_748_, v___x_758_);
v_i_748_ = v___x_759_;
v_b_750_ = v_a_757_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg___boxed(lean_object* v_mvarCounter_776_, lean_object* v_as_777_, lean_object* v_i_778_, lean_object* v_stop_779_, lean_object* v_b_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_){
_start:
{
size_t v_i_boxed_786_; size_t v_stop_boxed_787_; lean_object* v_res_788_; 
v_i_boxed_786_ = lean_unbox_usize(v_i_778_);
lean_dec(v_i_778_);
v_stop_boxed_787_ = lean_unbox_usize(v_stop_779_);
lean_dec(v_stop_779_);
v_res_788_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_776_, v_as_777_, v_i_boxed_786_, v_stop_boxed_787_, v_b_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
lean_dec(v___y_782_);
lean_dec_ref(v___y_781_);
lean_dec_ref(v_as_777_);
lean_dec(v_mvarCounter_776_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(lean_object* v_mvarCounter_791_, lean_object* v_as_792_, lean_object* v_start_793_, lean_object* v_stop_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v___x_802_; uint8_t v___x_803_; 
v___x_802_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0));
v___x_803_ = lean_nat_dec_lt(v_start_793_, v_stop_794_);
if (v___x_803_ == 0)
{
lean_object* v___x_804_; 
v___x_804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_804_, 0, v___x_802_);
return v___x_804_;
}
else
{
lean_object* v___x_805_; uint8_t v___x_806_; 
v___x_805_ = lean_array_get_size(v_as_792_);
v___x_806_ = lean_nat_dec_le(v_stop_794_, v___x_805_);
if (v___x_806_ == 0)
{
uint8_t v___x_807_; 
v___x_807_ = lean_nat_dec_lt(v_start_793_, v___x_805_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; 
v___x_808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_808_, 0, v___x_802_);
return v___x_808_;
}
else
{
size_t v___x_809_; size_t v___x_810_; lean_object* v___x_811_; 
v___x_809_ = lean_usize_of_nat(v_start_793_);
v___x_810_ = lean_usize_of_nat(v___x_805_);
v___x_811_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_791_, v_as_792_, v___x_809_, v___x_810_, v___x_802_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
return v___x_811_;
}
}
else
{
size_t v___x_812_; size_t v___x_813_; lean_object* v___x_814_; 
v___x_812_ = lean_usize_of_nat(v_start_793_);
v___x_813_ = lean_usize_of_nat(v_stop_794_);
v___x_814_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_791_, v_as_792_, v___x_812_, v___x_813_, v___x_802_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
return v___x_814_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___boxed(lean_object* v_mvarCounter_815_, lean_object* v_as_816_, lean_object* v_start_817_, lean_object* v_stop_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
lean_object* v_res_826_; 
v_res_826_ = l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(v_mvarCounter_815_, v_as_816_, v_start_817_, v_stop_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_);
lean_dec(v___y_824_);
lean_dec_ref(v___y_823_);
lean_dec(v___y_822_);
lean_dec_ref(v___y_821_);
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
lean_dec(v_stop_818_);
lean_dec(v_start_817_);
lean_dec_ref(v_as_816_);
lean_dec(v_mvarCounter_815_);
return v_res_826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(size_t v_sz_827_, size_t v_i_828_, lean_object* v_bs_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
uint8_t v___x_835_; 
v___x_835_ = lean_usize_dec_lt(v_i_828_, v_sz_827_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; 
v___x_836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_836_, 0, v_bs_829_);
return v___x_836_;
}
else
{
lean_object* v_v_837_; lean_object* v___x_838_; lean_object* v_bs_x27_839_; lean_object* v___x_840_; 
v_v_837_ = lean_array_uget(v_bs_829_, v_i_828_);
v___x_838_ = lean_unsigned_to_nat(0u);
v_bs_x27_839_ = lean_array_uset(v_bs_829_, v_i_828_, v___x_838_);
v___x_840_ = l_Lean_MVarId_getDecl(v_v_837_, v___y_830_, v___y_831_, v___y_832_, v___y_833_);
if (lean_obj_tag(v___x_840_) == 0)
{
lean_object* v_a_841_; lean_object* v_type_842_; size_t v___x_843_; size_t v___x_844_; lean_object* v___x_845_; 
v_a_841_ = lean_ctor_get(v___x_840_, 0);
lean_inc(v_a_841_);
lean_dec_ref_known(v___x_840_, 1);
v_type_842_ = lean_ctor_get(v_a_841_, 2);
lean_inc_ref(v_type_842_);
lean_dec(v_a_841_);
v___x_843_ = ((size_t)1ULL);
v___x_844_ = lean_usize_add(v_i_828_, v___x_843_);
v___x_845_ = lean_array_uset(v_bs_x27_839_, v_i_828_, v_type_842_);
v_i_828_ = v___x_844_;
v_bs_829_ = v___x_845_;
goto _start;
}
else
{
lean_object* v_a_847_; lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_854_; 
lean_dec_ref(v_bs_x27_839_);
v_a_847_ = lean_ctor_get(v___x_840_, 0);
v_isSharedCheck_854_ = !lean_is_exclusive(v___x_840_);
if (v_isSharedCheck_854_ == 0)
{
v___x_849_ = v___x_840_;
v_isShared_850_ = v_isSharedCheck_854_;
goto v_resetjp_848_;
}
else
{
lean_inc(v_a_847_);
lean_dec(v___x_840_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_854_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v___x_852_; 
if (v_isShared_850_ == 0)
{
v___x_852_ = v___x_849_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v_a_847_);
v___x_852_ = v_reuseFailAlloc_853_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
return v___x_852_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg___boxed(lean_object* v_sz_855_, lean_object* v_i_856_, lean_object* v_bs_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
size_t v_sz_boxed_863_; size_t v_i_boxed_864_; lean_object* v_res_865_; 
v_sz_boxed_863_ = lean_unbox_usize(v_sz_855_);
lean_dec(v_sz_855_);
v_i_boxed_864_ = lean_unbox_usize(v_i_856_);
lean_dec(v_i_856_);
v_res_865_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_boxed_863_, v_i_boxed_864_, v_bs_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_);
lean_dec(v___y_861_);
lean_dec_ref(v___y_860_);
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
return v_res_865_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0(lean_object* v_a_866_, lean_object* v_x_867_){
_start:
{
uint8_t v___x_868_; 
v___x_868_ = l_Lean_instBEqMVarId_beq(v_x_867_, v_a_866_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0___boxed(lean_object* v_a_869_, lean_object* v_x_870_){
_start:
{
uint8_t v_res_871_; lean_object* v_r_872_; 
v_res_871_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0(v_a_869_, v_x_870_);
lean_dec(v_x_870_);
lean_dec(v_a_869_);
v_r_872_ = lean_box(v_res_871_);
return v_r_872_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(lean_object* v_a_873_, lean_object* v_as_874_, size_t v_i_875_, size_t v_stop_876_){
_start:
{
uint8_t v___x_877_; 
v___x_877_ = lean_usize_dec_eq(v_i_875_, v_stop_876_);
if (v___x_877_ == 0)
{
lean_object* v___f_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; 
lean_inc(v_a_873_);
v___f_878_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_878_, 0, v_a_873_);
v___x_879_ = lean_array_uget_borrowed(v_as_874_, v_i_875_);
v___x_880_ = lean_box(0);
lean_inc(v___x_879_);
v___x_881_ = l_Lean_FindMVar_main(v___f_878_, v___x_879_, v___x_880_);
if (lean_obj_tag(v___x_881_) == 0)
{
size_t v___x_882_; size_t v___x_883_; 
v___x_882_ = ((size_t)1ULL);
v___x_883_ = lean_usize_add(v_i_875_, v___x_882_);
v_i_875_ = v___x_883_;
goto _start;
}
else
{
uint8_t v___x_885_; 
lean_dec_ref_known(v___x_881_, 1);
lean_dec(v_a_873_);
v___x_885_ = 1;
return v___x_885_;
}
}
else
{
uint8_t v___x_886_; 
lean_dec(v_a_873_);
v___x_886_ = 0;
return v___x_886_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___boxed(lean_object* v_a_887_, lean_object* v_as_888_, lean_object* v_i_889_, lean_object* v_stop_890_){
_start:
{
size_t v_i_boxed_891_; size_t v_stop_boxed_892_; uint8_t v_res_893_; lean_object* v_r_894_; 
v_i_boxed_891_ = lean_unbox_usize(v_i_889_);
lean_dec(v_i_889_);
v_stop_boxed_892_ = lean_unbox_usize(v_stop_890_);
lean_dec(v_stop_890_);
v_res_893_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(v_a_887_, v_as_888_, v_i_boxed_891_, v_stop_boxed_892_);
lean_dec_ref(v_as_888_);
v_r_894_ = lean_box(v_res_893_);
return v_r_894_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(lean_object* v_a_895_, lean_object* v_as_896_, size_t v_sz_897_, size_t v_i_898_, lean_object* v_b_899_){
_start:
{
lean_object* v_a_902_; uint8_t v___x_906_; 
v___x_906_ = lean_usize_dec_lt(v_i_898_, v_sz_897_);
if (v___x_906_ == 0)
{
lean_object* v___x_907_; 
v___x_907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_907_, 0, v_b_899_);
return v___x_907_;
}
else
{
lean_object* v_fst_908_; lean_object* v_snd_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_927_; 
v_fst_908_ = lean_ctor_get(v_b_899_, 0);
v_snd_909_ = lean_ctor_get(v_b_899_, 1);
v_isSharedCheck_927_ = !lean_is_exclusive(v_b_899_);
if (v_isSharedCheck_927_ == 0)
{
v___x_911_ = v_b_899_;
v_isShared_912_ = v_isSharedCheck_927_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_snd_909_);
lean_inc(v_fst_908_);
lean_dec(v_b_899_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_927_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___x_913_; lean_object* v_a_914_; lean_object* v___x_920_; uint8_t v___x_921_; 
v___x_913_ = lean_unsigned_to_nat(0u);
v_a_914_ = lean_array_uget_borrowed(v_as_896_, v_i_898_);
v___x_920_ = lean_array_get_size(v_a_895_);
v___x_921_ = lean_nat_dec_lt(v___x_913_, v___x_920_);
if (v___x_921_ == 0)
{
goto v___jp_915_;
}
else
{
if (v___x_921_ == 0)
{
goto v___jp_915_;
}
else
{
size_t v___x_922_; size_t v___x_923_; uint8_t v___x_924_; 
v___x_922_ = ((size_t)0ULL);
v___x_923_ = lean_usize_of_nat(v___x_920_);
lean_inc(v_a_914_);
v___x_924_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(v_a_914_, v_a_895_, v___x_922_, v___x_923_);
if (v___x_924_ == 0)
{
goto v___jp_915_;
}
else
{
lean_object* v___x_925_; lean_object* v___x_926_; 
lean_del_object(v___x_911_);
lean_inc(v_a_914_);
v___x_925_ = lean_array_push(v_snd_909_, v_a_914_);
v___x_926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_926_, 0, v_fst_908_);
lean_ctor_set(v___x_926_, 1, v___x_925_);
v_a_902_ = v___x_926_;
goto v___jp_901_;
}
}
}
v___jp_915_:
{
lean_object* v___x_916_; lean_object* v___x_918_; 
lean_inc(v_a_914_);
v___x_916_ = lean_array_push(v_fst_908_, v_a_914_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 0, v___x_916_);
v___x_918_ = v___x_911_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v___x_916_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v_snd_909_);
v___x_918_ = v_reuseFailAlloc_919_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
v_a_902_ = v___x_918_;
goto v___jp_901_;
}
}
}
}
v___jp_901_:
{
size_t v___x_903_; size_t v___x_904_; 
v___x_903_ = ((size_t)1ULL);
v___x_904_ = lean_usize_add(v_i_898_, v___x_903_);
v_i_898_ = v___x_904_;
v_b_899_ = v_a_902_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg___boxed(lean_object* v_a_928_, lean_object* v_as_929_, lean_object* v_sz_930_, lean_object* v_i_931_, lean_object* v_b_932_, lean_object* v___y_933_){
_start:
{
size_t v_sz_boxed_934_; size_t v_i_boxed_935_; lean_object* v_res_936_; 
v_sz_boxed_934_ = lean_unbox_usize(v_sz_930_);
lean_dec(v_sz_930_);
v_i_boxed_935_ = lean_unbox_usize(v_i_931_);
lean_dec(v_i_931_);
v_res_936_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_928_, v_as_929_, v_sz_boxed_934_, v_i_boxed_935_, v_b_932_);
lean_dec_ref(v_as_929_);
lean_dec_ref(v_a_928_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(lean_object* v_args_939_, lean_object* v_mvarCounter_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_){
_start:
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; 
v___x_948_ = lean_unsigned_to_nat(0u);
v___x_949_ = lean_array_get_size(v_args_939_);
v___x_950_ = l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(v_mvarCounter_940_, v_args_939_, v___x_948_, v___x_949_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
if (lean_obj_tag(v___x_950_) == 0)
{
lean_object* v_a_951_; size_t v_sz_952_; size_t v___x_953_; lean_object* v___x_954_; 
v_a_951_ = lean_ctor_get(v___x_950_, 0);
lean_inc_n(v_a_951_, 2);
lean_dec_ref_known(v___x_950_, 1);
v_sz_952_ = lean_array_size(v_a_951_);
v___x_953_ = ((size_t)0ULL);
v___x_954_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_952_, v___x_953_, v_a_951_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
if (lean_obj_tag(v___x_954_) == 0)
{
lean_object* v_a_955_; lean_object* v___x_956_; lean_object* v___x_957_; 
v_a_955_ = lean_ctor_get(v___x_954_, 0);
lean_inc(v_a_955_);
lean_dec_ref_known(v___x_954_, 1);
v___x_956_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___closed__0));
v___x_957_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_955_, v_a_951_, v_sz_952_, v___x_953_, v___x_956_);
lean_dec(v_a_951_);
lean_dec(v_a_955_);
if (lean_obj_tag(v___x_957_) == 0)
{
lean_object* v_a_958_; lean_object* v___x_960_; uint8_t v_isShared_961_; uint8_t v_isSharedCheck_969_; 
v_a_958_ = lean_ctor_get(v___x_957_, 0);
v_isSharedCheck_969_ = !lean_is_exclusive(v___x_957_);
if (v_isSharedCheck_969_ == 0)
{
v___x_960_ = v___x_957_;
v_isShared_961_ = v_isSharedCheck_969_;
goto v_resetjp_959_;
}
else
{
lean_inc(v_a_958_);
lean_dec(v___x_957_);
v___x_960_ = lean_box(0);
v_isShared_961_ = v_isSharedCheck_969_;
goto v_resetjp_959_;
}
v_resetjp_959_:
{
lean_object* v_fst_962_; lean_object* v_snd_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_967_; 
v_fst_962_ = lean_ctor_get(v_a_958_, 0);
lean_inc(v_fst_962_);
v_snd_963_ = lean_ctor_get(v_a_958_, 1);
lean_inc(v_snd_963_);
lean_dec(v_a_958_);
v___x_964_ = l_Array_append___redArg(v_fst_962_, v_snd_963_);
lean_dec(v_snd_963_);
v___x_965_ = lean_array_to_list(v___x_964_);
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 0, v___x_965_);
v___x_967_ = v___x_960_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v___x_965_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
return v___x_967_;
}
}
}
else
{
lean_object* v_a_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_977_; 
v_a_970_ = lean_ctor_get(v___x_957_, 0);
v_isSharedCheck_977_ = !lean_is_exclusive(v___x_957_);
if (v_isSharedCheck_977_ == 0)
{
v___x_972_ = v___x_957_;
v_isShared_973_ = v_isSharedCheck_977_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_a_970_);
lean_dec(v___x_957_);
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
else
{
lean_object* v_a_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_985_; 
lean_dec(v_a_951_);
v_a_978_ = lean_ctor_get(v___x_954_, 0);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_954_);
if (v_isSharedCheck_985_ == 0)
{
v___x_980_ = v___x_954_;
v_isShared_981_ = v_isSharedCheck_985_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_a_978_);
lean_dec(v___x_954_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_985_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_983_; 
if (v_isShared_981_ == 0)
{
v___x_983_ = v___x_980_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_a_978_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
}
else
{
lean_object* v_a_986_; lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_993_; 
v_a_986_ = lean_ctor_get(v___x_950_, 0);
v_isSharedCheck_993_ = !lean_is_exclusive(v___x_950_);
if (v_isSharedCheck_993_ == 0)
{
v___x_988_ = v___x_950_;
v_isShared_989_ = v_isSharedCheck_993_;
goto v_resetjp_987_;
}
else
{
lean_inc(v_a_986_);
lean_dec(v___x_950_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_993_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v___x_991_; 
if (v_isShared_989_ == 0)
{
v___x_991_ = v___x_988_;
goto v_reusejp_990_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v_a_986_);
v___x_991_ = v_reuseFailAlloc_992_;
goto v_reusejp_990_;
}
v_reusejp_990_:
{
return v___x_991_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___boxed(lean_object* v_args_994_, lean_object* v_mvarCounter_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_){
_start:
{
lean_object* v_res_1003_; 
v_res_1003_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(v_args_994_, v_mvarCounter_995_, v_a_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_);
lean_dec(v_a_1001_);
lean_dec_ref(v_a_1000_);
lean_dec(v_a_999_);
lean_dec_ref(v_a_998_);
lean_dec(v_a_997_);
lean_dec_ref(v_a_996_);
lean_dec(v_mvarCounter_995_);
lean_dec_ref(v_args_994_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1(size_t v_sz_1004_, size_t v_i_1005_, lean_object* v_bs_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_1004_, v_i_1005_, v_bs_1006_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___boxed(lean_object* v_sz_1015_, lean_object* v_i_1016_, lean_object* v_bs_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
size_t v_sz_boxed_1025_; size_t v_i_boxed_1026_; lean_object* v_res_1027_; 
v_sz_boxed_1025_ = lean_unbox_usize(v_sz_1015_);
lean_dec(v_sz_1015_);
v_i_boxed_1026_ = lean_unbox_usize(v_i_1016_);
lean_dec(v_i_1016_);
v_res_1027_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1(v_sz_boxed_1025_, v_i_boxed_1026_, v_bs_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_);
lean_dec(v___y_1023_);
lean_dec_ref(v___y_1022_);
lean_dec(v___y_1021_);
lean_dec_ref(v___y_1020_);
lean_dec(v___y_1019_);
lean_dec_ref(v___y_1018_);
return v_res_1027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3(lean_object* v_a_1028_, lean_object* v_as_1029_, size_t v_sz_1030_, size_t v_i_1031_, lean_object* v_b_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
lean_object* v___x_1040_; 
v___x_1040_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_1028_, v_as_1029_, v_sz_1030_, v_i_1031_, v_b_1032_);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___boxed(lean_object* v_a_1041_, lean_object* v_as_1042_, lean_object* v_sz_1043_, lean_object* v_i_1044_, lean_object* v_b_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_){
_start:
{
size_t v_sz_boxed_1053_; size_t v_i_boxed_1054_; lean_object* v_res_1055_; 
v_sz_boxed_1053_ = lean_unbox_usize(v_sz_1043_);
lean_dec(v_sz_1043_);
v_i_boxed_1054_ = lean_unbox_usize(v_i_1044_);
lean_dec(v_i_1044_);
v_res_1055_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3(v_a_1041_, v_as_1042_, v_sz_boxed_1053_, v_i_boxed_1054_, v_b_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_);
lean_dec(v___y_1051_);
lean_dec_ref(v___y_1050_);
lean_dec(v___y_1049_);
lean_dec_ref(v___y_1048_);
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec_ref(v_as_1042_);
lean_dec_ref(v_a_1041_);
return v_res_1055_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0(lean_object* v_mvarCounter_1056_, lean_object* v_as_1057_, size_t v_i_1058_, size_t v_stop_1059_, lean_object* v_b_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_){
_start:
{
lean_object* v___x_1068_; 
v___x_1068_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_1056_, v_as_1057_, v_i_1058_, v_stop_1059_, v_b_1060_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___boxed(lean_object* v_mvarCounter_1069_, lean_object* v_as_1070_, lean_object* v_i_1071_, lean_object* v_stop_1072_, lean_object* v_b_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
size_t v_i_boxed_1081_; size_t v_stop_boxed_1082_; lean_object* v_res_1083_; 
v_i_boxed_1081_ = lean_unbox_usize(v_i_1071_);
lean_dec(v_i_1071_);
v_stop_boxed_1082_ = lean_unbox_usize(v_stop_1072_);
lean_dec(v_stop_1072_);
v_res_1083_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0(v_mvarCounter_1069_, v_as_1070_, v_i_boxed_1081_, v_stop_boxed_1082_, v_b_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
lean_dec_ref(v_as_1070_);
lean_dec(v_mvarCounter_1069_);
return v_res_1083_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0(lean_object* v_x_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_){
_start:
{
lean_object* v___x_1092_; 
lean_inc(v___y_1086_);
lean_inc_ref(v___y_1085_);
v___x_1092_ = lean_apply_7(v_x_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, lean_box(0));
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0___boxed(lean_object* v_x_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
lean_object* v_res_1101_; 
v_res_1101_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0(v_x_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
return v_res_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(lean_object* v_mvarId_1102_, lean_object* v_x_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_){
_start:
{
lean_object* v___f_1111_; lean_object* v___x_1112_; 
lean_inc(v___y_1105_);
lean_inc_ref(v___y_1104_);
v___f_1111_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1111_, 0, v_x_1103_);
lean_closure_set(v___f_1111_, 1, v___y_1104_);
lean_closure_set(v___f_1111_, 2, v___y_1105_);
v___x_1112_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1102_, v___f_1111_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_);
if (lean_obj_tag(v___x_1112_) == 0)
{
return v___x_1112_;
}
else
{
lean_object* v_a_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1120_; 
v_a_1113_ = lean_ctor_get(v___x_1112_, 0);
v_isSharedCheck_1120_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1115_ = v___x_1112_;
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_a_1113_);
lean_dec(v___x_1112_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1116_ == 0)
{
v___x_1118_ = v___x_1115_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_a_1113_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___boxed(lean_object* v_mvarId_1121_, lean_object* v_x_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
lean_object* v_res_1130_; 
v_res_1130_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1121_, v_x_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_);
lean_dec(v___y_1128_);
lean_dec_ref(v___y_1127_);
lean_dec(v___y_1126_);
lean_dec_ref(v___y_1125_);
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
return v_res_1130_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2(lean_object* v_00_u03b1_1131_, lean_object* v_mvarId_1132_, lean_object* v_x_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1132_, v_x_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___boxed(lean_object* v_00_u03b1_1142_, lean_object* v_mvarId_1143_, lean_object* v_x_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2(v_00_u03b1_1142_, v_mvarId_1143_, v_x_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_);
lean_dec(v___y_1150_);
lean_dec_ref(v___y_1149_);
lean_dec(v___y_1148_);
lean_dec_ref(v___y_1147_);
lean_dec(v___y_1146_);
lean_dec_ref(v___y_1145_);
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(lean_object* v_val_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_){
_start:
{
if (lean_obj_tag(v_a_1154_) == 0)
{
lean_object* v___x_1156_; 
v___x_1156_ = l_List_reverse___redArg(v_a_1155_);
return v___x_1156_;
}
else
{
lean_object* v_head_1157_; lean_object* v_tail_1158_; lean_object* v___x_1160_; uint8_t v_isShared_1161_; uint8_t v_isSharedCheck_1170_; 
v_head_1157_ = lean_ctor_get(v_a_1154_, 0);
v_tail_1158_ = lean_ctor_get(v_a_1154_, 1);
v_isSharedCheck_1170_ = !lean_is_exclusive(v_a_1154_);
if (v_isSharedCheck_1170_ == 0)
{
v___x_1160_ = v_a_1154_;
v_isShared_1161_ = v_isSharedCheck_1170_;
goto v_resetjp_1159_;
}
else
{
lean_inc(v_tail_1158_);
lean_inc(v_head_1157_);
lean_dec(v_a_1154_);
v___x_1160_ = lean_box(0);
v_isShared_1161_ = v_isSharedCheck_1170_;
goto v_resetjp_1159_;
}
v_resetjp_1159_:
{
lean_object* v_args_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1167_; 
v_args_1162_ = lean_ctor_get(v_val_1153_, 1);
v___x_1163_ = l_Lean_instInhabitedExpr;
v___x_1164_ = lean_array_get_borrowed(v___x_1163_, v_args_1162_, v_head_1157_);
lean_dec(v_head_1157_);
v___x_1165_ = l_Lean_Expr_mvarId_x21(v___x_1164_);
if (v_isShared_1161_ == 0)
{
lean_ctor_set(v___x_1160_, 1, v_a_1155_);
lean_ctor_set(v___x_1160_, 0, v___x_1165_);
v___x_1167_ = v___x_1160_;
goto v_reusejp_1166_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v___x_1165_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v_a_1155_);
v___x_1167_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1166_;
}
v_reusejp_1166_:
{
v_a_1154_ = v_tail_1158_;
v_a_1155_ = v___x_1167_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1___boxed(lean_object* v_val_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_){
_start:
{
lean_object* v_res_1174_; 
v_res_1174_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(v_val_1171_, v_a_1172_, v_a_1173_);
lean_dec_ref(v_val_1171_);
return v_res_1174_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object* v_x_1175_, lean_object* v_x_1176_, lean_object* v_x_1177_, lean_object* v_x_1178_){
_start:
{
lean_object* v_ks_1179_; lean_object* v_vs_1180_; lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1204_; 
v_ks_1179_ = lean_ctor_get(v_x_1175_, 0);
v_vs_1180_ = lean_ctor_get(v_x_1175_, 1);
v_isSharedCheck_1204_ = !lean_is_exclusive(v_x_1175_);
if (v_isSharedCheck_1204_ == 0)
{
v___x_1182_ = v_x_1175_;
v_isShared_1183_ = v_isSharedCheck_1204_;
goto v_resetjp_1181_;
}
else
{
lean_inc(v_vs_1180_);
lean_inc(v_ks_1179_);
lean_dec(v_x_1175_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1204_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
lean_object* v___x_1184_; uint8_t v___x_1185_; 
v___x_1184_ = lean_array_get_size(v_ks_1179_);
v___x_1185_ = lean_nat_dec_lt(v_x_1176_, v___x_1184_);
if (v___x_1185_ == 0)
{
lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1189_; 
lean_dec(v_x_1176_);
v___x_1186_ = lean_array_push(v_ks_1179_, v_x_1177_);
v___x_1187_ = lean_array_push(v_vs_1180_, v_x_1178_);
if (v_isShared_1183_ == 0)
{
lean_ctor_set(v___x_1182_, 1, v___x_1187_);
lean_ctor_set(v___x_1182_, 0, v___x_1186_);
v___x_1189_ = v___x_1182_;
goto v_reusejp_1188_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v___x_1186_);
lean_ctor_set(v_reuseFailAlloc_1190_, 1, v___x_1187_);
v___x_1189_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1188_;
}
v_reusejp_1188_:
{
return v___x_1189_;
}
}
else
{
lean_object* v_k_x27_1191_; uint8_t v___x_1192_; 
v_k_x27_1191_ = lean_array_fget_borrowed(v_ks_1179_, v_x_1176_);
v___x_1192_ = l_Lean_instBEqMVarId_beq(v_x_1177_, v_k_x27_1191_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1194_; 
if (v_isShared_1183_ == 0)
{
v___x_1194_ = v___x_1182_;
goto v_reusejp_1193_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v_ks_1179_);
lean_ctor_set(v_reuseFailAlloc_1198_, 1, v_vs_1180_);
v___x_1194_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1193_;
}
v_reusejp_1193_:
{
lean_object* v___x_1195_; lean_object* v___x_1196_; 
v___x_1195_ = lean_unsigned_to_nat(1u);
v___x_1196_ = lean_nat_add(v_x_1176_, v___x_1195_);
lean_dec(v_x_1176_);
v_x_1175_ = v___x_1194_;
v_x_1176_ = v___x_1196_;
goto _start;
}
}
else
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1202_; 
v___x_1199_ = lean_array_fset(v_ks_1179_, v_x_1176_, v_x_1177_);
v___x_1200_ = lean_array_fset(v_vs_1180_, v_x_1176_, v_x_1178_);
lean_dec(v_x_1176_);
if (v_isShared_1183_ == 0)
{
lean_ctor_set(v___x_1182_, 1, v___x_1200_);
lean_ctor_set(v___x_1182_, 0, v___x_1199_);
v___x_1202_ = v___x_1182_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1203_; 
v_reuseFailAlloc_1203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1203_, 0, v___x_1199_);
lean_ctor_set(v_reuseFailAlloc_1203_, 1, v___x_1200_);
v___x_1202_ = v_reuseFailAlloc_1203_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
return v___x_1202_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_n_1205_, lean_object* v_k_1206_, lean_object* v_v_1207_){
_start:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = lean_unsigned_to_nat(0u);
v___x_1209_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_n_1205_, v___x_1208_, v_k_1206_, v_v_1207_);
return v___x_1209_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1210_; 
v___x_1210_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(lean_object* v_x_1211_, size_t v_x_1212_, size_t v_x_1213_, lean_object* v_x_1214_, lean_object* v_x_1215_){
_start:
{
if (lean_obj_tag(v_x_1211_) == 0)
{
lean_object* v_es_1216_; size_t v___x_1217_; size_t v___x_1218_; lean_object* v_j_1219_; lean_object* v___x_1220_; uint8_t v___x_1221_; 
v_es_1216_ = lean_ctor_get(v_x_1211_, 0);
v___x_1217_ = ((size_t)31ULL);
v___x_1218_ = lean_usize_land(v_x_1212_, v___x_1217_);
v_j_1219_ = lean_usize_to_nat(v___x_1218_);
v___x_1220_ = lean_array_get_size(v_es_1216_);
v___x_1221_ = lean_nat_dec_lt(v_j_1219_, v___x_1220_);
if (v___x_1221_ == 0)
{
lean_dec(v_j_1219_);
lean_dec(v_x_1215_);
lean_dec(v_x_1214_);
return v_x_1211_;
}
else
{
lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1260_; 
lean_inc_ref(v_es_1216_);
v_isSharedCheck_1260_ = !lean_is_exclusive(v_x_1211_);
if (v_isSharedCheck_1260_ == 0)
{
lean_object* v_unused_1261_; 
v_unused_1261_ = lean_ctor_get(v_x_1211_, 0);
lean_dec(v_unused_1261_);
v___x_1223_ = v_x_1211_;
v_isShared_1224_ = v_isSharedCheck_1260_;
goto v_resetjp_1222_;
}
else
{
lean_dec(v_x_1211_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1260_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v_v_1225_; lean_object* v___x_1226_; lean_object* v_xs_x27_1227_; lean_object* v___y_1229_; 
v_v_1225_ = lean_array_fget(v_es_1216_, v_j_1219_);
v___x_1226_ = lean_box(0);
v_xs_x27_1227_ = lean_array_fset(v_es_1216_, v_j_1219_, v___x_1226_);
switch(lean_obj_tag(v_v_1225_))
{
case 0:
{
lean_object* v_key_1234_; lean_object* v_val_1235_; lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1245_; 
v_key_1234_ = lean_ctor_get(v_v_1225_, 0);
v_val_1235_ = lean_ctor_get(v_v_1225_, 1);
v_isSharedCheck_1245_ = !lean_is_exclusive(v_v_1225_);
if (v_isSharedCheck_1245_ == 0)
{
v___x_1237_ = v_v_1225_;
v_isShared_1238_ = v_isSharedCheck_1245_;
goto v_resetjp_1236_;
}
else
{
lean_inc(v_val_1235_);
lean_inc(v_key_1234_);
lean_dec(v_v_1225_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1245_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
uint8_t v___x_1239_; 
v___x_1239_ = l_Lean_instBEqMVarId_beq(v_x_1214_, v_key_1234_);
if (v___x_1239_ == 0)
{
lean_object* v___x_1240_; lean_object* v___x_1241_; 
lean_del_object(v___x_1237_);
v___x_1240_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1234_, v_val_1235_, v_x_1214_, v_x_1215_);
v___x_1241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1241_, 0, v___x_1240_);
v___y_1229_ = v___x_1241_;
goto v___jp_1228_;
}
else
{
lean_object* v___x_1243_; 
lean_dec(v_val_1235_);
lean_dec(v_key_1234_);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 1, v_x_1215_);
lean_ctor_set(v___x_1237_, 0, v_x_1214_);
v___x_1243_ = v___x_1237_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v_x_1214_);
lean_ctor_set(v_reuseFailAlloc_1244_, 1, v_x_1215_);
v___x_1243_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
v___y_1229_ = v___x_1243_;
goto v___jp_1228_;
}
}
}
}
case 1:
{
lean_object* v_node_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1258_; 
v_node_1246_ = lean_ctor_get(v_v_1225_, 0);
v_isSharedCheck_1258_ = !lean_is_exclusive(v_v_1225_);
if (v_isSharedCheck_1258_ == 0)
{
v___x_1248_ = v_v_1225_;
v_isShared_1249_ = v_isSharedCheck_1258_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_node_1246_);
lean_dec(v_v_1225_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1258_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
size_t v___x_1250_; size_t v___x_1251_; size_t v___x_1252_; size_t v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1256_; 
v___x_1250_ = ((size_t)5ULL);
v___x_1251_ = lean_usize_shift_right(v_x_1212_, v___x_1250_);
v___x_1252_ = ((size_t)1ULL);
v___x_1253_ = lean_usize_add(v_x_1213_, v___x_1252_);
v___x_1254_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_node_1246_, v___x_1251_, v___x_1253_, v_x_1214_, v_x_1215_);
if (v_isShared_1249_ == 0)
{
lean_ctor_set(v___x_1248_, 0, v___x_1254_);
v___x_1256_ = v___x_1248_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v___x_1254_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
v___y_1229_ = v___x_1256_;
goto v___jp_1228_;
}
}
}
default: 
{
lean_object* v___x_1259_; 
v___x_1259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1259_, 0, v_x_1214_);
lean_ctor_set(v___x_1259_, 1, v_x_1215_);
v___y_1229_ = v___x_1259_;
goto v___jp_1228_;
}
}
v___jp_1228_:
{
lean_object* v___x_1230_; lean_object* v___x_1232_; 
v___x_1230_ = lean_array_fset(v_xs_x27_1227_, v_j_1219_, v___y_1229_);
lean_dec(v_j_1219_);
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 0, v___x_1230_);
v___x_1232_ = v___x_1223_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v___x_1230_);
v___x_1232_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
return v___x_1232_;
}
}
}
}
}
else
{
lean_object* v_ks_1262_; lean_object* v_vs_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1281_; 
v_ks_1262_ = lean_ctor_get(v_x_1211_, 0);
v_vs_1263_ = lean_ctor_get(v_x_1211_, 1);
v_isSharedCheck_1281_ = !lean_is_exclusive(v_x_1211_);
if (v_isSharedCheck_1281_ == 0)
{
v___x_1265_ = v_x_1211_;
v_isShared_1266_ = v_isSharedCheck_1281_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_vs_1263_);
lean_inc(v_ks_1262_);
lean_dec(v_x_1211_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1281_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v___x_1268_; 
if (v_isShared_1266_ == 0)
{
v___x_1268_ = v___x_1265_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v_ks_1262_);
lean_ctor_set(v_reuseFailAlloc_1280_, 1, v_vs_1263_);
v___x_1268_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
lean_object* v_newNode_1269_; size_t v___x_1270_; uint8_t v___x_1271_; 
v_newNode_1269_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(v___x_1268_, v_x_1214_, v_x_1215_);
v___x_1270_ = ((size_t)7ULL);
v___x_1271_ = lean_usize_dec_le(v___x_1270_, v_x_1213_);
if (v___x_1271_ == 0)
{
lean_object* v___x_1272_; lean_object* v___x_1273_; uint8_t v___x_1274_; 
v___x_1272_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1269_);
v___x_1273_ = lean_unsigned_to_nat(4u);
v___x_1274_ = lean_nat_dec_lt(v___x_1272_, v___x_1273_);
lean_dec(v___x_1272_);
if (v___x_1274_ == 0)
{
lean_object* v_ks_1275_; lean_object* v_vs_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; 
v_ks_1275_ = lean_ctor_get(v_newNode_1269_, 0);
lean_inc_ref(v_ks_1275_);
v_vs_1276_ = lean_ctor_get(v_newNode_1269_, 1);
lean_inc_ref(v_vs_1276_);
lean_dec_ref(v_newNode_1269_);
v___x_1277_ = lean_unsigned_to_nat(0u);
v___x_1278_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_1279_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_x_1213_, v_ks_1275_, v_vs_1276_, v___x_1277_, v___x_1278_);
lean_dec_ref(v_vs_1276_);
lean_dec_ref(v_ks_1275_);
return v___x_1279_;
}
else
{
return v_newNode_1269_;
}
}
else
{
return v_newNode_1269_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(size_t v_depth_1282_, lean_object* v_keys_1283_, lean_object* v_vals_1284_, lean_object* v_i_1285_, lean_object* v_entries_1286_){
_start:
{
lean_object* v___x_1287_; uint8_t v___x_1288_; 
v___x_1287_ = lean_array_get_size(v_keys_1283_);
v___x_1288_ = lean_nat_dec_lt(v_i_1285_, v___x_1287_);
if (v___x_1288_ == 0)
{
lean_dec(v_i_1285_);
return v_entries_1286_;
}
else
{
lean_object* v_k_1289_; lean_object* v_v_1290_; uint64_t v___x_1291_; size_t v_h_1292_; size_t v___x_1293_; lean_object* v___x_1294_; size_t v___x_1295_; size_t v___x_1296_; size_t v___x_1297_; size_t v_h_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; 
v_k_1289_ = lean_array_fget_borrowed(v_keys_1283_, v_i_1285_);
v_v_1290_ = lean_array_fget_borrowed(v_vals_1284_, v_i_1285_);
v___x_1291_ = l_Lean_instHashableMVarId_hash(v_k_1289_);
v_h_1292_ = lean_uint64_to_usize(v___x_1291_);
v___x_1293_ = ((size_t)5ULL);
v___x_1294_ = lean_unsigned_to_nat(1u);
v___x_1295_ = ((size_t)1ULL);
v___x_1296_ = lean_usize_sub(v_depth_1282_, v___x_1295_);
v___x_1297_ = lean_usize_mul(v___x_1293_, v___x_1296_);
v_h_1298_ = lean_usize_shift_right(v_h_1292_, v___x_1297_);
v___x_1299_ = lean_nat_add(v_i_1285_, v___x_1294_);
lean_dec(v_i_1285_);
lean_inc(v_v_1290_);
lean_inc(v_k_1289_);
v___x_1300_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_entries_1286_, v_h_1298_, v_depth_1282_, v_k_1289_, v_v_1290_);
v_i_1285_ = v___x_1299_;
v_entries_1286_ = v___x_1300_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_depth_1302_, lean_object* v_keys_1303_, lean_object* v_vals_1304_, lean_object* v_i_1305_, lean_object* v_entries_1306_){
_start:
{
size_t v_depth_boxed_1307_; lean_object* v_res_1308_; 
v_depth_boxed_1307_ = lean_unbox_usize(v_depth_1302_);
lean_dec(v_depth_1302_);
v_res_1308_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_boxed_1307_, v_keys_1303_, v_vals_1304_, v_i_1305_, v_entries_1306_);
lean_dec_ref(v_vals_1304_);
lean_dec_ref(v_keys_1303_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_1309_, lean_object* v_x_1310_, lean_object* v_x_1311_, lean_object* v_x_1312_, lean_object* v_x_1313_){
_start:
{
size_t v_x_4843__boxed_1314_; size_t v_x_4844__boxed_1315_; lean_object* v_res_1316_; 
v_x_4843__boxed_1314_ = lean_unbox_usize(v_x_1310_);
lean_dec(v_x_1310_);
v_x_4844__boxed_1315_ = lean_unbox_usize(v_x_1311_);
lean_dec(v_x_1311_);
v_res_1316_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1309_, v_x_4843__boxed_1314_, v_x_4844__boxed_1315_, v_x_1312_, v_x_1313_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(lean_object* v_x_1317_, lean_object* v_x_1318_, lean_object* v_x_1319_){
_start:
{
uint64_t v___x_1320_; size_t v___x_1321_; size_t v___x_1322_; lean_object* v___x_1323_; 
v___x_1320_ = l_Lean_instHashableMVarId_hash(v_x_1318_);
v___x_1321_ = lean_uint64_to_usize(v___x_1320_);
v___x_1322_ = ((size_t)1ULL);
v___x_1323_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1317_, v___x_1321_, v___x_1322_, v_x_1318_, v_x_1319_);
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(lean_object* v_mvarId_1324_, lean_object* v_val_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v___x_1328_; lean_object* v_mctx_1329_; lean_object* v_cache_1330_; lean_object* v_zetaDeltaFVarIds_1331_; lean_object* v_postponed_1332_; lean_object* v_diag_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1362_; 
v___x_1328_ = lean_st_ref_take(v___y_1326_);
v_mctx_1329_ = lean_ctor_get(v___x_1328_, 0);
v_cache_1330_ = lean_ctor_get(v___x_1328_, 1);
v_zetaDeltaFVarIds_1331_ = lean_ctor_get(v___x_1328_, 2);
v_postponed_1332_ = lean_ctor_get(v___x_1328_, 3);
v_diag_1333_ = lean_ctor_get(v___x_1328_, 4);
v_isSharedCheck_1362_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1362_ == 0)
{
v___x_1335_ = v___x_1328_;
v_isShared_1336_ = v_isSharedCheck_1362_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_diag_1333_);
lean_inc(v_postponed_1332_);
lean_inc(v_zetaDeltaFVarIds_1331_);
lean_inc(v_cache_1330_);
lean_inc(v_mctx_1329_);
lean_dec(v___x_1328_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1362_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
lean_object* v_depth_1337_; lean_object* v_levelAssignDepth_1338_; lean_object* v_lmvarCounter_1339_; lean_object* v_mvarCounter_1340_; lean_object* v_lDecls_1341_; lean_object* v_decls_1342_; lean_object* v_userNames_1343_; lean_object* v_lAssignment_1344_; lean_object* v_eAssignment_1345_; lean_object* v_dAssignment_1346_; lean_object* v_instanceTypedMVars_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1361_; 
v_depth_1337_ = lean_ctor_get(v_mctx_1329_, 0);
v_levelAssignDepth_1338_ = lean_ctor_get(v_mctx_1329_, 1);
v_lmvarCounter_1339_ = lean_ctor_get(v_mctx_1329_, 2);
v_mvarCounter_1340_ = lean_ctor_get(v_mctx_1329_, 3);
v_lDecls_1341_ = lean_ctor_get(v_mctx_1329_, 4);
v_decls_1342_ = lean_ctor_get(v_mctx_1329_, 5);
v_userNames_1343_ = lean_ctor_get(v_mctx_1329_, 6);
v_lAssignment_1344_ = lean_ctor_get(v_mctx_1329_, 7);
v_eAssignment_1345_ = lean_ctor_get(v_mctx_1329_, 8);
v_dAssignment_1346_ = lean_ctor_get(v_mctx_1329_, 9);
v_instanceTypedMVars_1347_ = lean_ctor_get(v_mctx_1329_, 10);
v_isSharedCheck_1361_ = !lean_is_exclusive(v_mctx_1329_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1349_ = v_mctx_1329_;
v_isShared_1350_ = v_isSharedCheck_1361_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_instanceTypedMVars_1347_);
lean_inc(v_dAssignment_1346_);
lean_inc(v_eAssignment_1345_);
lean_inc(v_lAssignment_1344_);
lean_inc(v_userNames_1343_);
lean_inc(v_decls_1342_);
lean_inc(v_lDecls_1341_);
lean_inc(v_mvarCounter_1340_);
lean_inc(v_lmvarCounter_1339_);
lean_inc(v_levelAssignDepth_1338_);
lean_inc(v_depth_1337_);
lean_dec(v_mctx_1329_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1361_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1354_; 
v___x_1351_ = lean_box(0);
v___x_1352_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(v_eAssignment_1345_, v_mvarId_1324_, v_val_1325_);
if (v_isShared_1350_ == 0)
{
lean_ctor_set(v___x_1349_, 8, v___x_1352_);
v___x_1354_ = v___x_1349_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v_depth_1337_);
lean_ctor_set(v_reuseFailAlloc_1360_, 1, v_levelAssignDepth_1338_);
lean_ctor_set(v_reuseFailAlloc_1360_, 2, v_lmvarCounter_1339_);
lean_ctor_set(v_reuseFailAlloc_1360_, 3, v_mvarCounter_1340_);
lean_ctor_set(v_reuseFailAlloc_1360_, 4, v_lDecls_1341_);
lean_ctor_set(v_reuseFailAlloc_1360_, 5, v_decls_1342_);
lean_ctor_set(v_reuseFailAlloc_1360_, 6, v_userNames_1343_);
lean_ctor_set(v_reuseFailAlloc_1360_, 7, v_lAssignment_1344_);
lean_ctor_set(v_reuseFailAlloc_1360_, 8, v___x_1352_);
lean_ctor_set(v_reuseFailAlloc_1360_, 9, v_dAssignment_1346_);
lean_ctor_set(v_reuseFailAlloc_1360_, 10, v_instanceTypedMVars_1347_);
v___x_1354_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
lean_object* v___x_1356_; 
if (v_isShared_1336_ == 0)
{
lean_ctor_set(v___x_1335_, 0, v___x_1354_);
v___x_1356_ = v___x_1335_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v___x_1354_);
lean_ctor_set(v_reuseFailAlloc_1359_, 1, v_cache_1330_);
lean_ctor_set(v_reuseFailAlloc_1359_, 2, v_zetaDeltaFVarIds_1331_);
lean_ctor_set(v_reuseFailAlloc_1359_, 3, v_postponed_1332_);
lean_ctor_set(v_reuseFailAlloc_1359_, 4, v_diag_1333_);
v___x_1356_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1357_ = lean_st_ref_put(v___y_1326_, v___x_1356_);
v___x_1358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1351_);
return v___x_1358_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg___boxed(lean_object* v_mvarId_1363_, lean_object* v_val_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_){
_start:
{
lean_object* v_res_1367_; 
v_res_1367_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1363_, v_val_1364_, v___y_1365_);
lean_dec(v___y_1365_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___lam__0(lean_object* v_mvarId_1368_, lean_object* v_rule_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_){
_start:
{
lean_object* v___x_1377_; 
lean_inc(v_mvarId_1368_);
v___x_1377_ = l_Lean_MVarId_getDecl(v_mvarId_1368_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
if (lean_obj_tag(v___x_1377_) == 0)
{
lean_object* v_a_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1466_; 
v_a_1378_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1466_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1380_ = v___x_1377_;
v_isShared_1381_ = v_isSharedCheck_1466_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_a_1378_);
lean_dec(v___x_1377_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1466_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v___x_1382_; lean_object* v_mctx_1383_; lean_object* v___y_1385_; lean_object* v_expr_1404_; lean_object* v_pattern_1405_; lean_object* v_resultPos_1406_; lean_object* v_type_1407_; uint8_t v___x_1408_; lean_object* v___x_1409_; 
v___x_1382_ = lean_st_ref_get(v___y_1373_);
v_mctx_1383_ = lean_ctor_get(v___x_1382_, 0);
lean_inc_ref(v_mctx_1383_);
lean_dec(v___x_1382_);
v_expr_1404_ = lean_ctor_get(v_rule_1369_, 0);
lean_inc_ref(v_expr_1404_);
v_pattern_1405_ = lean_ctor_get(v_rule_1369_, 1);
lean_inc_ref_n(v_pattern_1405_, 2);
v_resultPos_1406_ = lean_ctor_get(v_rule_1369_, 2);
lean_inc(v_resultPos_1406_);
lean_dec_ref(v_rule_1369_);
v_type_1407_ = lean_ctor_get(v_a_1378_, 2);
lean_inc_ref(v_type_1407_);
lean_dec(v_a_1378_);
v___x_1408_ = 1;
v___x_1409_ = l_Lean_Meta_Sym_Pattern_unify_x3f(v_pattern_1405_, v_type_1407_, v___x_1408_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
if (lean_obj_tag(v___x_1409_) == 0)
{
lean_object* v_a_1410_; 
v_a_1410_ = lean_ctor_get(v___x_1409_, 0);
lean_inc(v_a_1410_);
lean_dec_ref_known(v___x_1409_, 1);
if (lean_obj_tag(v_a_1410_) == 1)
{
lean_object* v_val_1411_; lean_object* v___x_1413_; uint8_t v_isShared_1414_; uint8_t v_isSharedCheck_1457_; 
v_val_1411_ = lean_ctor_get(v_a_1410_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v_a_1410_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1413_ = v_a_1410_;
v_isShared_1414_ = v_isSharedCheck_1457_;
goto v_resetjp_1412_;
}
else
{
lean_inc(v_val_1411_);
lean_dec(v_a_1410_);
v___x_1413_ = lean_box(0);
v_isShared_1414_ = v_isSharedCheck_1457_;
goto v_resetjp_1412_;
}
v_resetjp_1412_:
{
lean_object* v_args_1415_; uint8_t v_assignedOld_1416_; lean_object* v_unresolvedInsts_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; uint8_t v___x_1420_; 
v_args_1415_ = lean_ctor_get(v_val_1411_, 1);
v_assignedOld_1416_ = lean_ctor_get_uint8(v_val_1411_, sizeof(void*)*3);
v_unresolvedInsts_1417_ = lean_ctor_get(v_val_1411_, 2);
v___x_1418_ = lean_array_get_size(v_unresolvedInsts_1417_);
v___x_1419_ = lean_unsigned_to_nat(0u);
v___x_1420_ = lean_nat_dec_eq(v___x_1418_, v___x_1419_);
if (v___x_1420_ == 0)
{
lean_del_object(v___x_1413_);
lean_dec(v_val_1411_);
lean_dec(v_resultPos_1406_);
lean_dec_ref(v_pattern_1405_);
lean_dec_ref(v_expr_1404_);
lean_dec(v_mvarId_1368_);
v___y_1385_ = v___y_1373_;
goto v___jp_1384_;
}
else
{
lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1424_; uint8_t v_isShared_1425_; uint8_t v_isSharedCheck_1455_; 
lean_del_object(v___x_1380_);
lean_inc(v_val_1411_);
v___x_1421_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(v_expr_1404_, v_pattern_1405_, v_val_1411_);
lean_dec_ref(v_pattern_1405_);
v___x_1422_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1368_, v___x_1421_, v___y_1373_);
v_isSharedCheck_1455_ = !lean_is_exclusive(v___x_1422_);
if (v_isSharedCheck_1455_ == 0)
{
lean_object* v_unused_1456_; 
v_unused_1456_ = lean_ctor_get(v___x_1422_, 0);
lean_dec(v_unused_1456_);
v___x_1424_ = v___x_1422_;
v_isShared_1425_ = v_isSharedCheck_1455_;
goto v_resetjp_1423_;
}
else
{
lean_dec(v___x_1422_);
v___x_1424_ = lean_box(0);
v_isShared_1425_ = v_isSharedCheck_1455_;
goto v_resetjp_1423_;
}
v_resetjp_1423_:
{
if (v_assignedOld_1416_ == 0)
{
lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1429_; 
lean_dec_ref(v_mctx_1383_);
v___x_1426_ = lean_box(0);
v___x_1427_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(v_val_1411_, v_resultPos_1406_, v___x_1426_);
lean_dec(v_val_1411_);
if (v_isShared_1414_ == 0)
{
lean_ctor_set(v___x_1413_, 0, v___x_1427_);
v___x_1429_ = v___x_1413_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1427_);
v___x_1429_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
lean_object* v___x_1431_; 
if (v_isShared_1425_ == 0)
{
lean_ctor_set(v___x_1424_, 0, v___x_1429_);
v___x_1431_ = v___x_1424_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1432_; 
v_reuseFailAlloc_1432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1432_, 0, v___x_1429_);
v___x_1431_ = v_reuseFailAlloc_1432_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
return v___x_1431_;
}
}
}
else
{
lean_object* v_mvarCounter_1434_; lean_object* v___x_1435_; 
lean_inc_ref(v_args_1415_);
lean_del_object(v___x_1424_);
lean_dec(v_val_1411_);
lean_dec(v_resultPos_1406_);
v_mvarCounter_1434_ = lean_ctor_get(v_mctx_1383_, 3);
lean_inc(v_mvarCounter_1434_);
lean_dec_ref(v_mctx_1383_);
v___x_1435_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(v_args_1415_, v_mvarCounter_1434_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
lean_dec(v_mvarCounter_1434_);
lean_dec_ref(v_args_1415_);
if (lean_obj_tag(v___x_1435_) == 0)
{
lean_object* v_a_1436_; lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1446_; 
v_a_1436_ = lean_ctor_get(v___x_1435_, 0);
v_isSharedCheck_1446_ = !lean_is_exclusive(v___x_1435_);
if (v_isSharedCheck_1446_ == 0)
{
v___x_1438_ = v___x_1435_;
v_isShared_1439_ = v_isSharedCheck_1446_;
goto v_resetjp_1437_;
}
else
{
lean_inc(v_a_1436_);
lean_dec(v___x_1435_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1446_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
lean_object* v___x_1441_; 
if (v_isShared_1414_ == 0)
{
lean_ctor_set(v___x_1413_, 0, v_a_1436_);
v___x_1441_ = v___x_1413_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v_a_1436_);
v___x_1441_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
lean_object* v___x_1443_; 
if (v_isShared_1439_ == 0)
{
lean_ctor_set(v___x_1438_, 0, v___x_1441_);
v___x_1443_ = v___x_1438_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v___x_1441_);
v___x_1443_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
return v___x_1443_;
}
}
}
}
else
{
lean_object* v_a_1447_; lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1454_; 
lean_del_object(v___x_1413_);
v_a_1447_ = lean_ctor_get(v___x_1435_, 0);
v_isSharedCheck_1454_ = !lean_is_exclusive(v___x_1435_);
if (v_isSharedCheck_1454_ == 0)
{
v___x_1449_ = v___x_1435_;
v_isShared_1450_ = v_isSharedCheck_1454_;
goto v_resetjp_1448_;
}
else
{
lean_inc(v_a_1447_);
lean_dec(v___x_1435_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1454_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v___x_1452_; 
if (v_isShared_1450_ == 0)
{
v___x_1452_ = v___x_1449_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1453_; 
v_reuseFailAlloc_1453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1453_, 0, v_a_1447_);
v___x_1452_ = v_reuseFailAlloc_1453_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
return v___x_1452_;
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
lean_dec(v_a_1410_);
lean_dec(v_resultPos_1406_);
lean_dec_ref(v_pattern_1405_);
lean_dec_ref(v_expr_1404_);
lean_dec(v_mvarId_1368_);
v___y_1385_ = v___y_1373_;
goto v___jp_1384_;
}
}
else
{
lean_object* v_a_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1465_; 
lean_dec(v_resultPos_1406_);
lean_dec_ref(v_pattern_1405_);
lean_dec_ref(v_expr_1404_);
lean_dec_ref(v_mctx_1383_);
lean_del_object(v___x_1380_);
lean_dec(v_mvarId_1368_);
v_a_1458_ = lean_ctor_get(v___x_1409_, 0);
v_isSharedCheck_1465_ = !lean_is_exclusive(v___x_1409_);
if (v_isSharedCheck_1465_ == 0)
{
v___x_1460_ = v___x_1409_;
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_a_1458_);
lean_dec(v___x_1409_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1465_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1463_; 
if (v_isShared_1461_ == 0)
{
v___x_1463_ = v___x_1460_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1464_; 
v_reuseFailAlloc_1464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1464_, 0, v_a_1458_);
v___x_1463_ = v_reuseFailAlloc_1464_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
return v___x_1463_;
}
}
}
v___jp_1384_:
{
lean_object* v___x_1386_; lean_object* v_cache_1387_; lean_object* v_zetaDeltaFVarIds_1388_; lean_object* v_postponed_1389_; lean_object* v_diag_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1402_; 
v___x_1386_ = lean_st_ref_take(v___y_1385_);
v_cache_1387_ = lean_ctor_get(v___x_1386_, 1);
v_zetaDeltaFVarIds_1388_ = lean_ctor_get(v___x_1386_, 2);
v_postponed_1389_ = lean_ctor_get(v___x_1386_, 3);
v_diag_1390_ = lean_ctor_get(v___x_1386_, 4);
v_isSharedCheck_1402_ = !lean_is_exclusive(v___x_1386_);
if (v_isSharedCheck_1402_ == 0)
{
lean_object* v_unused_1403_; 
v_unused_1403_ = lean_ctor_get(v___x_1386_, 0);
lean_dec(v_unused_1403_);
v___x_1392_ = v___x_1386_;
v_isShared_1393_ = v_isSharedCheck_1402_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_diag_1390_);
lean_inc(v_postponed_1389_);
lean_inc(v_zetaDeltaFVarIds_1388_);
lean_inc(v_cache_1387_);
lean_dec(v___x_1386_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1402_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v___x_1395_; 
if (v_isShared_1393_ == 0)
{
lean_ctor_set(v___x_1392_, 0, v_mctx_1383_);
v___x_1395_ = v___x_1392_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v_mctx_1383_);
lean_ctor_set(v_reuseFailAlloc_1401_, 1, v_cache_1387_);
lean_ctor_set(v_reuseFailAlloc_1401_, 2, v_zetaDeltaFVarIds_1388_);
lean_ctor_set(v_reuseFailAlloc_1401_, 3, v_postponed_1389_);
lean_ctor_set(v_reuseFailAlloc_1401_, 4, v_diag_1390_);
v___x_1395_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1399_; 
v___x_1396_ = lean_st_ref_put(v___y_1385_, v___x_1395_);
v___x_1397_ = lean_box(0);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 0, v___x_1397_);
v___x_1399_ = v___x_1380_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1400_; 
v_reuseFailAlloc_1400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1400_, 0, v___x_1397_);
v___x_1399_ = v_reuseFailAlloc_1400_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
return v___x_1399_;
}
}
}
}
}
}
else
{
lean_object* v_a_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1474_; 
lean_dec_ref(v_rule_1369_);
lean_dec(v_mvarId_1368_);
v_a_1467_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1474_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1474_ == 0)
{
v___x_1469_ = v___x_1377_;
v_isShared_1470_ = v_isSharedCheck_1474_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_a_1467_);
lean_dec(v___x_1377_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1474_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___x_1472_; 
if (v_isShared_1470_ == 0)
{
v___x_1472_ = v___x_1469_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v_a_1467_);
v___x_1472_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
return v___x_1472_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___lam__0___boxed(lean_object* v_mvarId_1475_, lean_object* v_rule_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
lean_object* v_res_1484_; 
v_res_1484_ = l_Lean_Meta_Sym_BackwardRule_apply___lam__0(v_mvarId_1475_, v_rule_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_);
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v___y_1478_);
lean_dec_ref(v___y_1477_);
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply(lean_object* v_mvarId_1485_, lean_object* v_rule_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_){
_start:
{
lean_object* v___f_1494_; lean_object* v___x_1495_; 
lean_inc(v_mvarId_1485_);
v___f_1494_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_BackwardRule_apply___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1494_, 0, v_mvarId_1485_);
lean_closure_set(v___f_1494_, 1, v_rule_1486_);
v___x_1495_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1485_, v___f_1494_, v_a_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___boxed(lean_object* v_mvarId_1496_, lean_object* v_rule_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_){
_start:
{
lean_object* v_res_1505_; 
v_res_1505_ = l_Lean_Meta_Sym_BackwardRule_apply(v_mvarId_1496_, v_rule_1497_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_);
lean_dec(v_a_1503_);
lean_dec_ref(v_a_1502_);
lean_dec(v_a_1501_);
lean_dec_ref(v_a_1500_);
lean_dec(v_a_1499_);
lean_dec_ref(v_a_1498_);
return v_res_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0(lean_object* v_mvarId_1506_, lean_object* v_val_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v___x_1515_; 
v___x_1515_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1506_, v_val_1507_, v___y_1511_);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___boxed(lean_object* v_mvarId_1516_, lean_object* v_val_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_){
_start:
{
lean_object* v_res_1525_; 
v_res_1525_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0(v_mvarId_1516_, v_val_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
lean_dec(v___y_1523_);
lean_dec_ref(v___y_1522_);
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0(lean_object* v_00_u03b2_1526_, lean_object* v_x_1527_, lean_object* v_x_1528_, lean_object* v_x_1529_){
_start:
{
lean_object* v___x_1530_; 
v___x_1530_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(v_x_1527_, v_x_1528_, v_x_1529_);
return v___x_1530_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1531_, lean_object* v_x_1532_, size_t v_x_1533_, size_t v_x_1534_, lean_object* v_x_1535_, lean_object* v_x_1536_){
_start:
{
lean_object* v___x_1537_; 
v___x_1537_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1532_, v_x_1533_, v_x_1534_, v_x_1535_, v_x_1536_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1538_, lean_object* v_x_1539_, lean_object* v_x_1540_, lean_object* v_x_1541_, lean_object* v_x_1542_, lean_object* v_x_1543_){
_start:
{
size_t v_x_5283__boxed_1544_; size_t v_x_5284__boxed_1545_; lean_object* v_res_1546_; 
v_x_5283__boxed_1544_ = lean_unbox_usize(v_x_1540_);
lean_dec(v_x_1540_);
v_x_5284__boxed_1545_ = lean_unbox_usize(v_x_1541_);
lean_dec(v_x_1541_);
v_res_1546_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2(v_00_u03b2_1538_, v_x_1539_, v_x_5283__boxed_1544_, v_x_5284__boxed_1545_, v_x_1542_, v_x_1543_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_1547_, lean_object* v_n_1548_, lean_object* v_k_1549_, lean_object* v_v_1550_){
_start:
{
lean_object* v___x_1551_; 
v___x_1551_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(v_n_1548_, v_k_1549_, v_v_1550_);
return v___x_1551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_1552_, size_t v_depth_1553_, lean_object* v_keys_1554_, lean_object* v_vals_1555_, lean_object* v_heq_1556_, lean_object* v_i_1557_, lean_object* v_entries_1558_){
_start:
{
lean_object* v___x_1559_; 
v___x_1559_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_1553_, v_keys_1554_, v_vals_1555_, v_i_1557_, v_entries_1558_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1560_, lean_object* v_depth_1561_, lean_object* v_keys_1562_, lean_object* v_vals_1563_, lean_object* v_heq_1564_, lean_object* v_i_1565_, lean_object* v_entries_1566_){
_start:
{
size_t v_depth_boxed_1567_; lean_object* v_res_1568_; 
v_depth_boxed_1567_ = lean_unbox_usize(v_depth_1561_);
lean_dec(v_depth_1561_);
v_res_1568_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5(v_00_u03b2_1560_, v_depth_boxed_1567_, v_keys_1562_, v_vals_1563_, v_heq_1564_, v_i_1565_, v_entries_1566_);
lean_dec_ref(v_vals_1563_);
lean_dec_ref(v_keys_1562_);
return v_res_1568_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1569_, lean_object* v_x_1570_, lean_object* v_x_1571_, lean_object* v_x_1572_, lean_object* v_x_1573_){
_start:
{
lean_object* v___x_1574_; 
v___x_1574_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_x_1570_, v_x_1571_, v_x_1572_, v_x_1573_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(lean_object* v_msgData_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_){
_start:
{
lean_object* v___x_1581_; lean_object* v_env_1582_; uint8_t v___x_1583_; lean_object* v_env_1584_; lean_object* v___x_1585_; lean_object* v_toCold_1586_; lean_object* v_mctx_1587_; lean_object* v_lctx_1588_; lean_object* v_options_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1581_ = lean_st_ref_get(v___y_1579_);
v_env_1582_ = lean_ctor_get(v___x_1581_, 0);
lean_inc_ref(v_env_1582_);
lean_dec(v___x_1581_);
v___x_1583_ = 0;
v_env_1584_ = l_Lean_Environment_setRecordingDeps(v_env_1582_, v___x_1583_);
v___x_1585_ = lean_st_ref_get(v___y_1577_);
v_toCold_1586_ = lean_ctor_get(v___y_1578_, 0);
v_mctx_1587_ = lean_ctor_get(v___x_1585_, 0);
lean_inc_ref(v_mctx_1587_);
lean_dec(v___x_1585_);
v_lctx_1588_ = lean_ctor_get(v___y_1576_, 2);
v_options_1589_ = lean_ctor_get(v_toCold_1586_, 2);
lean_inc_ref(v_options_1589_);
lean_inc_ref(v_lctx_1588_);
v___x_1590_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1590_, 0, v_env_1584_);
lean_ctor_set(v___x_1590_, 1, v_mctx_1587_);
lean_ctor_set(v___x_1590_, 2, v_lctx_1588_);
lean_ctor_set(v___x_1590_, 3, v_options_1589_);
v___x_1591_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1590_);
lean_ctor_set(v___x_1591_, 1, v_msgData_1575_);
v___x_1592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1591_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0___boxed(lean_object* v_msgData_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_){
_start:
{
lean_object* v_res_1599_; 
v_res_1599_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(v_msgData_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
lean_dec(v___y_1597_);
lean_dec_ref(v___y_1596_);
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1594_);
return v_res_1599_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(lean_object* v_msg_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_){
_start:
{
lean_object* v_ref_1606_; lean_object* v___x_1607_; lean_object* v_a_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1616_; 
v_ref_1606_ = lean_ctor_get(v___y_1603_, 2);
v___x_1607_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(v_msg_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_);
v_a_1608_ = lean_ctor_get(v___x_1607_, 0);
v_isSharedCheck_1616_ = !lean_is_exclusive(v___x_1607_);
if (v_isSharedCheck_1616_ == 0)
{
v___x_1610_ = v___x_1607_;
v_isShared_1611_ = v_isSharedCheck_1616_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_a_1608_);
lean_dec(v___x_1607_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1616_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1612_; lean_object* v___x_1614_; 
lean_inc(v_ref_1606_);
v___x_1612_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1612_, 0, v_ref_1606_);
lean_ctor_set(v___x_1612_, 1, v_a_1608_);
if (v_isShared_1611_ == 0)
{
lean_ctor_set_tag(v___x_1610_, 1);
lean_ctor_set(v___x_1610_, 0, v___x_1612_);
v___x_1614_ = v___x_1610_;
goto v_reusejp_1613_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v___x_1612_);
v___x_1614_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1613_;
}
v_reusejp_1613_:
{
return v___x_1614_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg___boxed(lean_object* v_msg_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_){
_start:
{
lean_object* v_res_1623_; 
v_res_1623_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v_msg_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_);
lean_dec(v___y_1621_);
lean_dec_ref(v___y_1620_);
lean_dec(v___y_1619_);
lean_dec_ref(v___y_1618_);
return v_res_1623_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1(void){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1625_ = ((lean_object*)(l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__0));
v___x_1626_ = l_Lean_stringToMessageData(v___x_1625_);
return v___x_1626_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3(void){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1628_ = ((lean_object*)(l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__2));
v___x_1629_ = l_Lean_stringToMessageData(v___x_1628_);
return v___x_1629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27(lean_object* v_mvarId_1630_, lean_object* v_rule_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_){
_start:
{
lean_object* v___x_1639_; 
lean_inc_ref(v_rule_1631_);
lean_inc(v_mvarId_1630_);
v___x_1639_ = l_Lean_Meta_Sym_BackwardRule_apply(v_mvarId_1630_, v_rule_1631_, v_a_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_);
if (lean_obj_tag(v___x_1639_) == 0)
{
lean_object* v_a_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1657_; 
v_a_1640_ = lean_ctor_get(v___x_1639_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1639_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1642_ = v___x_1639_;
v_isShared_1643_ = v_isSharedCheck_1657_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_a_1640_);
lean_dec(v___x_1639_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1657_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
if (lean_obj_tag(v_a_1640_) == 1)
{
lean_object* v_mvarIds_1644_; lean_object* v___x_1646_; 
lean_dec_ref(v_rule_1631_);
lean_dec(v_mvarId_1630_);
v_mvarIds_1644_ = lean_ctor_get(v_a_1640_, 0);
lean_inc(v_mvarIds_1644_);
lean_dec_ref_known(v_a_1640_, 1);
if (v_isShared_1643_ == 0)
{
lean_ctor_set(v___x_1642_, 0, v_mvarIds_1644_);
v___x_1646_ = v___x_1642_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v_mvarIds_1644_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
return v___x_1646_;
}
}
else
{
lean_object* v_expr_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
lean_del_object(v___x_1642_);
lean_dec(v_a_1640_);
v_expr_1648_ = lean_ctor_get(v_rule_1631_, 0);
lean_inc_ref(v_expr_1648_);
lean_dec_ref(v_rule_1631_);
v___x_1649_ = lean_obj_once(&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1, &l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1_once, _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1);
v___x_1650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1650_, 0, v_mvarId_1630_);
v___x_1651_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1651_, 0, v___x_1649_);
lean_ctor_set(v___x_1651_, 1, v___x_1650_);
v___x_1652_ = lean_obj_once(&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3, &l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3_once, _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3);
v___x_1653_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1653_, 0, v___x_1651_);
lean_ctor_set(v___x_1653_, 1, v___x_1652_);
v___x_1654_ = l_Lean_indentExpr(v_expr_1648_);
v___x_1655_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1653_);
lean_ctor_set(v___x_1655_, 1, v___x_1654_);
v___x_1656_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v___x_1655_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_);
return v___x_1656_;
}
}
}
else
{
lean_object* v_a_1658_; lean_object* v___x_1660_; uint8_t v_isShared_1661_; uint8_t v_isSharedCheck_1665_; 
lean_dec_ref(v_rule_1631_);
lean_dec(v_mvarId_1630_);
v_a_1658_ = lean_ctor_get(v___x_1639_, 0);
v_isSharedCheck_1665_ = !lean_is_exclusive(v___x_1639_);
if (v_isSharedCheck_1665_ == 0)
{
v___x_1660_ = v___x_1639_;
v_isShared_1661_ = v_isSharedCheck_1665_;
goto v_resetjp_1659_;
}
else
{
lean_inc(v_a_1658_);
lean_dec(v___x_1639_);
v___x_1660_ = lean_box(0);
v_isShared_1661_ = v_isSharedCheck_1665_;
goto v_resetjp_1659_;
}
v_resetjp_1659_:
{
lean_object* v___x_1663_; 
if (v_isShared_1661_ == 0)
{
v___x_1663_ = v___x_1660_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v_a_1658_);
v___x_1663_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
return v___x_1663_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___boxed(lean_object* v_mvarId_1666_, lean_object* v_rule_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_){
_start:
{
lean_object* v_res_1675_; 
v_res_1675_ = l_Lean_Meta_Sym_BackwardRule_apply_x27(v_mvarId_1666_, v_rule_1667_, v_a_1668_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_);
lean_dec(v_a_1673_);
lean_dec_ref(v_a_1672_);
lean_dec(v_a_1671_);
lean_dec_ref(v_a_1670_);
lean_dec(v_a_1669_);
lean_dec_ref(v_a_1668_);
return v_res_1675_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0(lean_object* v_00_u03b1_1676_, lean_object* v_msg_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v_msg_1677_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_);
return v___x_1685_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___boxed(lean_object* v_00_u03b1_1686_, lean_object* v_msg_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v_res_1695_; 
v_res_1695_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0(v_00_u03b1_1686_, v_msg_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1688_);
return v_res_1695_;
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
