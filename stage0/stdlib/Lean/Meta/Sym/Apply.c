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
lean_object* l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Pattern_unify_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Sym_mkPatternFromExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromDecl(lean_object* v_declName_441_, lean_object* v_num_x3f_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_){
_start:
{
lean_object* v___x_448_; 
lean_inc(v_declName_441_);
v___x_448_ = l_Lean_Meta_Sym_mkPatternFromDecl(v_declName_441_, v_num_x3f_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_);
if (lean_ptr_tag(v___x_448_) == 0)
{
lean_object* v_a_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_460_; 
v_a_449_ = lean_ctor_get(v___x_448_, 0);
v_isSharedCheck_460_ = !lean_is_exclusive(v___x_448_);
if (v_isSharedCheck_460_ == 0)
{
v___x_451_ = v___x_448_;
v_isShared_452_ = v_isSharedCheck_460_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_a_449_);
lean_dec(v___x_448_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_460_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_458_; 
lean_inc(v_a_449_);
v___x_453_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(v_a_449_);
v___x_454_ = lean_box(0);
v___x_455_ = l_Lean_mkConst(v_declName_441_, v___x_454_);
v___x_456_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_456_, 0, v___x_455_);
lean_ctor_set(v___x_456_, 1, v_a_449_);
lean_ctor_set(v___x_456_, 2, v___x_453_);
if (v_isShared_452_ == 0)
{
lean_ctor_set(v___x_451_, 0, v___x_456_);
v___x_458_ = v___x_451_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v___x_456_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
return v___x_458_;
}
}
}
else
{
lean_object* v_a_461_; lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_468_; 
lean_dec(v_declName_441_);
v_a_461_ = lean_ctor_get(v___x_448_, 0);
v_isSharedCheck_468_ = !lean_is_exclusive(v___x_448_);
if (v_isSharedCheck_468_ == 0)
{
v___x_463_ = v___x_448_;
v_isShared_464_ = v_isSharedCheck_468_;
goto v_resetjp_462_;
}
else
{
lean_inc(v_a_461_);
lean_dec(v___x_448_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_468_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v___x_466_; 
if (v_isShared_464_ == 0)
{
v___x_466_ = v___x_463_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v_a_461_);
v___x_466_ = v_reuseFailAlloc_467_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
return v___x_466_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromDecl___boxed(lean_object* v_declName_469_, lean_object* v_num_x3f_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l_Lean_Meta_Sym_mkBackwardRuleFromDecl(v_declName_469_, v_num_x3f_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_);
lean_dec(v_a_474_);
lean_dec_ref(v_a_473_);
lean_dec(v_a_472_);
lean_dec_ref(v_a_471_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_mkBackwardRuleFromExpr_spec__0(lean_object* v_a_477_, lean_object* v_a_478_){
_start:
{
if (!lean_is_scalar(v_a_477_))
{
lean_object* v_head_480_; lean_object* v_tail_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_490_; 
v_head_480_ = lean_ctor_get(v_a_477_, 0);
v_tail_481_ = lean_ctor_get(v_a_477_, 1);
v_isSharedCheck_490_ = !lean_is_exclusive(v_a_477_);
if (v_isSharedCheck_490_ == 0)
{
v___x_483_ = v_a_477_;
v_isShared_484_ = v_isSharedCheck_490_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_tail_481_);
lean_inc(v_head_480_);
lean_dec(v_a_477_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_490_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___x_485_; lean_object* v___x_487_; 
v___x_485_ = l_Lean_mkLevelParam(v_head_480_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 1, v_a_478_);
lean_ctor_set(v___x_483_, 0, v___x_485_);
v___x_487_ = v___x_483_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v_a_478_);
v___x_487_ = v_reuseFailAlloc_489_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
v_a_477_ = v_tail_481_;
v_a_478_ = v___x_487_;
goto _start;
}
}
}
else
{
lean_object* v___x_479_; 
v___x_479_ = l_List_reverse___redArg(v_a_478_);
return v___x_479_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromExpr(lean_object* v_e_491_, lean_object* v_levelParams_492_, lean_object* v_num_x3f_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v___x_499_; 
lean_inc_ref(v_e_491_);
v___x_499_ = l_Lean_Meta_Sym_mkPatternFromExpr(v_e_491_, v_levelParams_492_, v_num_x3f_493_, v_a_494_, v_a_495_, v_a_496_, v_a_497_);
if (lean_ptr_tag(v___x_499_) == 0)
{
lean_object* v_a_500_; lean_object* v___x_502_; uint8_t v_isShared_503_; uint8_t v_isSharedCheck_513_; 
v_a_500_ = lean_ctor_get(v___x_499_, 0);
v_isSharedCheck_513_ = !lean_is_exclusive(v___x_499_);
if (v_isSharedCheck_513_ == 0)
{
v___x_502_ = v___x_499_;
v_isShared_503_ = v_isSharedCheck_513_;
goto v_resetjp_501_;
}
else
{
lean_inc(v_a_500_);
lean_dec(v___x_499_);
v___x_502_ = lean_box(0);
v_isShared_503_ = v_isSharedCheck_513_;
goto v_resetjp_501_;
}
v_resetjp_501_:
{
lean_object* v_levelParams_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_511_; 
v_levelParams_504_ = lean_ctor_get(v_a_500_, 0);
lean_inc(v_a_500_);
v___x_505_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(v_a_500_);
v___x_506_ = lean_box(0);
lean_inc(v_levelParams_504_);
v___x_507_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_mkBackwardRuleFromExpr_spec__0(v_levelParams_504_, v___x_506_);
v___x_508_ = l_Lean_Expr_instantiateLevelParams(v_e_491_, v_levelParams_492_, v___x_507_);
lean_dec(v___x_507_);
lean_dec_ref(v_e_491_);
v___x_509_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
lean_ctor_set(v___x_509_, 1, v_a_500_);
lean_ctor_set(v___x_509_, 2, v___x_505_);
if (v_isShared_503_ == 0)
{
lean_ctor_set(v___x_502_, 0, v___x_509_);
v___x_511_ = v___x_502_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v___x_509_);
v___x_511_ = v_reuseFailAlloc_512_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
return v___x_511_;
}
}
}
else
{
lean_object* v_a_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_521_; 
lean_dec_ref(v_e_491_);
v_a_514_ = lean_ctor_get(v___x_499_, 0);
v_isSharedCheck_521_ = !lean_is_exclusive(v___x_499_);
if (v_isSharedCheck_521_ == 0)
{
v___x_516_ = v___x_499_;
v_isShared_517_ = v_isSharedCheck_521_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_a_514_);
lean_dec(v___x_499_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_521_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_519_; 
if (v_isShared_517_ == 0)
{
v___x_519_ = v___x_516_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_a_514_);
v___x_519_ = v_reuseFailAlloc_520_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
return v___x_519_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromExpr___boxed(lean_object* v_e_522_, lean_object* v_levelParams_523_, lean_object* v_num_x3f_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l_Lean_Meta_Sym_mkBackwardRuleFromExpr(v_e_522_, v_levelParams_523_, v_num_x3f_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
lean_dec(v_a_528_);
lean_dec_ref(v_a_527_);
lean_dec(v_a_526_);
lean_dec_ref(v_a_525_);
lean_dec(v_levelParams_523_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(lean_object* v_expr_531_, lean_object* v_pattern_532_, lean_object* v_result_533_){
_start:
{
if (lean_ptr_tag(v_expr_531_) == 4)
{
lean_object* v_us_540_; 
v_us_540_ = lean_ctor_get(v_expr_531_, 1);
if (lean_obj_tag(v_us_540_) == 0)
{
lean_object* v_declName_541_; lean_object* v_us_542_; lean_object* v_args_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v_declName_541_ = lean_ctor_get(v_expr_531_, 0);
lean_inc(v_declName_541_);
lean_dec_ref_known(v_expr_531_, 2);
v_us_542_ = lean_ctor_get(v_result_533_, 0);
lean_inc(v_us_542_);
v_args_543_ = lean_ctor_get(v_result_533_, 1);
lean_inc_ref(v_args_543_);
lean_dec_ref(v_result_533_);
v___x_544_ = l_Lean_mkConst(v_declName_541_, v_us_542_);
v___x_545_ = l_Lean_mkAppN(v___x_544_, v_args_543_);
lean_dec_ref(v_args_543_);
return v___x_545_;
}
else
{
goto v___jp_534_;
}
}
else
{
goto v___jp_534_;
}
v___jp_534_:
{
lean_object* v_levelParams_535_; lean_object* v_us_536_; lean_object* v_args_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
v_levelParams_535_ = lean_ctor_get(v_pattern_532_, 0);
v_us_536_ = lean_ctor_get(v_result_533_, 0);
lean_inc(v_us_536_);
v_args_537_ = lean_ctor_get(v_result_533_, 1);
lean_inc_ref(v_args_537_);
lean_dec_ref(v_result_533_);
v___x_538_ = l_Lean_Expr_instantiateLevelParams(v_expr_531_, v_levelParams_535_, v_us_536_);
lean_dec(v_us_536_);
lean_dec_ref(v_expr_531_);
v___x_539_ = l_Lean_mkAppN(v___x_538_, v_args_537_);
lean_dec_ref(v_args_537_);
return v___x_539_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue___boxed(lean_object* v_expr_546_, lean_object* v_pattern_547_, lean_object* v_result_548_){
_start:
{
lean_object* v_res_549_; 
v_res_549_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(v_expr_546_, v_pattern_547_, v_result_548_);
lean_dec_ref(v_pattern_547_);
return v_res_549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl(lean_object* v_x_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = lean_obj_tag_nat(v_x_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl___boxed(lean_object* v_x_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl(v_x_552_);
lean_dec(v_x_552_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(lean_object* v_t_554_, lean_object* v_k_555_){
_start:
{
if (!lean_is_scalar(v_t_554_))
{
lean_object* v_mvarIds_556_; lean_object* v___x_557_; 
v_mvarIds_556_ = lean_ctor_get(v_t_554_, 0);
lean_inc(v_mvarIds_556_);
lean_dec_ref_known(v_t_554_, 1);
v___x_557_ = lean_apply_1(v_k_555_, v_mvarIds_556_);
return v___x_557_;
}
else
{
return v_k_555_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim(lean_object* v_motive_558_, lean_object* v_ctorIdx_559_, lean_object* v_t_560_, lean_object* v_h_561_, lean_object* v_k_562_){
_start:
{
lean_object* v___x_563_; 
v___x_563_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_560_, v_k_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim___boxed(lean_object* v_motive_564_, lean_object* v_ctorIdx_565_, lean_object* v_t_566_, lean_object* v_h_567_, lean_object* v_k_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Lean_Meta_Sym_ApplyResult_ctorElim(v_motive_564_, v_ctorIdx_565_, v_t_566_, v_h_567_, v_k_568_);
lean_dec(v_ctorIdx_565_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_failed_elim___redArg(lean_object* v_t_570_, lean_object* v_failed_571_){
_start:
{
lean_object* v___x_572_; 
v___x_572_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_570_, v_failed_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_failed_elim(lean_object* v_motive_573_, lean_object* v_t_574_, lean_object* v_h_575_, lean_object* v_failed_576_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_574_, v_failed_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_goals_elim___redArg(lean_object* v_t_578_, lean_object* v_goals_579_){
_start:
{
lean_object* v___x_580_; 
v___x_580_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_578_, v_goals_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_goals_elim(lean_object* v_motive_581_, lean_object* v_t_582_, lean_object* v_h_583_, lean_object* v_goals_584_){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_582_, v_goals_584_);
return v___x_585_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_keys_586_, lean_object* v_k_587_, uint8_t v_miss_588_, size_t v_i_589_){
_start:
{
size_t v___x_590_; uint8_t v___x_591_; 
v___x_590_ = lean_array_size(v_keys_586_);
v___x_591_ = lean_usize_dec_lt(v_i_589_, v___x_590_);
if (v___x_591_ == 0)
{
return v_miss_588_;
}
else
{
lean_object* v_key_592_; uint8_t v___x_593_; 
v_key_592_ = lean_array_uget_borrowed(v_keys_586_, v_i_589_);
v___x_593_ = l_Lean_instBEqMVarId_beq(v_k_587_, v_key_592_);
if (v___x_593_ == 0)
{
size_t v___x_594_; size_t v___x_595_; 
v___x_594_ = ((size_t)1ULL);
v___x_595_ = lean_usize_add(v_i_589_, v___x_594_);
v_i_589_ = v___x_595_;
goto _start;
}
else
{
return v___x_593_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_keys_597_, lean_object* v_k_598_, lean_object* v_miss_599_, lean_object* v_i_600_){
_start:
{
uint8_t v_miss_boxed_601_; size_t v_i_boxed_602_; uint8_t v_res_603_; lean_object* v_r_604_; 
v_miss_boxed_601_ = lean_unbox(v_miss_599_);
v_i_boxed_602_ = lean_unbox_usize(v_i_600_);
lean_dec(v_i_600_);
v_res_603_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_597_, v_k_598_, v_miss_boxed_601_, v_i_boxed_602_);
lean_dec(v_k_598_);
lean_dec_ref(v_keys_597_);
v_r_604_ = lean_box(v_res_603_);
return v_r_604_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_x_605_, size_t v_x_606_, lean_object* v_x_607_){
_start:
{
if (lean_ptr_tag(v_x_605_) == 0)
{
lean_object* v_es_608_; lean_object* v___x_609_; size_t v___x_610_; size_t v___x_611_; lean_object* v_j_612_; lean_object* v___x_613_; 
v_es_608_ = lean_ctor_get(v_x_605_, 0);
v___x_609_ = lean_box(2);
v___x_610_ = ((size_t)31ULL);
v___x_611_ = lean_usize_land(v_x_606_, v___x_610_);
v_j_612_ = lean_usize_to_nat(v___x_611_);
v___x_613_ = lean_array_get_borrowed(v___x_609_, v_es_608_, v_j_612_);
lean_dec(v_j_612_);
switch(lean_obj_tag(v___x_613_))
{
case 0:
{
lean_object* v_key_614_; uint8_t v___x_615_; 
v_key_614_ = lean_ctor_get(v___x_613_, 0);
v___x_615_ = l_Lean_instBEqMVarId_beq(v_x_607_, v_key_614_);
return v___x_615_;
}
case 1:
{
lean_object* v_node_616_; size_t v___x_617_; size_t v___x_618_; 
v_node_616_ = lean_ctor_get(v___x_613_, 0);
v___x_617_ = ((size_t)5ULL);
v___x_618_ = lean_usize_shift_right(v_x_606_, v___x_617_);
v_x_605_ = v_node_616_;
v_x_606_ = v___x_618_;
goto _start;
}
case 2:
{
uint8_t v___x_620_; 
v___x_620_ = 0;
return v___x_620_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_621_; uint8_t v___x_622_; size_t v_i_623_; uint8_t v___x_624_; 
v_ks_621_ = lean_ctor_get(v_x_605_, 0);
v___x_622_ = 0;
v_i_623_ = ((size_t)0ULL);
v___x_624_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_ks_621_, v_x_607_, v___x_622_, v_i_623_);
return v___x_624_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_625_, lean_object* v_x_626_, lean_object* v_x_627_){
_start:
{
size_t v_x_664__boxed_628_; uint8_t v_res_629_; lean_object* v_r_630_; 
v_x_664__boxed_628_ = lean_unbox_usize(v_x_626_);
lean_dec(v_x_626_);
v_res_629_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_625_, v_x_664__boxed_628_, v_x_627_);
lean_dec(v_x_627_);
lean_dec_ref(v_x_625_);
v_r_630_ = lean_box(v_res_629_);
return v_r_630_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(lean_object* v_x_631_, lean_object* v_x_632_){
_start:
{
uint64_t v___x_633_; size_t v___x_634_; uint8_t v___x_635_; 
v___x_633_ = l_Lean_instHashableMVarId_hash(v_x_632_);
v___x_634_ = lean_uint64_to_usize(v___x_633_);
v___x_635_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_631_, v___x_634_, v_x_632_);
return v___x_635_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_636_, lean_object* v_x_637_){
_start:
{
uint8_t v_res_638_; lean_object* v_r_639_; 
v_res_638_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_x_636_, v_x_637_);
lean_dec(v_x_637_);
lean_dec_ref(v_x_636_);
v_r_639_ = lean_box(v_res_638_);
return v_r_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(lean_object* v_mvarId_640_, lean_object* v___y_641_){
_start:
{
lean_object* v___x_643_; lean_object* v_mctx_644_; lean_object* v_eAssignment_645_; uint8_t v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_643_ = lean_st_ref_get(v___y_641_);
v_mctx_644_ = lean_ctor_get(v___x_643_, 0);
lean_inc_ref(v_mctx_644_);
lean_dec(v___x_643_);
v_eAssignment_645_ = lean_ctor_get(v_mctx_644_, 8);
lean_inc_ref(v_eAssignment_645_);
lean_dec_ref(v_mctx_644_);
v___x_646_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_eAssignment_645_, v_mvarId_640_);
lean_dec_ref(v_eAssignment_645_);
v___x_647_ = lean_box(v___x_646_);
v___x_648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_648_, 0, v___x_647_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg___boxed(lean_object* v_mvarId_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
v_res_652_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_649_, v___y_650_);
lean_dec(v___y_650_);
lean_dec(v_mvarId_649_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(lean_object* v_arg_653_, lean_object* v_mvarCounter_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_){
_start:
{
if (lean_ptr_tag(v_arg_653_) == 2)
{
lean_object* v_mvarId_660_; lean_object* v___x_661_; lean_object* v_a_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_692_; 
v_mvarId_660_ = lean_ctor_get(v_arg_653_, 0);
lean_inc(v_mvarId_660_);
lean_dec_ref_known(v_arg_653_, 1);
v___x_661_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_660_, v_a_656_);
v_a_662_ = lean_ctor_get(v___x_661_, 0);
v_isSharedCheck_692_ = !lean_is_exclusive(v___x_661_);
if (v_isSharedCheck_692_ == 0)
{
v___x_664_ = v___x_661_;
v_isShared_665_ = v_isSharedCheck_692_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_a_662_);
lean_dec(v___x_661_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_692_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; 
lean_inc(v_mvarId_660_);
v___x_666_ = l_Lean_MVarId_getDecl(v_mvarId_660_, v_a_655_, v_a_656_, v_a_657_, v_a_658_);
if (lean_ptr_tag(v___x_666_) == 0)
{
lean_object* v_a_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_683_; 
v_a_667_ = lean_ctor_get(v___x_666_, 0);
v_isSharedCheck_683_ = !lean_is_exclusive(v___x_666_);
if (v_isSharedCheck_683_ == 0)
{
v___x_669_ = v___x_666_;
v_isShared_670_ = v_isSharedCheck_683_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_a_667_);
lean_dec(v___x_666_);
v___x_669_ = lean_box(0);
v_isShared_670_ = v_isSharedCheck_683_;
goto v_resetjp_668_;
}
v_resetjp_668_:
{
uint8_t v___x_676_; 
v___x_676_ = lean_unbox(v_a_662_);
lean_dec(v_a_662_);
if (v___x_676_ == 0)
{
lean_object* v_index_677_; uint8_t v___x_678_; 
v_index_677_ = lean_ctor_get(v_a_667_, 6);
lean_inc(v_index_677_);
lean_dec(v_a_667_);
v___x_678_ = lean_nat_dec_lt(v_index_677_, v_mvarCounter_654_);
lean_dec(v_index_677_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; lean_object* v___x_681_; 
lean_del_object(v___x_669_);
v___x_679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_679_, 0, v_mvarId_660_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 0, v___x_679_);
v___x_681_ = v___x_664_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v___x_679_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
else
{
lean_del_object(v___x_664_);
lean_dec(v_mvarId_660_);
goto v___jp_671_;
}
}
else
{
lean_dec(v_a_667_);
lean_del_object(v___x_664_);
lean_dec(v_mvarId_660_);
goto v___jp_671_;
}
v___jp_671_:
{
lean_object* v___x_672_; lean_object* v___x_674_; 
v___x_672_ = lean_box(0);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 0, v___x_672_);
v___x_674_ = v___x_669_;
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
}
}
else
{
lean_object* v_a_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_691_; 
lean_del_object(v___x_664_);
lean_dec(v_a_662_);
lean_dec(v_mvarId_660_);
v_a_684_ = lean_ctor_get(v___x_666_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v___x_666_);
if (v_isSharedCheck_691_ == 0)
{
v___x_686_ = v___x_666_;
v_isShared_687_ = v_isSharedCheck_691_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_a_684_);
lean_dec(v___x_666_);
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
lean_object* v___x_693_; lean_object* v___x_694_; 
lean_dec_ref(v_arg_653_);
v___x_693_ = lean_box(0);
v___x_694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
return v___x_694_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f___boxed(lean_object* v_arg_695_, lean_object* v_mvarCounter_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_){
_start:
{
lean_object* v_res_702_; 
v_res_702_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(v_arg_695_, v_mvarCounter_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_);
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
lean_dec(v_a_698_);
lean_dec_ref(v_a_697_);
lean_dec(v_mvarCounter_696_);
return v_res_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0(lean_object* v_mvarId_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
lean_object* v___x_709_; 
v___x_709_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_703_, v___y_705_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___boxed(lean_object* v_mvarId_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0(v_mvarId_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_);
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec(v_mvarId_710_);
return v_res_716_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0(lean_object* v_00_u03b2_717_, lean_object* v_x_718_, lean_object* v_x_719_){
_start:
{
uint8_t v___x_720_; 
v___x_720_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_x_718_, v_x_719_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_721_, lean_object* v_x_722_, lean_object* v_x_723_){
_start:
{
uint8_t v_res_724_; lean_object* v_r_725_; 
v_res_724_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0(v_00_u03b2_721_, v_x_722_, v_x_723_);
lean_dec(v_x_723_);
lean_dec_ref(v_x_722_);
v_r_725_ = lean_box(v_res_724_);
return v_r_725_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_726_, lean_object* v_x_727_, size_t v_x_728_, lean_object* v_x_729_){
_start:
{
uint8_t v___x_730_; 
v___x_730_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_727_, v_x_728_, v_x_729_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_731_, lean_object* v_x_732_, lean_object* v_x_733_, lean_object* v_x_734_){
_start:
{
size_t v_x_828__boxed_735_; uint8_t v_res_736_; lean_object* v_r_737_; 
v_x_828__boxed_735_ = lean_unbox_usize(v_x_733_);
lean_dec(v_x_733_);
v_res_736_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1(v_00_u03b2_731_, v_x_732_, v_x_828__boxed_735_, v_x_734_);
lean_dec(v_x_734_);
lean_dec_ref(v_x_732_);
v_r_737_ = lean_box(v_res_736_);
return v_r_737_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_738_, lean_object* v_keys_739_, lean_object* v_vals_740_, lean_object* v_heq_741_, lean_object* v_k_742_, uint8_t v_miss_743_, size_t v_i_744_){
_start:
{
uint8_t v___x_745_; 
v___x_745_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_739_, v_k_742_, v_miss_743_, v_i_744_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_746_, lean_object* v_keys_747_, lean_object* v_vals_748_, lean_object* v_heq_749_, lean_object* v_k_750_, lean_object* v_miss_751_, lean_object* v_i_752_){
_start:
{
uint8_t v_miss_boxed_753_; size_t v_i_boxed_754_; uint8_t v_res_755_; lean_object* v_r_756_; 
v_miss_boxed_753_ = lean_unbox(v_miss_751_);
v_i_boxed_754_ = lean_unbox_usize(v_i_752_);
lean_dec(v_i_752_);
v_res_755_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_746_, v_keys_747_, v_vals_748_, v_heq_749_, v_k_750_, v_miss_boxed_753_, v_i_boxed_754_);
lean_dec(v_k_750_);
lean_dec_ref(v_vals_748_);
lean_dec_ref(v_keys_747_);
v_r_756_ = lean_box(v_res_755_);
return v_r_756_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(lean_object* v_mvarCounter_757_, lean_object* v_as_758_, size_t v_i_759_, size_t v_stop_760_, lean_object* v_b_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_){
_start:
{
lean_object* v_a_768_; uint8_t v___x_772_; 
v___x_772_ = lean_usize_dec_eq(v_i_759_, v_stop_760_);
if (v___x_772_ == 0)
{
lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_773_ = lean_array_uget_borrowed(v_as_758_, v_i_759_);
lean_inc(v___x_773_);
v___x_774_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(v___x_773_, v_mvarCounter_757_, v___y_762_, v___y_763_, v___y_764_, v___y_765_);
if (lean_ptr_tag(v___x_774_) == 0)
{
lean_object* v_a_775_; 
v_a_775_ = lean_ctor_get(v___x_774_, 0);
lean_inc(v_a_775_);
lean_dec_ref_known(v___x_774_, 1);
if (!lean_is_scalar(v_a_775_))
{
lean_object* v_val_776_; lean_object* v___x_777_; 
v_val_776_ = lean_ctor_get(v_a_775_, 0);
lean_inc(v_val_776_);
lean_dec_ref_known(v_a_775_, 1);
v___x_777_ = lean_array_push(v_b_761_, v_val_776_);
v_a_768_ = v___x_777_;
goto v___jp_767_;
}
else
{
v_a_768_ = v_b_761_;
goto v___jp_767_;
}
}
else
{
lean_object* v_a_778_; lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_785_; 
lean_dec_ref(v_b_761_);
v_a_778_ = lean_ctor_get(v___x_774_, 0);
v_isSharedCheck_785_ = !lean_is_exclusive(v___x_774_);
if (v_isSharedCheck_785_ == 0)
{
v___x_780_ = v___x_774_;
v_isShared_781_ = v_isSharedCheck_785_;
goto v_resetjp_779_;
}
else
{
lean_inc(v_a_778_);
lean_dec(v___x_774_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_785_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v___x_783_; 
if (v_isShared_781_ == 0)
{
v___x_783_ = v___x_780_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v_a_778_);
v___x_783_ = v_reuseFailAlloc_784_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
return v___x_783_;
}
}
}
}
else
{
lean_object* v___x_786_; 
v___x_786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_786_, 0, v_b_761_);
return v___x_786_;
}
v___jp_767_:
{
size_t v___x_769_; size_t v___x_770_; 
v___x_769_ = ((size_t)1ULL);
v___x_770_ = lean_usize_add(v_i_759_, v___x_769_);
v_i_759_ = v___x_770_;
v_b_761_ = v_a_768_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg___boxed(lean_object* v_mvarCounter_787_, lean_object* v_as_788_, lean_object* v_i_789_, lean_object* v_stop_790_, lean_object* v_b_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_){
_start:
{
size_t v_i_boxed_797_; size_t v_stop_boxed_798_; lean_object* v_res_799_; 
v_i_boxed_797_ = lean_unbox_usize(v_i_789_);
lean_dec(v_i_789_);
v_stop_boxed_798_ = lean_unbox_usize(v_stop_790_);
lean_dec(v_stop_790_);
v_res_799_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_787_, v_as_788_, v_i_boxed_797_, v_stop_boxed_798_, v_b_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_);
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec_ref(v_as_788_);
lean_dec(v_mvarCounter_787_);
return v_res_799_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(lean_object* v_mvarCounter_802_, lean_object* v_as_803_, lean_object* v_start_804_, lean_object* v_stop_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_){
_start:
{
lean_object* v___x_813_; uint8_t v___x_814_; 
v___x_813_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0));
v___x_814_ = lean_nat_dec_lt(v_start_804_, v_stop_805_);
if (v___x_814_ == 0)
{
lean_object* v___x_815_; 
v___x_815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_815_, 0, v___x_813_);
return v___x_815_;
}
else
{
lean_object* v___x_816_; uint8_t v___x_817_; 
v___x_816_ = lean_array_get_size(v_as_803_);
v___x_817_ = lean_nat_dec_le(v_stop_805_, v___x_816_);
if (v___x_817_ == 0)
{
uint8_t v___x_818_; 
v___x_818_ = lean_nat_dec_lt(v_start_804_, v___x_816_);
if (v___x_818_ == 0)
{
lean_object* v___x_819_; 
v___x_819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_819_, 0, v___x_813_);
return v___x_819_;
}
else
{
size_t v___x_820_; size_t v___x_821_; lean_object* v___x_822_; 
v___x_820_ = lean_usize_of_nat(v_start_804_);
v___x_821_ = lean_usize_of_nat(v___x_816_);
v___x_822_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_802_, v_as_803_, v___x_820_, v___x_821_, v___x_813_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
return v___x_822_;
}
}
else
{
size_t v___x_823_; size_t v___x_824_; lean_object* v___x_825_; 
v___x_823_ = lean_usize_of_nat(v_start_804_);
v___x_824_ = lean_usize_of_nat(v_stop_805_);
v___x_825_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_802_, v_as_803_, v___x_823_, v___x_824_, v___x_813_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
return v___x_825_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___boxed(lean_object* v_mvarCounter_826_, lean_object* v_as_827_, lean_object* v_start_828_, lean_object* v_stop_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_){
_start:
{
lean_object* v_res_837_; 
v_res_837_ = l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(v_mvarCounter_826_, v_as_827_, v_start_828_, v_stop_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
lean_dec(v___y_835_);
lean_dec_ref(v___y_834_);
lean_dec(v___y_833_);
lean_dec_ref(v___y_832_);
lean_dec(v___y_831_);
lean_dec_ref(v___y_830_);
lean_dec(v_stop_829_);
lean_dec(v_start_828_);
lean_dec_ref(v_as_827_);
lean_dec(v_mvarCounter_826_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(size_t v_sz_838_, size_t v_i_839_, lean_object* v_bs_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_){
_start:
{
uint8_t v___x_846_; 
v___x_846_ = lean_usize_dec_lt(v_i_839_, v_sz_838_);
if (v___x_846_ == 0)
{
lean_object* v___x_847_; 
v___x_847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_847_, 0, v_bs_840_);
return v___x_847_;
}
else
{
lean_object* v_v_848_; lean_object* v___x_849_; lean_object* v_bs_x27_850_; lean_object* v___x_851_; 
v_v_848_ = lean_array_uget(v_bs_840_, v_i_839_);
v___x_849_ = lean_unsigned_to_nat(0u);
v_bs_x27_850_ = lean_array_uset(v_bs_840_, v_i_839_, v___x_849_);
v___x_851_ = l_Lean_MVarId_getDecl(v_v_848_, v___y_841_, v___y_842_, v___y_843_, v___y_844_);
if (lean_ptr_tag(v___x_851_) == 0)
{
lean_object* v_a_852_; lean_object* v_type_853_; size_t v___x_854_; size_t v___x_855_; lean_object* v___x_856_; 
v_a_852_ = lean_ctor_get(v___x_851_, 0);
lean_inc(v_a_852_);
lean_dec_ref_known(v___x_851_, 1);
v_type_853_ = lean_ctor_get(v_a_852_, 2);
lean_inc_ref(v_type_853_);
lean_dec(v_a_852_);
v___x_854_ = ((size_t)1ULL);
v___x_855_ = lean_usize_add(v_i_839_, v___x_854_);
v___x_856_ = lean_array_uset(v_bs_x27_850_, v_i_839_, v_type_853_);
v_i_839_ = v___x_855_;
v_bs_840_ = v___x_856_;
goto _start;
}
else
{
lean_object* v_a_858_; lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_865_; 
lean_dec_ref(v_bs_x27_850_);
v_a_858_ = lean_ctor_get(v___x_851_, 0);
v_isSharedCheck_865_ = !lean_is_exclusive(v___x_851_);
if (v_isSharedCheck_865_ == 0)
{
v___x_860_ = v___x_851_;
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
else
{
lean_inc(v_a_858_);
lean_dec(v___x_851_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_865_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v___x_863_; 
if (v_isShared_861_ == 0)
{
v___x_863_ = v___x_860_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_864_; 
v_reuseFailAlloc_864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_864_, 0, v_a_858_);
v___x_863_ = v_reuseFailAlloc_864_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
return v___x_863_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg___boxed(lean_object* v_sz_866_, lean_object* v_i_867_, lean_object* v_bs_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_){
_start:
{
size_t v_sz_boxed_874_; size_t v_i_boxed_875_; lean_object* v_res_876_; 
v_sz_boxed_874_ = lean_unbox_usize(v_sz_866_);
lean_dec(v_sz_866_);
v_i_boxed_875_ = lean_unbox_usize(v_i_867_);
lean_dec(v_i_867_);
v_res_876_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_boxed_874_, v_i_boxed_875_, v_bs_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_);
lean_dec(v___y_872_);
lean_dec_ref(v___y_871_);
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
return v_res_876_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0(lean_object* v_a_877_, lean_object* v_x_878_){
_start:
{
uint8_t v___x_879_; 
v___x_879_ = l_Lean_instBEqMVarId_beq(v_x_878_, v_a_877_);
return v___x_879_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0___boxed(lean_object* v_a_880_, lean_object* v_x_881_){
_start:
{
uint8_t v_res_882_; lean_object* v_r_883_; 
v_res_882_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0(v_a_880_, v_x_881_);
lean_dec(v_x_881_);
lean_dec(v_a_880_);
v_r_883_ = lean_box(v_res_882_);
return v_r_883_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(lean_object* v_a_884_, lean_object* v_as_885_, size_t v_i_886_, size_t v_stop_887_){
_start:
{
uint8_t v___x_888_; 
v___x_888_ = lean_usize_dec_eq(v_i_886_, v_stop_887_);
if (v___x_888_ == 0)
{
lean_object* v___f_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
lean_inc(v_a_884_);
v___f_889_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_889_, 0, v_a_884_);
v___x_890_ = lean_array_uget_borrowed(v_as_885_, v_i_886_);
v___x_891_ = lean_box(0);
lean_inc(v___x_890_);
v___x_892_ = l_Lean_FindMVar_main(v___f_889_, v___x_890_, v___x_891_);
if (!lean_is_scalar(v___x_892_))
{
uint8_t v___x_896_; 
lean_dec_ref_known(v___x_892_, 1);
lean_dec(v_a_884_);
v___x_896_ = 1;
return v___x_896_;
}
else
{
size_t v___x_893_; size_t v___x_894_; 
v___x_893_ = ((size_t)1ULL);
v___x_894_ = lean_usize_add(v_i_886_, v___x_893_);
v_i_886_ = v___x_894_;
goto _start;
}
}
else
{
uint8_t v___x_897_; 
lean_dec(v_a_884_);
v___x_897_ = 0;
return v___x_897_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___boxed(lean_object* v_a_898_, lean_object* v_as_899_, lean_object* v_i_900_, lean_object* v_stop_901_){
_start:
{
size_t v_i_boxed_902_; size_t v_stop_boxed_903_; uint8_t v_res_904_; lean_object* v_r_905_; 
v_i_boxed_902_ = lean_unbox_usize(v_i_900_);
lean_dec(v_i_900_);
v_stop_boxed_903_ = lean_unbox_usize(v_stop_901_);
lean_dec(v_stop_901_);
v_res_904_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(v_a_898_, v_as_899_, v_i_boxed_902_, v_stop_boxed_903_);
lean_dec_ref(v_as_899_);
v_r_905_ = lean_box(v_res_904_);
return v_r_905_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(lean_object* v_a_906_, lean_object* v_as_907_, size_t v_sz_908_, size_t v_i_909_, lean_object* v_b_910_){
_start:
{
lean_object* v_a_913_; uint8_t v___x_917_; 
v___x_917_ = lean_usize_dec_lt(v_i_909_, v_sz_908_);
if (v___x_917_ == 0)
{
lean_object* v___x_918_; 
v___x_918_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_918_, 0, v_b_910_);
return v___x_918_;
}
else
{
lean_object* v_fst_919_; lean_object* v_snd_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_938_; 
v_fst_919_ = lean_ctor_get(v_b_910_, 0);
v_snd_920_ = lean_ctor_get(v_b_910_, 1);
v_isSharedCheck_938_ = !lean_is_exclusive(v_b_910_);
if (v_isSharedCheck_938_ == 0)
{
v___x_922_ = v_b_910_;
v_isShared_923_ = v_isSharedCheck_938_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_snd_920_);
lean_inc(v_fst_919_);
lean_dec(v_b_910_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_938_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v___x_924_; lean_object* v_a_925_; lean_object* v___x_931_; uint8_t v___x_932_; 
v___x_924_ = lean_unsigned_to_nat(0u);
v_a_925_ = lean_array_uget_borrowed(v_as_907_, v_i_909_);
v___x_931_ = lean_array_get_size(v_a_906_);
v___x_932_ = lean_nat_dec_lt(v___x_924_, v___x_931_);
if (v___x_932_ == 0)
{
goto v___jp_926_;
}
else
{
if (v___x_932_ == 0)
{
goto v___jp_926_;
}
else
{
size_t v___x_933_; size_t v___x_934_; uint8_t v___x_935_; 
v___x_933_ = ((size_t)0ULL);
v___x_934_ = lean_usize_of_nat(v___x_931_);
lean_inc(v_a_925_);
v___x_935_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(v_a_925_, v_a_906_, v___x_933_, v___x_934_);
if (v___x_935_ == 0)
{
goto v___jp_926_;
}
else
{
lean_object* v___x_936_; lean_object* v___x_937_; 
lean_del_object(v___x_922_);
lean_inc(v_a_925_);
v___x_936_ = lean_array_push(v_snd_920_, v_a_925_);
v___x_937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_937_, 0, v_fst_919_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
v_a_913_ = v___x_937_;
goto v___jp_912_;
}
}
}
v___jp_926_:
{
lean_object* v___x_927_; lean_object* v___x_929_; 
lean_inc(v_a_925_);
v___x_927_ = lean_array_push(v_fst_919_, v_a_925_);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 0, v___x_927_);
v___x_929_ = v___x_922_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v___x_927_);
lean_ctor_set(v_reuseFailAlloc_930_, 1, v_snd_920_);
v___x_929_ = v_reuseFailAlloc_930_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
v_a_913_ = v___x_929_;
goto v___jp_912_;
}
}
}
}
v___jp_912_:
{
size_t v___x_914_; size_t v___x_915_; 
v___x_914_ = ((size_t)1ULL);
v___x_915_ = lean_usize_add(v_i_909_, v___x_914_);
v_i_909_ = v___x_915_;
v_b_910_ = v_a_913_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg___boxed(lean_object* v_a_939_, lean_object* v_as_940_, lean_object* v_sz_941_, lean_object* v_i_942_, lean_object* v_b_943_, lean_object* v___y_944_){
_start:
{
size_t v_sz_boxed_945_; size_t v_i_boxed_946_; lean_object* v_res_947_; 
v_sz_boxed_945_ = lean_unbox_usize(v_sz_941_);
lean_dec(v_sz_941_);
v_i_boxed_946_ = lean_unbox_usize(v_i_942_);
lean_dec(v_i_942_);
v_res_947_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_939_, v_as_940_, v_sz_boxed_945_, v_i_boxed_946_, v_b_943_);
lean_dec_ref(v_as_940_);
lean_dec_ref(v_a_939_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(lean_object* v_args_950_, lean_object* v_mvarCounter_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_959_ = lean_unsigned_to_nat(0u);
v___x_960_ = lean_array_get_size(v_args_950_);
v___x_961_ = l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(v_mvarCounter_951_, v_args_950_, v___x_959_, v___x_960_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
if (lean_ptr_tag(v___x_961_) == 0)
{
lean_object* v_a_962_; size_t v_sz_963_; size_t v___x_964_; lean_object* v___x_965_; 
v_a_962_ = lean_ctor_get(v___x_961_, 0);
lean_inc_n(v_a_962_, 2);
lean_dec_ref_known(v___x_961_, 1);
v_sz_963_ = lean_array_size(v_a_962_);
v___x_964_ = ((size_t)0ULL);
v___x_965_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_963_, v___x_964_, v_a_962_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
if (lean_ptr_tag(v___x_965_) == 0)
{
lean_object* v_a_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
v_a_966_ = lean_ctor_get(v___x_965_, 0);
lean_inc(v_a_966_);
lean_dec_ref_known(v___x_965_, 1);
v___x_967_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___closed__0));
v___x_968_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_966_, v_a_962_, v_sz_963_, v___x_964_, v___x_967_);
lean_dec(v_a_962_);
lean_dec(v_a_966_);
if (lean_ptr_tag(v___x_968_) == 0)
{
lean_object* v_a_969_; lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_980_; 
v_a_969_ = lean_ctor_get(v___x_968_, 0);
v_isSharedCheck_980_ = !lean_is_exclusive(v___x_968_);
if (v_isSharedCheck_980_ == 0)
{
v___x_971_ = v___x_968_;
v_isShared_972_ = v_isSharedCheck_980_;
goto v_resetjp_970_;
}
else
{
lean_inc(v_a_969_);
lean_dec(v___x_968_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_980_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
lean_object* v_fst_973_; lean_object* v_snd_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_978_; 
v_fst_973_ = lean_ctor_get(v_a_969_, 0);
lean_inc(v_fst_973_);
v_snd_974_ = lean_ctor_get(v_a_969_, 1);
lean_inc(v_snd_974_);
lean_dec(v_a_969_);
v___x_975_ = l_Array_append___redArg(v_fst_973_, v_snd_974_);
lean_dec(v_snd_974_);
v___x_976_ = lean_array_to_list(v___x_975_);
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 0, v___x_976_);
v___x_978_ = v___x_971_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v___x_976_);
v___x_978_ = v_reuseFailAlloc_979_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
return v___x_978_;
}
}
}
else
{
lean_object* v_a_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_988_; 
v_a_981_ = lean_ctor_get(v___x_968_, 0);
v_isSharedCheck_988_ = !lean_is_exclusive(v___x_968_);
if (v_isSharedCheck_988_ == 0)
{
v___x_983_ = v___x_968_;
v_isShared_984_ = v_isSharedCheck_988_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_a_981_);
lean_dec(v___x_968_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_988_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___x_986_; 
if (v_isShared_984_ == 0)
{
v___x_986_ = v___x_983_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v_a_981_);
v___x_986_ = v_reuseFailAlloc_987_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
return v___x_986_;
}
}
}
}
else
{
lean_object* v_a_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_996_; 
lean_dec(v_a_962_);
v_a_989_ = lean_ctor_get(v___x_965_, 0);
v_isSharedCheck_996_ = !lean_is_exclusive(v___x_965_);
if (v_isSharedCheck_996_ == 0)
{
v___x_991_ = v___x_965_;
v_isShared_992_ = v_isSharedCheck_996_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_a_989_);
lean_dec(v___x_965_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_996_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_994_; 
if (v_isShared_992_ == 0)
{
v___x_994_ = v___x_991_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v_a_989_);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
return v___x_994_;
}
}
}
}
else
{
lean_object* v_a_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1004_; 
v_a_997_ = lean_ctor_get(v___x_961_, 0);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___x_961_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_999_ = v___x_961_;
v_isShared_1000_ = v_isSharedCheck_1004_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_a_997_);
lean_dec(v___x_961_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1004_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
lean_object* v___x_1002_; 
if (v_isShared_1000_ == 0)
{
v___x_1002_ = v___x_999_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_a_997_);
v___x_1002_ = v_reuseFailAlloc_1003_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
return v___x_1002_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___boxed(lean_object* v_args_1005_, lean_object* v_mvarCounter_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_){
_start:
{
lean_object* v_res_1014_; 
v_res_1014_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(v_args_1005_, v_mvarCounter_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
lean_dec(v_a_1012_);
lean_dec_ref(v_a_1011_);
lean_dec(v_a_1010_);
lean_dec_ref(v_a_1009_);
lean_dec(v_a_1008_);
lean_dec_ref(v_a_1007_);
lean_dec(v_mvarCounter_1006_);
lean_dec_ref(v_args_1005_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1(size_t v_sz_1015_, size_t v_i_1016_, lean_object* v_bs_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_){
_start:
{
lean_object* v___x_1025_; 
v___x_1025_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_1015_, v_i_1016_, v_bs_1017_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___boxed(lean_object* v_sz_1026_, lean_object* v_i_1027_, lean_object* v_bs_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_){
_start:
{
size_t v_sz_boxed_1036_; size_t v_i_boxed_1037_; lean_object* v_res_1038_; 
v_sz_boxed_1036_ = lean_unbox_usize(v_sz_1026_);
lean_dec(v_sz_1026_);
v_i_boxed_1037_ = lean_unbox_usize(v_i_1027_);
lean_dec(v_i_1027_);
v_res_1038_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1(v_sz_boxed_1036_, v_i_boxed_1037_, v_bs_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_);
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3(lean_object* v_a_1039_, lean_object* v_as_1040_, size_t v_sz_1041_, size_t v_i_1042_, lean_object* v_b_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_){
_start:
{
lean_object* v___x_1051_; 
v___x_1051_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_1039_, v_as_1040_, v_sz_1041_, v_i_1042_, v_b_1043_);
return v___x_1051_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___boxed(lean_object* v_a_1052_, lean_object* v_as_1053_, lean_object* v_sz_1054_, lean_object* v_i_1055_, lean_object* v_b_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
size_t v_sz_boxed_1064_; size_t v_i_boxed_1065_; lean_object* v_res_1066_; 
v_sz_boxed_1064_ = lean_unbox_usize(v_sz_1054_);
lean_dec(v_sz_1054_);
v_i_boxed_1065_ = lean_unbox_usize(v_i_1055_);
lean_dec(v_i_1055_);
v_res_1066_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3(v_a_1052_, v_as_1053_, v_sz_boxed_1064_, v_i_boxed_1065_, v_b_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec_ref(v_as_1053_);
lean_dec_ref(v_a_1052_);
return v_res_1066_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0(lean_object* v_mvarCounter_1067_, lean_object* v_as_1068_, size_t v_i_1069_, size_t v_stop_1070_, lean_object* v_b_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_){
_start:
{
lean_object* v___x_1079_; 
v___x_1079_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_1067_, v_as_1068_, v_i_1069_, v_stop_1070_, v_b_1071_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_);
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___boxed(lean_object* v_mvarCounter_1080_, lean_object* v_as_1081_, lean_object* v_i_1082_, lean_object* v_stop_1083_, lean_object* v_b_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_){
_start:
{
size_t v_i_boxed_1092_; size_t v_stop_boxed_1093_; lean_object* v_res_1094_; 
v_i_boxed_1092_ = lean_unbox_usize(v_i_1082_);
lean_dec(v_i_1082_);
v_stop_boxed_1093_ = lean_unbox_usize(v_stop_1083_);
lean_dec(v_stop_1083_);
v_res_1094_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0(v_mvarCounter_1080_, v_as_1081_, v_i_boxed_1092_, v_stop_boxed_1093_, v_b_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
lean_dec(v___y_1090_);
lean_dec_ref(v___y_1089_);
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
lean_dec_ref(v_as_1081_);
lean_dec(v_mvarCounter_1080_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0(lean_object* v_x_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v___x_1103_; 
lean_inc(v___y_1097_);
lean_inc_ref(v___y_1096_);
v___x_1103_ = lean_apply_7(v_x_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, lean_box(0));
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0___boxed(lean_object* v_x_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
lean_object* v_res_1112_; 
v_res_1112_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0(v_x_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_);
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
return v_res_1112_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(lean_object* v_mvarId_1113_, lean_object* v_x_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v___f_1122_; lean_object* v___x_1123_; 
lean_inc(v___y_1116_);
lean_inc_ref(v___y_1115_);
v___f_1122_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1122_, 0, v_x_1114_);
lean_closure_set(v___f_1122_, 1, v___y_1115_);
lean_closure_set(v___f_1122_, 2, v___y_1116_);
v___x_1123_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1113_, v___f_1122_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_);
if (lean_ptr_tag(v___x_1123_) == 0)
{
return v___x_1123_;
}
else
{
lean_object* v_a_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1131_; 
v_a_1124_ = lean_ctor_get(v___x_1123_, 0);
v_isSharedCheck_1131_ = !lean_is_exclusive(v___x_1123_);
if (v_isSharedCheck_1131_ == 0)
{
v___x_1126_ = v___x_1123_;
v_isShared_1127_ = v_isSharedCheck_1131_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_a_1124_);
lean_dec(v___x_1123_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1131_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
lean_object* v___x_1129_; 
if (v_isShared_1127_ == 0)
{
v___x_1129_ = v___x_1126_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v_a_1124_);
v___x_1129_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
return v___x_1129_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___boxed(lean_object* v_mvarId_1132_, lean_object* v_x_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v_res_1141_; 
v_res_1141_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1132_, v_x_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v___y_1135_);
lean_dec_ref(v___y_1134_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2(lean_object* v_00_u03b1_1142_, lean_object* v_mvarId_1143_, lean_object* v_x_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_){
_start:
{
lean_object* v___x_1152_; 
v___x_1152_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1143_, v_x_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___boxed(lean_object* v_00_u03b1_1153_, lean_object* v_mvarId_1154_, lean_object* v_x_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2(v_00_u03b1_1153_, v_mvarId_1154_, v_x_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_);
lean_dec(v___y_1161_);
lean_dec_ref(v___y_1160_);
lean_dec(v___y_1159_);
lean_dec_ref(v___y_1158_);
lean_dec(v___y_1157_);
lean_dec_ref(v___y_1156_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(lean_object* v_val_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_){
_start:
{
if (!lean_is_scalar(v_a_1165_))
{
lean_object* v_head_1168_; lean_object* v_tail_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1181_; 
v_head_1168_ = lean_ctor_get(v_a_1165_, 0);
v_tail_1169_ = lean_ctor_get(v_a_1165_, 1);
v_isSharedCheck_1181_ = !lean_is_exclusive(v_a_1165_);
if (v_isSharedCheck_1181_ == 0)
{
v___x_1171_ = v_a_1165_;
v_isShared_1172_ = v_isSharedCheck_1181_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_tail_1169_);
lean_inc(v_head_1168_);
lean_dec(v_a_1165_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1181_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v_args_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1178_; 
v_args_1173_ = lean_ctor_get(v_val_1164_, 1);
v___x_1174_ = l_Lean_instInhabitedExpr;
v___x_1175_ = lean_array_get_borrowed(v___x_1174_, v_args_1173_, v_head_1168_);
lean_dec(v_head_1168_);
v___x_1176_ = l_Lean_Expr_mvarId_x21(v___x_1175_);
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 1, v_a_1166_);
lean_ctor_set(v___x_1171_, 0, v___x_1176_);
v___x_1178_ = v___x_1171_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v___x_1176_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v_a_1166_);
v___x_1178_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
v_a_1165_ = v_tail_1169_;
v_a_1166_ = v___x_1178_;
goto _start;
}
}
}
else
{
lean_object* v___x_1167_; 
v___x_1167_ = l_List_reverse___redArg(v_a_1166_);
return v___x_1167_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1___boxed(lean_object* v_val_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_){
_start:
{
lean_object* v_res_1185_; 
v_res_1185_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(v_val_1182_, v_a_1183_, v_a_1184_);
lean_dec_ref(v_val_1182_);
return v_res_1185_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object* v_x_1186_, lean_object* v_x_1187_, lean_object* v_x_1188_, lean_object* v_x_1189_){
_start:
{
lean_object* v_ks_1190_; lean_object* v_vs_1191_; lean_object* v___x_1193_; uint8_t v_isShared_1194_; uint8_t v_isSharedCheck_1215_; 
v_ks_1190_ = lean_ctor_get(v_x_1186_, 0);
v_vs_1191_ = lean_ctor_get(v_x_1186_, 1);
v_isSharedCheck_1215_ = !lean_is_exclusive(v_x_1186_);
if (v_isSharedCheck_1215_ == 0)
{
v___x_1193_ = v_x_1186_;
v_isShared_1194_ = v_isSharedCheck_1215_;
goto v_resetjp_1192_;
}
else
{
lean_inc(v_vs_1191_);
lean_inc(v_ks_1190_);
lean_dec(v_x_1186_);
v___x_1193_ = lean_box(0);
v_isShared_1194_ = v_isSharedCheck_1215_;
goto v_resetjp_1192_;
}
v_resetjp_1192_:
{
lean_object* v___x_1195_; uint8_t v___x_1196_; 
v___x_1195_ = lean_array_get_size(v_ks_1190_);
v___x_1196_ = lean_nat_dec_lt(v_x_1187_, v___x_1195_);
if (v___x_1196_ == 0)
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1200_; 
lean_dec(v_x_1187_);
v___x_1197_ = lean_array_push(v_ks_1190_, v_x_1188_);
v___x_1198_ = lean_array_push(v_vs_1191_, v_x_1189_);
if (v_isShared_1194_ == 0)
{
lean_ctor_set(v___x_1193_, 1, v___x_1198_);
lean_ctor_set(v___x_1193_, 0, v___x_1197_);
v___x_1200_ = v___x_1193_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v___x_1197_);
lean_ctor_set(v_reuseFailAlloc_1201_, 1, v___x_1198_);
v___x_1200_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
return v___x_1200_;
}
}
else
{
lean_object* v_k_x27_1202_; uint8_t v___x_1203_; 
v_k_x27_1202_ = lean_array_fget_borrowed(v_ks_1190_, v_x_1187_);
v___x_1203_ = l_Lean_instBEqMVarId_beq(v_x_1188_, v_k_x27_1202_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1205_; 
if (v_isShared_1194_ == 0)
{
v___x_1205_ = v___x_1193_;
goto v_reusejp_1204_;
}
else
{
lean_object* v_reuseFailAlloc_1209_; 
v_reuseFailAlloc_1209_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1209_, 0, v_ks_1190_);
lean_ctor_set(v_reuseFailAlloc_1209_, 1, v_vs_1191_);
v___x_1205_ = v_reuseFailAlloc_1209_;
goto v_reusejp_1204_;
}
v_reusejp_1204_:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; 
v___x_1206_ = lean_unsigned_to_nat(1u);
v___x_1207_ = lean_nat_add(v_x_1187_, v___x_1206_);
lean_dec(v_x_1187_);
v_x_1186_ = v___x_1205_;
v_x_1187_ = v___x_1207_;
goto _start;
}
}
else
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1213_; 
v___x_1210_ = lean_array_fset(v_ks_1190_, v_x_1187_, v_x_1188_);
v___x_1211_ = lean_array_fset(v_vs_1191_, v_x_1187_, v_x_1189_);
lean_dec(v_x_1187_);
if (v_isShared_1194_ == 0)
{
lean_ctor_set(v___x_1193_, 1, v___x_1211_);
lean_ctor_set(v___x_1193_, 0, v___x_1210_);
v___x_1213_ = v___x_1193_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1214_; 
v_reuseFailAlloc_1214_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1214_, 0, v___x_1210_);
lean_ctor_set(v_reuseFailAlloc_1214_, 1, v___x_1211_);
v___x_1213_ = v_reuseFailAlloc_1214_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
return v___x_1213_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_n_1216_, lean_object* v_k_1217_, lean_object* v_v_1218_){
_start:
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1219_ = lean_unsigned_to_nat(0u);
v___x_1220_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_n_1216_, v___x_1219_, v_k_1217_, v_v_1218_);
return v___x_1220_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1221_; 
v___x_1221_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1221_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(lean_object* v_x_1222_, size_t v_x_1223_, size_t v_x_1224_, lean_object* v_x_1225_, lean_object* v_x_1226_){
_start:
{
if (lean_ptr_tag(v_x_1222_) == 0)
{
lean_object* v_es_1227_; size_t v___x_1228_; size_t v___x_1229_; lean_object* v_j_1230_; lean_object* v___x_1231_; uint8_t v___x_1232_; 
v_es_1227_ = lean_ctor_get(v_x_1222_, 0);
v___x_1228_ = ((size_t)31ULL);
v___x_1229_ = lean_usize_land(v_x_1223_, v___x_1228_);
v_j_1230_ = lean_usize_to_nat(v___x_1229_);
v___x_1231_ = lean_array_get_size(v_es_1227_);
v___x_1232_ = lean_nat_dec_lt(v_j_1230_, v___x_1231_);
if (v___x_1232_ == 0)
{
lean_dec(v_j_1230_);
lean_dec(v_x_1226_);
lean_dec(v_x_1225_);
return v_x_1222_;
}
else
{
lean_object* v___x_1234_; uint8_t v_isShared_1235_; uint8_t v_isSharedCheck_1272_; 
lean_inc_ref(v_es_1227_);
v_isSharedCheck_1272_ = !lean_is_exclusive(v_x_1222_);
if (v_isSharedCheck_1272_ == 0)
{
lean_object* v_unused_1273_; 
v_unused_1273_ = lean_ctor_get(v_x_1222_, 0);
lean_dec(v_unused_1273_);
v___x_1234_ = v_x_1222_;
v_isShared_1235_ = v_isSharedCheck_1272_;
goto v_resetjp_1233_;
}
else
{
lean_dec(v_x_1222_);
v___x_1234_ = lean_box(0);
v_isShared_1235_ = v_isSharedCheck_1272_;
goto v_resetjp_1233_;
}
v_resetjp_1233_:
{
lean_object* v_xs_1236_; lean_object* v_v_1237_; lean_object* v___x_1238_; lean_object* v_xs_x27_1239_; lean_object* v___y_1241_; 
v_xs_1236_ = lean_ensure_exclusive_array(v_es_1227_);
v_v_1237_ = lean_array_fget_borrowed(v_xs_1236_, v_j_1230_);
v___x_1238_ = lean_box(0);
v_xs_x27_1239_ = lean_array_fset_exclusive_no_dec(v_xs_1236_, v_j_1230_, v___x_1238_);
switch(lean_obj_tag(v_v_1237_))
{
case 0:
{
lean_object* v_key_1246_; lean_object* v_val_1247_; lean_object* v___x_1249_; uint8_t v_isShared_1250_; uint8_t v_isSharedCheck_1257_; 
v_key_1246_ = lean_ctor_get(v_v_1237_, 0);
v_val_1247_ = lean_ctor_get(v_v_1237_, 1);
v_isSharedCheck_1257_ = !lean_is_exclusive(v_v_1237_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1249_ = v_v_1237_;
v_isShared_1250_ = v_isSharedCheck_1257_;
goto v_resetjp_1248_;
}
else
{
lean_inc(v_val_1247_);
lean_inc(v_key_1246_);
lean_dec(v_v_1237_);
v___x_1249_ = lean_box(0);
v_isShared_1250_ = v_isSharedCheck_1257_;
goto v_resetjp_1248_;
}
v_resetjp_1248_:
{
uint8_t v___x_1251_; 
v___x_1251_ = l_Lean_instBEqMVarId_beq(v_x_1225_, v_key_1246_);
if (v___x_1251_ == 0)
{
lean_object* v___x_1252_; lean_object* v___x_1253_; 
lean_del_object(v___x_1249_);
v___x_1252_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1246_, v_val_1247_, v_x_1225_, v_x_1226_);
v___x_1253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1252_);
v___y_1241_ = v___x_1253_;
goto v___jp_1240_;
}
else
{
lean_object* v___x_1255_; 
lean_dec(v_val_1247_);
lean_dec(v_key_1246_);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 1, v_x_1226_);
lean_ctor_set(v___x_1249_, 0, v_x_1225_);
v___x_1255_ = v___x_1249_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v_x_1225_);
lean_ctor_set(v_reuseFailAlloc_1256_, 1, v_x_1226_);
v___x_1255_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
v___y_1241_ = v___x_1255_;
goto v___jp_1240_;
}
}
}
}
case 1:
{
lean_object* v_node_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1270_; 
v_node_1258_ = lean_ctor_get(v_v_1237_, 0);
v_isSharedCheck_1270_ = !lean_is_exclusive(v_v_1237_);
if (v_isSharedCheck_1270_ == 0)
{
v___x_1260_ = v_v_1237_;
v_isShared_1261_ = v_isSharedCheck_1270_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_node_1258_);
lean_dec(v_v_1237_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1270_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
size_t v___x_1262_; size_t v___x_1263_; size_t v___x_1264_; size_t v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1268_; 
v___x_1262_ = ((size_t)5ULL);
v___x_1263_ = lean_usize_shift_right(v_x_1223_, v___x_1262_);
v___x_1264_ = ((size_t)1ULL);
v___x_1265_ = lean_usize_add(v_x_1224_, v___x_1264_);
v___x_1266_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_node_1258_, v___x_1263_, v___x_1265_, v_x_1225_, v_x_1226_);
if (v_isShared_1261_ == 0)
{
lean_ctor_set(v___x_1260_, 0, v___x_1266_);
v___x_1268_ = v___x_1260_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v___x_1266_);
v___x_1268_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
v___y_1241_ = v___x_1268_;
goto v___jp_1240_;
}
}
}
case 2:
{
lean_object* v___x_1271_; 
v___x_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1271_, 0, v_x_1225_);
lean_ctor_set(v___x_1271_, 1, v_x_1226_);
v___y_1241_ = v___x_1271_;
goto v___jp_1240_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1240_:
{
lean_object* v___x_1242_; lean_object* v___x_1244_; 
v___x_1242_ = lean_array_fset(v_xs_x27_1239_, v_j_1230_, v___y_1241_);
lean_dec(v_j_1230_);
if (v_isShared_1235_ == 0)
{
lean_ctor_set(v___x_1234_, 0, v___x_1242_);
v___x_1244_ = v___x_1234_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v___x_1242_);
v___x_1244_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
return v___x_1244_;
}
}
}
}
}
else
{
lean_object* v_ks_1274_; lean_object* v_vs_1275_; lean_object* v___x_1277_; uint8_t v_isShared_1278_; uint8_t v_isSharedCheck_1293_; 
v_ks_1274_ = lean_ctor_get(v_x_1222_, 0);
v_vs_1275_ = lean_ctor_get(v_x_1222_, 1);
v_isSharedCheck_1293_ = !lean_is_exclusive(v_x_1222_);
if (v_isSharedCheck_1293_ == 0)
{
v___x_1277_ = v_x_1222_;
v_isShared_1278_ = v_isSharedCheck_1293_;
goto v_resetjp_1276_;
}
else
{
lean_inc(v_vs_1275_);
lean_inc(v_ks_1274_);
lean_dec(v_x_1222_);
v___x_1277_ = lean_box(0);
v_isShared_1278_ = v_isSharedCheck_1293_;
goto v_resetjp_1276_;
}
v_resetjp_1276_:
{
lean_object* v___x_1280_; 
if (v_isShared_1278_ == 0)
{
v___x_1280_ = v___x_1277_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1292_; 
v_reuseFailAlloc_1292_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1292_, 0, v_ks_1274_);
lean_ctor_set(v_reuseFailAlloc_1292_, 1, v_vs_1275_);
v___x_1280_ = v_reuseFailAlloc_1292_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
lean_object* v_newNode_1281_; size_t v___x_1282_; uint8_t v___x_1283_; 
v_newNode_1281_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(v___x_1280_, v_x_1225_, v_x_1226_);
v___x_1282_ = ((size_t)7ULL);
v___x_1283_ = lean_usize_dec_le(v___x_1282_, v_x_1224_);
if (v___x_1283_ == 0)
{
lean_object* v___x_1284_; lean_object* v___x_1285_; uint8_t v___x_1286_; 
v___x_1284_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1281_);
v___x_1285_ = lean_unsigned_to_nat(4u);
v___x_1286_ = lean_nat_dec_lt(v___x_1284_, v___x_1285_);
lean_dec(v___x_1284_);
if (v___x_1286_ == 0)
{
lean_object* v_ks_1287_; lean_object* v_vs_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
v_ks_1287_ = lean_ctor_get(v_newNode_1281_, 0);
lean_inc_ref(v_ks_1287_);
v_vs_1288_ = lean_ctor_get(v_newNode_1281_, 1);
lean_inc_ref(v_vs_1288_);
lean_dec_ref(v_newNode_1281_);
v___x_1289_ = lean_unsigned_to_nat(0u);
v___x_1290_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_1291_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_x_1224_, v_ks_1287_, v_vs_1288_, v___x_1289_, v___x_1290_);
lean_dec_ref(v_vs_1288_);
lean_dec_ref(v_ks_1287_);
return v___x_1291_;
}
else
{
return v_newNode_1281_;
}
}
else
{
return v_newNode_1281_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(size_t v_depth_1294_, lean_object* v_keys_1295_, lean_object* v_vals_1296_, lean_object* v_i_1297_, lean_object* v_entries_1298_){
_start:
{
lean_object* v___x_1299_; uint8_t v___x_1300_; 
v___x_1299_ = lean_array_get_size(v_keys_1295_);
v___x_1300_ = lean_nat_dec_lt(v_i_1297_, v___x_1299_);
if (v___x_1300_ == 0)
{
lean_dec(v_i_1297_);
return v_entries_1298_;
}
else
{
lean_object* v_k_1301_; lean_object* v_v_1302_; uint64_t v___x_1303_; size_t v_h_1304_; size_t v___x_1305_; lean_object* v___x_1306_; size_t v___x_1307_; size_t v___x_1308_; size_t v___x_1309_; size_t v_h_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; 
v_k_1301_ = lean_array_fget_borrowed(v_keys_1295_, v_i_1297_);
v_v_1302_ = lean_array_fget_borrowed(v_vals_1296_, v_i_1297_);
v___x_1303_ = l_Lean_instHashableMVarId_hash(v_k_1301_);
v_h_1304_ = lean_uint64_to_usize(v___x_1303_);
v___x_1305_ = ((size_t)5ULL);
v___x_1306_ = lean_unsigned_to_nat(1u);
v___x_1307_ = ((size_t)1ULL);
v___x_1308_ = lean_usize_sub(v_depth_1294_, v___x_1307_);
v___x_1309_ = lean_usize_mul(v___x_1305_, v___x_1308_);
v_h_1310_ = lean_usize_shift_right(v_h_1304_, v___x_1309_);
v___x_1311_ = lean_nat_add(v_i_1297_, v___x_1306_);
lean_dec(v_i_1297_);
lean_inc(v_v_1302_);
lean_inc(v_k_1301_);
v___x_1312_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_entries_1298_, v_h_1310_, v_depth_1294_, v_k_1301_, v_v_1302_);
v_i_1297_ = v___x_1311_;
v_entries_1298_ = v___x_1312_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_depth_1314_, lean_object* v_keys_1315_, lean_object* v_vals_1316_, lean_object* v_i_1317_, lean_object* v_entries_1318_){
_start:
{
size_t v_depth_boxed_1319_; lean_object* v_res_1320_; 
v_depth_boxed_1319_ = lean_unbox_usize(v_depth_1314_);
lean_dec(v_depth_1314_);
v_res_1320_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_boxed_1319_, v_keys_1315_, v_vals_1316_, v_i_1317_, v_entries_1318_);
lean_dec_ref(v_vals_1316_);
lean_dec_ref(v_keys_1315_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_1321_, lean_object* v_x_1322_, lean_object* v_x_1323_, lean_object* v_x_1324_, lean_object* v_x_1325_){
_start:
{
size_t v_x_4202__boxed_1326_; size_t v_x_4203__boxed_1327_; lean_object* v_res_1328_; 
v_x_4202__boxed_1326_ = lean_unbox_usize(v_x_1322_);
lean_dec(v_x_1322_);
v_x_4203__boxed_1327_ = lean_unbox_usize(v_x_1323_);
lean_dec(v_x_1323_);
v_res_1328_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1321_, v_x_4202__boxed_1326_, v_x_4203__boxed_1327_, v_x_1324_, v_x_1325_);
return v_res_1328_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(lean_object* v_x_1329_, lean_object* v_x_1330_, lean_object* v_x_1331_){
_start:
{
uint64_t v___x_1332_; size_t v___x_1333_; size_t v___x_1334_; lean_object* v___x_1335_; 
v___x_1332_ = l_Lean_instHashableMVarId_hash(v_x_1330_);
v___x_1333_ = lean_uint64_to_usize(v___x_1332_);
v___x_1334_ = ((size_t)1ULL);
v___x_1335_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1329_, v___x_1333_, v___x_1334_, v_x_1330_, v_x_1331_);
return v___x_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(lean_object* v_mvarId_1336_, lean_object* v_val_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v___x_1340_; lean_object* v_mctx_1341_; lean_object* v_cache_1342_; lean_object* v_zetaDeltaFVarIds_1343_; lean_object* v_postponed_1344_; lean_object* v_diag_1345_; lean_object* v___x_1347_; uint8_t v_isShared_1348_; uint8_t v_isSharedCheck_1374_; 
v___x_1340_ = lean_st_ref_take(v___y_1338_);
v_mctx_1341_ = lean_ctor_get(v___x_1340_, 0);
v_cache_1342_ = lean_ctor_get(v___x_1340_, 1);
v_zetaDeltaFVarIds_1343_ = lean_ctor_get(v___x_1340_, 2);
v_postponed_1344_ = lean_ctor_get(v___x_1340_, 3);
v_diag_1345_ = lean_ctor_get(v___x_1340_, 4);
v_isSharedCheck_1374_ = !lean_is_exclusive(v___x_1340_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1347_ = v___x_1340_;
v_isShared_1348_ = v_isSharedCheck_1374_;
goto v_resetjp_1346_;
}
else
{
lean_inc(v_diag_1345_);
lean_inc(v_postponed_1344_);
lean_inc(v_zetaDeltaFVarIds_1343_);
lean_inc(v_cache_1342_);
lean_inc(v_mctx_1341_);
lean_dec(v___x_1340_);
v___x_1347_ = lean_box(0);
v_isShared_1348_ = v_isSharedCheck_1374_;
goto v_resetjp_1346_;
}
v_resetjp_1346_:
{
lean_object* v_depth_1349_; lean_object* v_levelAssignDepth_1350_; lean_object* v_lmvarCounter_1351_; lean_object* v_mvarCounter_1352_; lean_object* v_lDecls_1353_; lean_object* v_decls_1354_; lean_object* v_userNames_1355_; lean_object* v_lAssignment_1356_; lean_object* v_eAssignment_1357_; lean_object* v_dAssignment_1358_; lean_object* v_instanceTypedMVars_1359_; lean_object* v___x_1361_; uint8_t v_isShared_1362_; uint8_t v_isSharedCheck_1373_; 
v_depth_1349_ = lean_ctor_get(v_mctx_1341_, 0);
v_levelAssignDepth_1350_ = lean_ctor_get(v_mctx_1341_, 1);
v_lmvarCounter_1351_ = lean_ctor_get(v_mctx_1341_, 2);
v_mvarCounter_1352_ = lean_ctor_get(v_mctx_1341_, 3);
v_lDecls_1353_ = lean_ctor_get(v_mctx_1341_, 4);
v_decls_1354_ = lean_ctor_get(v_mctx_1341_, 5);
v_userNames_1355_ = lean_ctor_get(v_mctx_1341_, 6);
v_lAssignment_1356_ = lean_ctor_get(v_mctx_1341_, 7);
v_eAssignment_1357_ = lean_ctor_get(v_mctx_1341_, 8);
v_dAssignment_1358_ = lean_ctor_get(v_mctx_1341_, 9);
v_instanceTypedMVars_1359_ = lean_ctor_get(v_mctx_1341_, 10);
v_isSharedCheck_1373_ = !lean_is_exclusive(v_mctx_1341_);
if (v_isSharedCheck_1373_ == 0)
{
v___x_1361_ = v_mctx_1341_;
v_isShared_1362_ = v_isSharedCheck_1373_;
goto v_resetjp_1360_;
}
else
{
lean_inc(v_instanceTypedMVars_1359_);
lean_inc(v_dAssignment_1358_);
lean_inc(v_eAssignment_1357_);
lean_inc(v_lAssignment_1356_);
lean_inc(v_userNames_1355_);
lean_inc(v_decls_1354_);
lean_inc(v_lDecls_1353_);
lean_inc(v_mvarCounter_1352_);
lean_inc(v_lmvarCounter_1351_);
lean_inc(v_levelAssignDepth_1350_);
lean_inc(v_depth_1349_);
lean_dec(v_mctx_1341_);
v___x_1361_ = lean_box(0);
v_isShared_1362_ = v_isSharedCheck_1373_;
goto v_resetjp_1360_;
}
v_resetjp_1360_:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1366_; 
v___x_1363_ = lean_box(0);
v___x_1364_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(v_eAssignment_1357_, v_mvarId_1336_, v_val_1337_);
if (v_isShared_1362_ == 0)
{
lean_ctor_set(v___x_1361_, 8, v___x_1364_);
v___x_1366_ = v___x_1361_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_depth_1349_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v_levelAssignDepth_1350_);
lean_ctor_set(v_reuseFailAlloc_1372_, 2, v_lmvarCounter_1351_);
lean_ctor_set(v_reuseFailAlloc_1372_, 3, v_mvarCounter_1352_);
lean_ctor_set(v_reuseFailAlloc_1372_, 4, v_lDecls_1353_);
lean_ctor_set(v_reuseFailAlloc_1372_, 5, v_decls_1354_);
lean_ctor_set(v_reuseFailAlloc_1372_, 6, v_userNames_1355_);
lean_ctor_set(v_reuseFailAlloc_1372_, 7, v_lAssignment_1356_);
lean_ctor_set(v_reuseFailAlloc_1372_, 8, v___x_1364_);
lean_ctor_set(v_reuseFailAlloc_1372_, 9, v_dAssignment_1358_);
lean_ctor_set(v_reuseFailAlloc_1372_, 10, v_instanceTypedMVars_1359_);
v___x_1366_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
lean_object* v___x_1368_; 
if (v_isShared_1348_ == 0)
{
lean_ctor_set(v___x_1347_, 0, v___x_1366_);
v___x_1368_ = v___x_1347_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v___x_1366_);
lean_ctor_set(v_reuseFailAlloc_1371_, 1, v_cache_1342_);
lean_ctor_set(v_reuseFailAlloc_1371_, 2, v_zetaDeltaFVarIds_1343_);
lean_ctor_set(v_reuseFailAlloc_1371_, 3, v_postponed_1344_);
lean_ctor_set(v_reuseFailAlloc_1371_, 4, v_diag_1345_);
v___x_1368_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1369_ = lean_st_ref_put(v___y_1338_, v___x_1368_);
v___x_1370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1363_);
return v___x_1370_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg___boxed(lean_object* v_mvarId_1375_, lean_object* v_val_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_){
_start:
{
lean_object* v_res_1379_; 
v_res_1379_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1375_, v_val_1376_, v___y_1377_);
lean_dec(v___y_1377_);
return v_res_1379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___lam__0(lean_object* v_mvarId_1380_, lean_object* v_rule_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
lean_object* v___x_1389_; 
lean_inc(v_mvarId_1380_);
v___x_1389_ = l_Lean_MVarId_getDecl(v_mvarId_1380_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_);
if (lean_ptr_tag(v___x_1389_) == 0)
{
lean_object* v_a_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1478_; 
v_a_1390_ = lean_ctor_get(v___x_1389_, 0);
v_isSharedCheck_1478_ = !lean_is_exclusive(v___x_1389_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1392_ = v___x_1389_;
v_isShared_1393_ = v_isSharedCheck_1478_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_a_1390_);
lean_dec(v___x_1389_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1478_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v___x_1394_; lean_object* v_mctx_1395_; lean_object* v___y_1397_; lean_object* v_expr_1416_; lean_object* v_pattern_1417_; lean_object* v_resultPos_1418_; lean_object* v_type_1419_; uint8_t v___x_1420_; lean_object* v___x_1421_; 
v___x_1394_ = lean_st_ref_get(v___y_1385_);
v_mctx_1395_ = lean_ctor_get(v___x_1394_, 0);
lean_inc_ref(v_mctx_1395_);
lean_dec(v___x_1394_);
v_expr_1416_ = lean_ctor_get(v_rule_1381_, 0);
lean_inc_ref(v_expr_1416_);
v_pattern_1417_ = lean_ctor_get(v_rule_1381_, 1);
lean_inc_ref_n(v_pattern_1417_, 2);
v_resultPos_1418_ = lean_ctor_get(v_rule_1381_, 2);
lean_inc(v_resultPos_1418_);
lean_dec_ref(v_rule_1381_);
v_type_1419_ = lean_ctor_get(v_a_1390_, 2);
lean_inc_ref(v_type_1419_);
lean_dec(v_a_1390_);
v___x_1420_ = 1;
v___x_1421_ = l_Lean_Meta_Sym_Pattern_unify_x3f(v_pattern_1417_, v_type_1419_, v___x_1420_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_);
if (lean_ptr_tag(v___x_1421_) == 0)
{
lean_object* v_a_1422_; 
v_a_1422_ = lean_ctor_get(v___x_1421_, 0);
lean_inc(v_a_1422_);
lean_dec_ref_known(v___x_1421_, 1);
if (lean_obj_tag(v_a_1422_) == 1)
{
lean_object* v_val_1423_; lean_object* v___x_1425_; uint8_t v_isShared_1426_; uint8_t v_isSharedCheck_1469_; 
v_val_1423_ = lean_ctor_get(v_a_1422_, 0);
v_isSharedCheck_1469_ = !lean_is_exclusive(v_a_1422_);
if (v_isSharedCheck_1469_ == 0)
{
v___x_1425_ = v_a_1422_;
v_isShared_1426_ = v_isSharedCheck_1469_;
goto v_resetjp_1424_;
}
else
{
lean_inc(v_val_1423_);
lean_dec(v_a_1422_);
v___x_1425_ = lean_box(0);
v_isShared_1426_ = v_isSharedCheck_1469_;
goto v_resetjp_1424_;
}
v_resetjp_1424_:
{
lean_object* v_args_1427_; uint8_t v_assignedOld_1428_; lean_object* v_unresolvedInsts_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; uint8_t v___x_1432_; 
v_args_1427_ = lean_ctor_get(v_val_1423_, 1);
v_assignedOld_1428_ = lean_ctor_get_uint8(v_val_1423_, sizeof(void*)*3);
v_unresolvedInsts_1429_ = lean_ctor_get(v_val_1423_, 2);
v___x_1430_ = lean_array_get_size(v_unresolvedInsts_1429_);
v___x_1431_ = lean_unsigned_to_nat(0u);
v___x_1432_ = lean_nat_dec_eq(v___x_1430_, v___x_1431_);
if (v___x_1432_ == 0)
{
lean_del_object(v___x_1425_);
lean_dec(v_val_1423_);
lean_dec(v_resultPos_1418_);
lean_dec_ref(v_pattern_1417_);
lean_dec_ref(v_expr_1416_);
lean_dec(v_mvarId_1380_);
v___y_1397_ = v___y_1385_;
goto v___jp_1396_;
}
else
{
lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1436_; uint8_t v_isShared_1437_; uint8_t v_isSharedCheck_1467_; 
lean_del_object(v___x_1392_);
lean_inc(v_val_1423_);
v___x_1433_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(v_expr_1416_, v_pattern_1417_, v_val_1423_);
lean_dec_ref(v_pattern_1417_);
v___x_1434_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1380_, v___x_1433_, v___y_1385_);
v_isSharedCheck_1467_ = !lean_is_exclusive(v___x_1434_);
if (v_isSharedCheck_1467_ == 0)
{
lean_object* v_unused_1468_; 
v_unused_1468_ = lean_ctor_get(v___x_1434_, 0);
lean_dec(v_unused_1468_);
v___x_1436_ = v___x_1434_;
v_isShared_1437_ = v_isSharedCheck_1467_;
goto v_resetjp_1435_;
}
else
{
lean_dec(v___x_1434_);
v___x_1436_ = lean_box(0);
v_isShared_1437_ = v_isSharedCheck_1467_;
goto v_resetjp_1435_;
}
v_resetjp_1435_:
{
if (v_assignedOld_1428_ == 0)
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1441_; 
lean_dec_ref(v_mctx_1395_);
v___x_1438_ = lean_box(0);
v___x_1439_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(v_val_1423_, v_resultPos_1418_, v___x_1438_);
lean_dec(v_val_1423_);
if (v_isShared_1426_ == 0)
{
lean_ctor_set(v___x_1425_, 0, v___x_1439_);
v___x_1441_ = v___x_1425_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v___x_1439_);
v___x_1441_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
lean_object* v___x_1443_; 
if (v_isShared_1437_ == 0)
{
lean_ctor_set(v___x_1436_, 0, v___x_1441_);
v___x_1443_ = v___x_1436_;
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
else
{
lean_object* v_mvarCounter_1446_; lean_object* v___x_1447_; 
lean_inc_ref(v_args_1427_);
lean_del_object(v___x_1436_);
lean_dec(v_val_1423_);
lean_dec(v_resultPos_1418_);
v_mvarCounter_1446_ = lean_ctor_get(v_mctx_1395_, 3);
lean_inc(v_mvarCounter_1446_);
lean_dec_ref(v_mctx_1395_);
v___x_1447_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(v_args_1427_, v_mvarCounter_1446_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_);
lean_dec(v_mvarCounter_1446_);
lean_dec_ref(v_args_1427_);
if (lean_ptr_tag(v___x_1447_) == 0)
{
lean_object* v_a_1448_; lean_object* v___x_1450_; uint8_t v_isShared_1451_; uint8_t v_isSharedCheck_1458_; 
v_a_1448_ = lean_ctor_get(v___x_1447_, 0);
v_isSharedCheck_1458_ = !lean_is_exclusive(v___x_1447_);
if (v_isSharedCheck_1458_ == 0)
{
v___x_1450_ = v___x_1447_;
v_isShared_1451_ = v_isSharedCheck_1458_;
goto v_resetjp_1449_;
}
else
{
lean_inc(v_a_1448_);
lean_dec(v___x_1447_);
v___x_1450_ = lean_box(0);
v_isShared_1451_ = v_isSharedCheck_1458_;
goto v_resetjp_1449_;
}
v_resetjp_1449_:
{
lean_object* v___x_1453_; 
if (v_isShared_1426_ == 0)
{
lean_ctor_set(v___x_1425_, 0, v_a_1448_);
v___x_1453_ = v___x_1425_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v_a_1448_);
v___x_1453_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
lean_object* v___x_1455_; 
if (v_isShared_1451_ == 0)
{
lean_ctor_set(v___x_1450_, 0, v___x_1453_);
v___x_1455_ = v___x_1450_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v___x_1453_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
}
else
{
lean_object* v_a_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1466_; 
lean_del_object(v___x_1425_);
v_a_1459_ = lean_ctor_get(v___x_1447_, 0);
v_isSharedCheck_1466_ = !lean_is_exclusive(v___x_1447_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1461_ = v___x_1447_;
v_isShared_1462_ = v_isSharedCheck_1466_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_a_1459_);
lean_dec(v___x_1447_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1466_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1464_; 
if (v_isShared_1462_ == 0)
{
v___x_1464_ = v___x_1461_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v_a_1459_);
v___x_1464_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
return v___x_1464_;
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
lean_dec(v_a_1422_);
lean_dec(v_resultPos_1418_);
lean_dec_ref(v_pattern_1417_);
lean_dec_ref(v_expr_1416_);
lean_dec(v_mvarId_1380_);
v___y_1397_ = v___y_1385_;
goto v___jp_1396_;
}
}
else
{
lean_object* v_a_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1477_; 
lean_dec(v_resultPos_1418_);
lean_dec_ref(v_pattern_1417_);
lean_dec_ref(v_expr_1416_);
lean_dec_ref(v_mctx_1395_);
lean_del_object(v___x_1392_);
lean_dec(v_mvarId_1380_);
v_a_1470_ = lean_ctor_get(v___x_1421_, 0);
v_isSharedCheck_1477_ = !lean_is_exclusive(v___x_1421_);
if (v_isSharedCheck_1477_ == 0)
{
v___x_1472_ = v___x_1421_;
v_isShared_1473_ = v_isSharedCheck_1477_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_a_1470_);
lean_dec(v___x_1421_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1477_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
lean_object* v___x_1475_; 
if (v_isShared_1473_ == 0)
{
v___x_1475_ = v___x_1472_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v_a_1470_);
v___x_1475_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
return v___x_1475_;
}
}
}
v___jp_1396_:
{
lean_object* v___x_1398_; lean_object* v_cache_1399_; lean_object* v_zetaDeltaFVarIds_1400_; lean_object* v_postponed_1401_; lean_object* v_diag_1402_; lean_object* v___x_1404_; uint8_t v_isShared_1405_; uint8_t v_isSharedCheck_1414_; 
v___x_1398_ = lean_st_ref_take(v___y_1397_);
v_cache_1399_ = lean_ctor_get(v___x_1398_, 1);
v_zetaDeltaFVarIds_1400_ = lean_ctor_get(v___x_1398_, 2);
v_postponed_1401_ = lean_ctor_get(v___x_1398_, 3);
v_diag_1402_ = lean_ctor_get(v___x_1398_, 4);
v_isSharedCheck_1414_ = !lean_is_exclusive(v___x_1398_);
if (v_isSharedCheck_1414_ == 0)
{
lean_object* v_unused_1415_; 
v_unused_1415_ = lean_ctor_get(v___x_1398_, 0);
lean_dec(v_unused_1415_);
v___x_1404_ = v___x_1398_;
v_isShared_1405_ = v_isSharedCheck_1414_;
goto v_resetjp_1403_;
}
else
{
lean_inc(v_diag_1402_);
lean_inc(v_postponed_1401_);
lean_inc(v_zetaDeltaFVarIds_1400_);
lean_inc(v_cache_1399_);
lean_dec(v___x_1398_);
v___x_1404_ = lean_box(0);
v_isShared_1405_ = v_isSharedCheck_1414_;
goto v_resetjp_1403_;
}
v_resetjp_1403_:
{
lean_object* v___x_1407_; 
if (v_isShared_1405_ == 0)
{
lean_ctor_set(v___x_1404_, 0, v_mctx_1395_);
v___x_1407_ = v___x_1404_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v_mctx_1395_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v_cache_1399_);
lean_ctor_set(v_reuseFailAlloc_1413_, 2, v_zetaDeltaFVarIds_1400_);
lean_ctor_set(v_reuseFailAlloc_1413_, 3, v_postponed_1401_);
lean_ctor_set(v_reuseFailAlloc_1413_, 4, v_diag_1402_);
v___x_1407_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1411_; 
v___x_1408_ = lean_st_ref_put(v___y_1397_, v___x_1407_);
v___x_1409_ = lean_box(0);
if (v_isShared_1393_ == 0)
{
lean_ctor_set(v___x_1392_, 0, v___x_1409_);
v___x_1411_ = v___x_1392_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v___x_1409_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
return v___x_1411_;
}
}
}
}
}
}
else
{
lean_object* v_a_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1486_; 
lean_dec_ref(v_rule_1381_);
lean_dec(v_mvarId_1380_);
v_a_1479_ = lean_ctor_get(v___x_1389_, 0);
v_isSharedCheck_1486_ = !lean_is_exclusive(v___x_1389_);
if (v_isSharedCheck_1486_ == 0)
{
v___x_1481_ = v___x_1389_;
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_a_1479_);
lean_dec(v___x_1389_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1484_; 
if (v_isShared_1482_ == 0)
{
v___x_1484_ = v___x_1481_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v_a_1479_);
v___x_1484_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
return v___x_1484_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___lam__0___boxed(lean_object* v_mvarId_1487_, lean_object* v_rule_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l_Lean_Meta_Sym_BackwardRule_apply___lam__0(v_mvarId_1487_, v_rule_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_);
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
lean_dec(v___y_1492_);
lean_dec_ref(v___y_1491_);
lean_dec(v___y_1490_);
lean_dec_ref(v___y_1489_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply(lean_object* v_mvarId_1497_, lean_object* v_rule_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_){
_start:
{
lean_object* v___f_1506_; lean_object* v___x_1507_; 
lean_inc(v_mvarId_1497_);
v___f_1506_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_BackwardRule_apply___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1506_, 0, v_mvarId_1497_);
lean_closure_set(v___f_1506_, 1, v_rule_1498_);
v___x_1507_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1497_, v___f_1506_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_, v_a_1504_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___boxed(lean_object* v_mvarId_1508_, lean_object* v_rule_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_){
_start:
{
lean_object* v_res_1517_; 
v_res_1517_ = l_Lean_Meta_Sym_BackwardRule_apply(v_mvarId_1508_, v_rule_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_);
lean_dec(v_a_1515_);
lean_dec_ref(v_a_1514_);
lean_dec(v_a_1513_);
lean_dec_ref(v_a_1512_);
lean_dec(v_a_1511_);
lean_dec_ref(v_a_1510_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0(lean_object* v_mvarId_1518_, lean_object* v_val_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1518_, v_val_1519_, v___y_1523_);
return v___x_1527_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___boxed(lean_object* v_mvarId_1528_, lean_object* v_val_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
lean_object* v_res_1537_; 
v_res_1537_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0(v_mvarId_1528_, v_val_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_);
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec(v___y_1533_);
lean_dec_ref(v___y_1532_);
lean_dec(v___y_1531_);
lean_dec_ref(v___y_1530_);
return v_res_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0(lean_object* v_00_u03b2_1538_, lean_object* v_x_1539_, lean_object* v_x_1540_, lean_object* v_x_1541_){
_start:
{
lean_object* v___x_1542_; 
v___x_1542_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(v_x_1539_, v_x_1540_, v_x_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1543_, lean_object* v_x_1544_, size_t v_x_1545_, size_t v_x_1546_, lean_object* v_x_1547_, lean_object* v_x_1548_){
_start:
{
lean_object* v___x_1549_; 
v___x_1549_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1544_, v_x_1545_, v_x_1546_, v_x_1547_, v_x_1548_);
return v___x_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1550_, lean_object* v_x_1551_, lean_object* v_x_1552_, lean_object* v_x_1553_, lean_object* v_x_1554_, lean_object* v_x_1555_){
_start:
{
size_t v_x_4644__boxed_1556_; size_t v_x_4645__boxed_1557_; lean_object* v_res_1558_; 
v_x_4644__boxed_1556_ = lean_unbox_usize(v_x_1552_);
lean_dec(v_x_1552_);
v_x_4645__boxed_1557_ = lean_unbox_usize(v_x_1553_);
lean_dec(v_x_1553_);
v_res_1558_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2(v_00_u03b2_1550_, v_x_1551_, v_x_4644__boxed_1556_, v_x_4645__boxed_1557_, v_x_1554_, v_x_1555_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_1559_, lean_object* v_n_1560_, lean_object* v_k_1561_, lean_object* v_v_1562_){
_start:
{
lean_object* v___x_1563_; 
v___x_1563_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(v_n_1560_, v_k_1561_, v_v_1562_);
return v___x_1563_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_1564_, size_t v_depth_1565_, lean_object* v_keys_1566_, lean_object* v_vals_1567_, lean_object* v_heq_1568_, lean_object* v_i_1569_, lean_object* v_entries_1570_){
_start:
{
lean_object* v___x_1571_; 
v___x_1571_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_1565_, v_keys_1566_, v_vals_1567_, v_i_1569_, v_entries_1570_);
return v___x_1571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1572_, lean_object* v_depth_1573_, lean_object* v_keys_1574_, lean_object* v_vals_1575_, lean_object* v_heq_1576_, lean_object* v_i_1577_, lean_object* v_entries_1578_){
_start:
{
size_t v_depth_boxed_1579_; lean_object* v_res_1580_; 
v_depth_boxed_1579_ = lean_unbox_usize(v_depth_1573_);
lean_dec(v_depth_1573_);
v_res_1580_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5(v_00_u03b2_1572_, v_depth_boxed_1579_, v_keys_1574_, v_vals_1575_, v_heq_1576_, v_i_1577_, v_entries_1578_);
lean_dec_ref(v_vals_1575_);
lean_dec_ref(v_keys_1574_);
return v_res_1580_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1581_, lean_object* v_x_1582_, lean_object* v_x_1583_, lean_object* v_x_1584_, lean_object* v_x_1585_){
_start:
{
lean_object* v___x_1586_; 
v___x_1586_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_x_1582_, v_x_1583_, v_x_1584_, v_x_1585_);
return v___x_1586_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(lean_object* v_msgData_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v___x_1593_; lean_object* v_env_1594_; uint8_t v___x_1595_; lean_object* v_env_1596_; lean_object* v___x_1597_; lean_object* v_toCold_1598_; lean_object* v_mctx_1599_; lean_object* v_lctx_1600_; lean_object* v_options_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; 
v___x_1593_ = lean_st_ref_get(v___y_1591_);
v_env_1594_ = lean_ctor_get(v___x_1593_, 0);
lean_inc_ref(v_env_1594_);
lean_dec(v___x_1593_);
v___x_1595_ = 0;
v_env_1596_ = l_Lean_Environment_setRecordingDeps(v_env_1594_, v___x_1595_);
v___x_1597_ = lean_st_ref_get(v___y_1589_);
v_toCold_1598_ = lean_ctor_get(v___y_1590_, 0);
v_mctx_1599_ = lean_ctor_get(v___x_1597_, 0);
lean_inc_ref(v_mctx_1599_);
lean_dec(v___x_1597_);
v_lctx_1600_ = lean_ctor_get(v___y_1588_, 2);
v_options_1601_ = lean_ctor_get(v_toCold_1598_, 2);
lean_inc_ref(v_options_1601_);
lean_inc_ref(v_lctx_1600_);
v___x_1602_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1602_, 0, v_env_1596_);
lean_ctor_set(v___x_1602_, 1, v_mctx_1599_);
lean_ctor_set(v___x_1602_, 2, v_lctx_1600_);
lean_ctor_set(v___x_1602_, 3, v_options_1601_);
v___x_1603_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1603_, 0, v___x_1602_);
lean_ctor_set(v___x_1603_, 1, v_msgData_1587_);
v___x_1604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1604_, 0, v___x_1603_);
return v___x_1604_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0___boxed(lean_object* v_msgData_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_){
_start:
{
lean_object* v_res_1611_; 
v_res_1611_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(v_msgData_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
return v_res_1611_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(lean_object* v_msg_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_){
_start:
{
lean_object* v_ref_1618_; lean_object* v___x_1619_; lean_object* v_a_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1628_; 
v_ref_1618_ = lean_ctor_get(v___y_1615_, 2);
v___x_1619_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(v_msg_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_);
v_a_1620_ = lean_ctor_get(v___x_1619_, 0);
v_isSharedCheck_1628_ = !lean_is_exclusive(v___x_1619_);
if (v_isSharedCheck_1628_ == 0)
{
v___x_1622_ = v___x_1619_;
v_isShared_1623_ = v_isSharedCheck_1628_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_a_1620_);
lean_dec(v___x_1619_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1628_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v___x_1624_; lean_object* v___x_1626_; 
lean_inc(v_ref_1618_);
v___x_1624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1624_, 0, v_ref_1618_);
lean_ctor_set(v___x_1624_, 1, v_a_1620_);
if (v_isShared_1623_ == 0)
{
lean_ctor_set_tag(v___x_1622_, 1);
lean_ctor_set(v___x_1622_, 0, v___x_1624_);
v___x_1626_ = v___x_1622_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v___x_1624_);
v___x_1626_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
return v___x_1626_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg___boxed(lean_object* v_msg_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_){
_start:
{
lean_object* v_res_1635_; 
v_res_1635_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v_msg_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_);
lean_dec(v___y_1633_);
lean_dec_ref(v___y_1632_);
lean_dec(v___y_1631_);
lean_dec_ref(v___y_1630_);
return v_res_1635_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1(void){
_start:
{
lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1637_ = ((lean_object*)(l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__0));
v___x_1638_ = l_Lean_stringToMessageData(v___x_1637_);
return v___x_1638_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3(void){
_start:
{
lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1640_ = ((lean_object*)(l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__2));
v___x_1641_ = l_Lean_stringToMessageData(v___x_1640_);
return v___x_1641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27(lean_object* v_mvarId_1642_, lean_object* v_rule_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_){
_start:
{
lean_object* v___x_1651_; 
lean_inc_ref(v_rule_1643_);
lean_inc(v_mvarId_1642_);
v___x_1651_ = l_Lean_Meta_Sym_BackwardRule_apply(v_mvarId_1642_, v_rule_1643_, v_a_1644_, v_a_1645_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_);
if (lean_ptr_tag(v___x_1651_) == 0)
{
lean_object* v_a_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1669_; 
v_a_1652_ = lean_ctor_get(v___x_1651_, 0);
v_isSharedCheck_1669_ = !lean_is_exclusive(v___x_1651_);
if (v_isSharedCheck_1669_ == 0)
{
v___x_1654_ = v___x_1651_;
v_isShared_1655_ = v_isSharedCheck_1669_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_a_1652_);
lean_dec(v___x_1651_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1669_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
if (lean_obj_tag(v_a_1652_) == 1)
{
lean_object* v_mvarIds_1656_; lean_object* v___x_1658_; 
lean_dec_ref(v_rule_1643_);
lean_dec(v_mvarId_1642_);
v_mvarIds_1656_ = lean_ctor_get(v_a_1652_, 0);
lean_inc(v_mvarIds_1656_);
lean_dec_ref_known(v_a_1652_, 1);
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 0, v_mvarIds_1656_);
v___x_1658_ = v___x_1654_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_mvarIds_1656_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
return v___x_1658_;
}
}
else
{
lean_object* v_expr_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
lean_del_object(v___x_1654_);
lean_dec(v_a_1652_);
v_expr_1660_ = lean_ctor_get(v_rule_1643_, 0);
lean_inc_ref(v_expr_1660_);
lean_dec_ref(v_rule_1643_);
v___x_1661_ = lean_obj_once(&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1, &l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1_once, _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1);
v___x_1662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1662_, 0, v_mvarId_1642_);
v___x_1663_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1663_, 0, v___x_1661_);
lean_ctor_set(v___x_1663_, 1, v___x_1662_);
v___x_1664_ = lean_obj_once(&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3, &l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3_once, _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3);
v___x_1665_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1663_);
lean_ctor_set(v___x_1665_, 1, v___x_1664_);
v___x_1666_ = l_Lean_indentExpr(v_expr_1660_);
v___x_1667_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1665_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v___x_1667_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_);
return v___x_1668_;
}
}
}
else
{
lean_object* v_a_1670_; lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1677_; 
lean_dec_ref(v_rule_1643_);
lean_dec(v_mvarId_1642_);
v_a_1670_ = lean_ctor_get(v___x_1651_, 0);
v_isSharedCheck_1677_ = !lean_is_exclusive(v___x_1651_);
if (v_isSharedCheck_1677_ == 0)
{
v___x_1672_ = v___x_1651_;
v_isShared_1673_ = v_isSharedCheck_1677_;
goto v_resetjp_1671_;
}
else
{
lean_inc(v_a_1670_);
lean_dec(v___x_1651_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1677_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v___x_1675_; 
if (v_isShared_1673_ == 0)
{
v___x_1675_ = v___x_1672_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v_a_1670_);
v___x_1675_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
return v___x_1675_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___boxed(lean_object* v_mvarId_1678_, lean_object* v_rule_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_){
_start:
{
lean_object* v_res_1687_; 
v_res_1687_ = l_Lean_Meta_Sym_BackwardRule_apply_x27(v_mvarId_1678_, v_rule_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_);
lean_dec(v_a_1685_);
lean_dec_ref(v_a_1684_);
lean_dec(v_a_1683_);
lean_dec_ref(v_a_1682_);
lean_dec(v_a_1681_);
lean_dec_ref(v_a_1680_);
return v_res_1687_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0(lean_object* v_00_u03b1_1688_, lean_object* v_msg_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_){
_start:
{
lean_object* v___x_1697_; 
v___x_1697_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v_msg_1689_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_);
return v___x_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___boxed(lean_object* v_00_u03b1_1698_, lean_object* v_msg_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v_res_1707_; 
v_res_1707_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0(v_00_u03b1_1698_, v_msg_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_);
lean_dec(v___y_1705_);
lean_dec_ref(v___y_1704_);
lean_dec(v___y_1703_);
lean_dec_ref(v___y_1702_);
lean_dec(v___y_1701_);
lean_dec_ref(v___y_1700_);
return v_res_1707_;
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
