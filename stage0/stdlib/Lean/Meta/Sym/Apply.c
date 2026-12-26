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
if (lean_obj_tag(v___y_48_) == 0)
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
switch(lean_obj_tag(v_e_81_))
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
if (lean_obj_tag(v___x_111_) == 0)
{
lean_object* v___x_112_; 
v___x_112_ = lean_box(0);
v___y_103_ = v___y_110_;
v___y_104_ = v___x_112_;
goto v___jp_102_;
}
else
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
lean_object* v___x_320_; lean_object* v_v_321_; lean_object* v_bs_x27_322_; lean_object* v___x_323_; lean_object* v___x_324_; size_t v___x_325_; size_t v___x_326_; lean_object* v___x_327_; 
v___x_320_ = lean_unsigned_to_nat(0u);
v_v_321_ = lean_array_uget(v_bs_318_, v_i_317_);
v_bs_x27_322_ = lean_array_uset(v_bs_318_, v_i_317_, v___x_320_);
v___x_323_ = lean_usize_to_nat(v_i_317_);
v___x_324_ = lean_expr_instantiate_rev_range(v_v_321_, v___x_320_, v___x_323_, v_auxVars_315_);
lean_dec(v___x_323_);
lean_dec(v_v_321_);
v___x_325_ = ((size_t)1ULL);
v___x_326_ = lean_usize_add(v_i_317_, v___x_325_);
v___x_327_ = lean_array_uset(v_bs_x27_322_, v_i_317_, v___x_324_);
v_i_317_ = v___x_326_;
v_bs_318_ = v___x_327_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg___boxed(lean_object* v_auxVars_329_, lean_object* v_sz_330_, lean_object* v_i_331_, lean_object* v_bs_332_){
_start:
{
size_t v_sz_boxed_333_; size_t v_i_boxed_334_; lean_object* v_res_335_; 
v_sz_boxed_333_ = lean_unbox_usize(v_sz_330_);
lean_dec(v_sz_330_);
v_i_boxed_334_ = lean_unbox_usize(v_i_331_);
lean_dec(v_i_331_);
v_res_335_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(v_auxVars_329_, v_sz_boxed_333_, v_i_boxed_334_, v_bs_332_);
lean_dec_ref(v_auxVars_329_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(lean_object* v_pattern_340_){
_start:
{
lean_object* v_varTypes_341_; lean_object* v_varInfos_x3f_342_; lean_object* v_pattern_343_; lean_object* v_numArgs_344_; lean_object* v___y_346_; 
v_varTypes_341_ = lean_ctor_get(v_pattern_340_, 1);
lean_inc_ref(v_varTypes_341_);
v_varInfos_x3f_342_ = lean_ctor_get(v_pattern_340_, 2);
v_pattern_343_ = lean_ctor_get(v_pattern_340_, 3);
lean_inc_ref(v_pattern_343_);
v_numArgs_344_ = lean_array_get_size(v_varTypes_341_);
if (lean_obj_tag(v_varInfos_x3f_342_) == 1)
{
lean_object* v_val_359_; size_t v_sz_360_; size_t v___x_361_; lean_object* v___x_362_; 
v_val_359_ = lean_ctor_get(v_varInfos_x3f_342_, 0);
v_sz_360_ = lean_array_size(v_val_359_);
v___x_361_ = ((size_t)0ULL);
lean_inc(v_val_359_);
v___x_362_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4(v_sz_360_, v___x_361_, v_val_359_);
v___y_346_ = v___x_362_;
goto v___jp_345_;
}
else
{
uint8_t v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_363_ = 0;
v___x_364_ = lean_box(v___x_363_);
v___x_365_ = lean_mk_array(v_numArgs_344_, v___x_364_);
v___y_346_ = v___x_365_;
goto v___jp_345_;
}
v___jp_345_:
{
size_t v_sz_347_; size_t v___x_348_; lean_object* v_auxVars_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v_found_352_; lean_object* v_argTypes_353_; lean_object* v___x_354_; lean_object* v_fst_355_; lean_object* v_snd_356_; lean_object* v___x_357_; lean_object* v___x_358_; 
v_sz_347_ = lean_array_size(v_varTypes_341_);
v___x_348_ = ((size_t)0ULL);
lean_inc_ref(v_varTypes_341_);
v_auxVars_349_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(v_sz_347_, v___x_348_, v_varTypes_341_);
v___x_350_ = lean_unsigned_to_nat(0u);
v___x_351_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__1));
v_found_352_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(v_pattern_340_, v_pattern_343_, v___x_350_, v___y_346_);
lean_dec_ref(v_pattern_343_);
lean_dec_ref(v_pattern_340_);
v_argTypes_353_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(v_auxVars_349_, v_sz_347_, v___x_348_, v_varTypes_341_);
v___x_354_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(v_numArgs_344_, v_found_352_, v_numArgs_344_, v_auxVars_349_, v_argTypes_353_, v___x_350_, v___x_351_);
lean_dec_ref(v_argTypes_353_);
lean_dec_ref(v_auxVars_349_);
lean_dec_ref(v_found_352_);
v_fst_355_ = lean_ctor_get(v___x_354_, 0);
lean_inc(v_fst_355_);
v_snd_356_ = lean_ctor_get(v___x_354_, 1);
lean_inc(v_snd_356_);
lean_dec_ref(v___x_354_);
v___x_357_ = l_Array_append___redArg(v_snd_356_, v_fst_355_);
lean_dec(v_fst_355_);
v___x_358_ = lean_array_to_list(v___x_357_);
return v___x_358_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0(lean_object* v_as_366_, size_t v_sz_367_, size_t v_i_368_, lean_object* v_bs_369_){
_start:
{
lean_object* v___x_370_; 
v___x_370_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(v_sz_367_, v_i_368_, v_bs_369_);
return v___x_370_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___boxed(lean_object* v_as_371_, lean_object* v_sz_372_, lean_object* v_i_373_, lean_object* v_bs_374_){
_start:
{
size_t v_sz_boxed_375_; size_t v_i_boxed_376_; lean_object* v_res_377_; 
v_sz_boxed_375_ = lean_unbox_usize(v_sz_372_);
lean_dec(v_sz_372_);
v_i_boxed_376_ = lean_unbox_usize(v_i_373_);
lean_dec(v_i_373_);
v_res_377_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0(v_as_371_, v_sz_boxed_375_, v_i_boxed_376_, v_bs_374_);
lean_dec_ref(v_as_371_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1(lean_object* v_auxVars_378_, lean_object* v_as_379_, size_t v_sz_380_, size_t v_i_381_, lean_object* v_bs_382_){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(v_auxVars_378_, v_sz_380_, v_i_381_, v_bs_382_);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___boxed(lean_object* v_auxVars_384_, lean_object* v_as_385_, lean_object* v_sz_386_, lean_object* v_i_387_, lean_object* v_bs_388_){
_start:
{
size_t v_sz_boxed_389_; size_t v_i_boxed_390_; lean_object* v_res_391_; 
v_sz_boxed_389_ = lean_unbox_usize(v_sz_386_);
lean_dec(v_sz_386_);
v_i_boxed_390_ = lean_unbox_usize(v_i_387_);
lean_dec(v_i_387_);
v_res_391_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1(v_auxVars_384_, v_as_385_, v_sz_boxed_389_, v_i_boxed_390_, v_bs_388_);
lean_dec_ref(v_as_385_);
lean_dec_ref(v_auxVars_384_);
return v_res_391_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2(lean_object* v_upperBound_392_, lean_object* v_found_393_, lean_object* v_argTypes_394_, lean_object* v___x_395_, lean_object* v_next_396_, lean_object* v_upperBound_397_, lean_object* v_inst_398_, lean_object* v_R_399_, lean_object* v_a_400_, uint8_t v_b_401_, lean_object* v_c_402_){
_start:
{
uint8_t v___x_403_; 
v___x_403_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg(v_upperBound_392_, v_found_393_, v_argTypes_394_, v___x_395_, v_next_396_, v_upperBound_397_, v_a_400_, v_b_401_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___boxed(lean_object* v_upperBound_404_, lean_object* v_found_405_, lean_object* v_argTypes_406_, lean_object* v___x_407_, lean_object* v_next_408_, lean_object* v_upperBound_409_, lean_object* v_inst_410_, lean_object* v_R_411_, lean_object* v_a_412_, lean_object* v_b_413_, lean_object* v_c_414_){
_start:
{
uint8_t v_b_boxed_415_; uint8_t v_res_416_; lean_object* v_r_417_; 
v_b_boxed_415_ = lean_unbox(v_b_413_);
v_res_416_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2(v_upperBound_404_, v_found_405_, v_argTypes_406_, v___x_407_, v_next_408_, v_upperBound_409_, v_inst_410_, v_R_411_, v_a_412_, v_b_boxed_415_, v_c_414_);
lean_dec(v_upperBound_409_);
lean_dec(v_next_408_);
lean_dec_ref(v___x_407_);
lean_dec_ref(v_argTypes_406_);
lean_dec_ref(v_found_405_);
lean_dec(v_upperBound_404_);
v_r_417_ = lean_box(v_res_416_);
return v_r_417_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3(lean_object* v_upperBound_418_, lean_object* v_found_419_, lean_object* v_numArgs_420_, lean_object* v_auxVars_421_, lean_object* v_argTypes_422_, lean_object* v_inst_423_, lean_object* v_R_424_, lean_object* v_a_425_, lean_object* v_b_426_, lean_object* v_c_427_){
_start:
{
lean_object* v___x_428_; 
v___x_428_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(v_upperBound_418_, v_found_419_, v_numArgs_420_, v_auxVars_421_, v_argTypes_422_, v_a_425_, v_b_426_);
return v___x_428_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___boxed(lean_object* v_upperBound_429_, lean_object* v_found_430_, lean_object* v_numArgs_431_, lean_object* v_auxVars_432_, lean_object* v_argTypes_433_, lean_object* v_inst_434_, lean_object* v_R_435_, lean_object* v_a_436_, lean_object* v_b_437_, lean_object* v_c_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3(v_upperBound_429_, v_found_430_, v_numArgs_431_, v_auxVars_432_, v_argTypes_433_, v_inst_434_, v_R_435_, v_a_436_, v_b_437_, v_c_438_);
lean_dec_ref(v_argTypes_433_);
lean_dec_ref(v_auxVars_432_);
lean_dec(v_numArgs_431_);
lean_dec_ref(v_found_430_);
lean_dec(v_upperBound_429_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromDecl(lean_object* v_declName_440_, lean_object* v_num_x3f_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
lean_object* v___x_447_; 
lean_inc(v_declName_440_);
v___x_447_ = l_Lean_Meta_Sym_mkPatternFromDecl(v_declName_440_, v_num_x3f_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_);
if (lean_obj_tag(v___x_447_) == 0)
{
lean_object* v_a_448_; lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_459_; 
v_a_448_ = lean_ctor_get(v___x_447_, 0);
v_isSharedCheck_459_ = !lean_is_exclusive(v___x_447_);
if (v_isSharedCheck_459_ == 0)
{
v___x_450_ = v___x_447_;
v_isShared_451_ = v_isSharedCheck_459_;
goto v_resetjp_449_;
}
else
{
lean_inc(v_a_448_);
lean_dec(v___x_447_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_459_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_457_; 
lean_inc(v_a_448_);
v___x_452_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(v_a_448_);
v___x_453_ = lean_box(0);
v___x_454_ = l_Lean_mkConst(v_declName_440_, v___x_453_);
v___x_455_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_455_, 0, v___x_454_);
lean_ctor_set(v___x_455_, 1, v_a_448_);
lean_ctor_set(v___x_455_, 2, v___x_452_);
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 0, v___x_455_);
v___x_457_ = v___x_450_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v___x_455_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
}
else
{
lean_object* v_a_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_467_; 
lean_dec(v_declName_440_);
v_a_460_ = lean_ctor_get(v___x_447_, 0);
v_isSharedCheck_467_ = !lean_is_exclusive(v___x_447_);
if (v_isSharedCheck_467_ == 0)
{
v___x_462_ = v___x_447_;
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_a_460_);
lean_dec(v___x_447_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_465_; 
if (v_isShared_463_ == 0)
{
v___x_465_ = v___x_462_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_a_460_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromDecl___boxed(lean_object* v_declName_468_, lean_object* v_num_x3f_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_){
_start:
{
lean_object* v_res_475_; 
v_res_475_ = l_Lean_Meta_Sym_mkBackwardRuleFromDecl(v_declName_468_, v_num_x3f_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_);
lean_dec(v_a_473_);
lean_dec_ref(v_a_472_);
lean_dec(v_a_471_);
lean_dec_ref(v_a_470_);
return v_res_475_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_mkBackwardRuleFromExpr_spec__0(lean_object* v_a_476_, lean_object* v_a_477_){
_start:
{
if (lean_obj_tag(v_a_476_) == 0)
{
lean_object* v___x_478_; 
v___x_478_ = l_List_reverse___redArg(v_a_477_);
return v___x_478_;
}
else
{
lean_object* v_head_479_; lean_object* v_tail_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_489_; 
v_head_479_ = lean_ctor_get(v_a_476_, 0);
v_tail_480_ = lean_ctor_get(v_a_476_, 1);
v_isSharedCheck_489_ = !lean_is_exclusive(v_a_476_);
if (v_isSharedCheck_489_ == 0)
{
v___x_482_ = v_a_476_;
v_isShared_483_ = v_isSharedCheck_489_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_tail_480_);
lean_inc(v_head_479_);
lean_dec(v_a_476_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_489_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; lean_object* v___x_486_; 
v___x_484_ = l_Lean_mkLevelParam(v_head_479_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 1, v_a_477_);
lean_ctor_set(v___x_482_, 0, v___x_484_);
v___x_486_ = v___x_482_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v___x_484_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v_a_477_);
v___x_486_ = v_reuseFailAlloc_488_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
v_a_476_ = v_tail_480_;
v_a_477_ = v___x_486_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromExpr(lean_object* v_e_490_, lean_object* v_levelParams_491_, lean_object* v_num_x3f_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
lean_object* v___x_498_; 
lean_inc_ref(v_e_490_);
v___x_498_ = l_Lean_Meta_Sym_mkPatternFromExpr(v_e_490_, v_levelParams_491_, v_num_x3f_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
if (lean_obj_tag(v___x_498_) == 0)
{
lean_object* v_a_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_512_; 
v_a_499_ = lean_ctor_get(v___x_498_, 0);
v_isSharedCheck_512_ = !lean_is_exclusive(v___x_498_);
if (v_isSharedCheck_512_ == 0)
{
v___x_501_ = v___x_498_;
v_isShared_502_ = v_isSharedCheck_512_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_a_499_);
lean_dec(v___x_498_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_512_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v_levelParams_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_510_; 
v_levelParams_503_ = lean_ctor_get(v_a_499_, 0);
lean_inc(v_a_499_);
v___x_504_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(v_a_499_);
v___x_505_ = lean_box(0);
lean_inc(v_levelParams_503_);
v___x_506_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_mkBackwardRuleFromExpr_spec__0(v_levelParams_503_, v___x_505_);
v___x_507_ = l_Lean_Expr_instantiateLevelParams(v_e_490_, v_levelParams_491_, v___x_506_);
lean_dec(v___x_506_);
lean_dec_ref(v_e_490_);
v___x_508_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_508_, 0, v___x_507_);
lean_ctor_set(v___x_508_, 1, v_a_499_);
lean_ctor_set(v___x_508_, 2, v___x_504_);
if (v_isShared_502_ == 0)
{
lean_ctor_set(v___x_501_, 0, v___x_508_);
v___x_510_ = v___x_501_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v___x_508_);
v___x_510_ = v_reuseFailAlloc_511_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
return v___x_510_;
}
}
}
else
{
lean_object* v_a_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_520_; 
lean_dec_ref(v_e_490_);
v_a_513_ = lean_ctor_get(v___x_498_, 0);
v_isSharedCheck_520_ = !lean_is_exclusive(v___x_498_);
if (v_isSharedCheck_520_ == 0)
{
v___x_515_ = v___x_498_;
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_a_513_);
lean_dec(v___x_498_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_518_; 
if (v_isShared_516_ == 0)
{
v___x_518_ = v___x_515_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_a_513_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromExpr___boxed(lean_object* v_e_521_, lean_object* v_levelParams_522_, lean_object* v_num_x3f_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_){
_start:
{
lean_object* v_res_529_; 
v_res_529_ = l_Lean_Meta_Sym_mkBackwardRuleFromExpr(v_e_521_, v_levelParams_522_, v_num_x3f_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_);
lean_dec(v_a_527_);
lean_dec_ref(v_a_526_);
lean_dec(v_a_525_);
lean_dec_ref(v_a_524_);
lean_dec(v_levelParams_522_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(lean_object* v_expr_530_, lean_object* v_pattern_531_, lean_object* v_result_532_){
_start:
{
if (lean_obj_tag(v_expr_530_) == 4)
{
lean_object* v_us_539_; 
v_us_539_ = lean_ctor_get(v_expr_530_, 1);
if (lean_obj_tag(v_us_539_) == 0)
{
lean_object* v_declName_540_; lean_object* v_us_541_; lean_object* v_args_542_; lean_object* v___x_543_; lean_object* v___x_544_; 
v_declName_540_ = lean_ctor_get(v_expr_530_, 0);
lean_inc(v_declName_540_);
lean_dec_ref_known(v_expr_530_, 2);
v_us_541_ = lean_ctor_get(v_result_532_, 0);
lean_inc(v_us_541_);
v_args_542_ = lean_ctor_get(v_result_532_, 1);
lean_inc_ref(v_args_542_);
lean_dec_ref(v_result_532_);
v___x_543_ = l_Lean_mkConst(v_declName_540_, v_us_541_);
v___x_544_ = l_Lean_mkAppN(v___x_543_, v_args_542_);
lean_dec_ref(v_args_542_);
return v___x_544_;
}
else
{
goto v___jp_533_;
}
}
else
{
goto v___jp_533_;
}
v___jp_533_:
{
lean_object* v_levelParams_534_; lean_object* v_us_535_; lean_object* v_args_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
v_levelParams_534_ = lean_ctor_get(v_pattern_531_, 0);
v_us_535_ = lean_ctor_get(v_result_532_, 0);
lean_inc(v_us_535_);
v_args_536_ = lean_ctor_get(v_result_532_, 1);
lean_inc_ref(v_args_536_);
lean_dec_ref(v_result_532_);
v___x_537_ = l_Lean_Expr_instantiateLevelParams(v_expr_530_, v_levelParams_534_, v_us_535_);
lean_dec(v_us_535_);
lean_dec_ref(v_expr_530_);
v___x_538_ = l_Lean_mkAppN(v___x_537_, v_args_536_);
lean_dec_ref(v_args_536_);
return v___x_538_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue___boxed(lean_object* v_expr_545_, lean_object* v_pattern_546_, lean_object* v_result_547_){
_start:
{
lean_object* v_res_548_; 
v_res_548_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(v_expr_545_, v_pattern_546_, v_result_547_);
lean_dec_ref(v_pattern_546_);
return v_res_548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl(lean_object* v_x_549_){
_start:
{
lean_object* v___x_550_; 
v___x_550_ = lean_obj_tag_nat(v_x_549_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl___boxed(lean_object* v_x_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl(v_x_551_);
lean_dec(v_x_551_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(lean_object* v_t_553_, lean_object* v_k_554_){
_start:
{
if (lean_obj_tag(v_t_553_) == 0)
{
return v_k_554_;
}
else
{
lean_object* v_mvarIds_555_; lean_object* v___x_556_; 
v_mvarIds_555_ = lean_ctor_get(v_t_553_, 0);
lean_inc(v_mvarIds_555_);
lean_dec_ref_known(v_t_553_, 1);
v___x_556_ = lean_apply_1(v_k_554_, v_mvarIds_555_);
return v___x_556_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim(lean_object* v_motive_557_, lean_object* v_ctorIdx_558_, lean_object* v_t_559_, lean_object* v_h_560_, lean_object* v_k_561_){
_start:
{
lean_object* v___x_562_; 
v___x_562_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_559_, v_k_561_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim___boxed(lean_object* v_motive_563_, lean_object* v_ctorIdx_564_, lean_object* v_t_565_, lean_object* v_h_566_, lean_object* v_k_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l_Lean_Meta_Sym_ApplyResult_ctorElim(v_motive_563_, v_ctorIdx_564_, v_t_565_, v_h_566_, v_k_567_);
lean_dec(v_ctorIdx_564_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_failed_elim___redArg(lean_object* v_t_569_, lean_object* v_failed_570_){
_start:
{
lean_object* v___x_571_; 
v___x_571_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_569_, v_failed_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_failed_elim(lean_object* v_motive_572_, lean_object* v_t_573_, lean_object* v_h_574_, lean_object* v_failed_575_){
_start:
{
lean_object* v___x_576_; 
v___x_576_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_573_, v_failed_575_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_goals_elim___redArg(lean_object* v_t_577_, lean_object* v_goals_578_){
_start:
{
lean_object* v___x_579_; 
v___x_579_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_577_, v_goals_578_);
return v___x_579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_goals_elim(lean_object* v_motive_580_, lean_object* v_t_581_, lean_object* v_h_582_, lean_object* v_goals_583_){
_start:
{
lean_object* v___x_584_; 
v___x_584_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_581_, v_goals_583_);
return v___x_584_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_keys_585_, lean_object* v_i_586_, lean_object* v_k_587_){
_start:
{
lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_588_ = lean_array_get_size(v_keys_585_);
v___x_589_ = lean_nat_dec_lt(v_i_586_, v___x_588_);
if (v___x_589_ == 0)
{
lean_dec(v_i_586_);
return v___x_589_;
}
else
{
lean_object* v_k_x27_590_; uint8_t v___x_591_; 
v_k_x27_590_ = lean_array_fget_borrowed(v_keys_585_, v_i_586_);
v___x_591_ = l_Lean_instBEqMVarId_beq(v_k_587_, v_k_x27_590_);
if (v___x_591_ == 0)
{
lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_592_ = lean_unsigned_to_nat(1u);
v___x_593_ = lean_nat_add(v_i_586_, v___x_592_);
lean_dec(v_i_586_);
v_i_586_ = v___x_593_;
goto _start;
}
else
{
lean_dec(v_i_586_);
return v___x_589_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_keys_595_, lean_object* v_i_596_, lean_object* v_k_597_){
_start:
{
uint8_t v_res_598_; lean_object* v_r_599_; 
v_res_598_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_595_, v_i_596_, v_k_597_);
lean_dec(v_k_597_);
lean_dec_ref(v_keys_595_);
v_r_599_ = lean_box(v_res_598_);
return v_r_599_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_x_600_, size_t v_x_601_, lean_object* v_x_602_){
_start:
{
if (lean_obj_tag(v_x_600_) == 0)
{
lean_object* v_es_603_; lean_object* v___x_604_; size_t v___x_605_; size_t v___x_606_; lean_object* v_j_607_; lean_object* v___x_608_; 
v_es_603_ = lean_ctor_get(v_x_600_, 0);
v___x_604_ = lean_box(2);
v___x_605_ = ((size_t)31ULL);
v___x_606_ = lean_usize_land(v_x_601_, v___x_605_);
v_j_607_ = lean_usize_to_nat(v___x_606_);
v___x_608_ = lean_array_get_borrowed(v___x_604_, v_es_603_, v_j_607_);
lean_dec(v_j_607_);
switch(lean_obj_tag(v___x_608_))
{
case 0:
{
lean_object* v_key_609_; uint8_t v___x_610_; 
v_key_609_ = lean_ctor_get(v___x_608_, 0);
v___x_610_ = l_Lean_instBEqMVarId_beq(v_x_602_, v_key_609_);
return v___x_610_;
}
case 1:
{
lean_object* v_node_611_; size_t v___x_612_; size_t v___x_613_; 
v_node_611_ = lean_ctor_get(v___x_608_, 0);
v___x_612_ = ((size_t)5ULL);
v___x_613_ = lean_usize_shift_right(v_x_601_, v___x_612_);
v_x_600_ = v_node_611_;
v_x_601_ = v___x_613_;
goto _start;
}
default: 
{
uint8_t v___x_615_; 
v___x_615_ = 0;
return v___x_615_;
}
}
}
else
{
lean_object* v_ks_616_; lean_object* v___x_617_; uint8_t v___x_618_; 
v_ks_616_ = lean_ctor_get(v_x_600_, 0);
v___x_617_ = lean_unsigned_to_nat(0u);
v___x_618_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_ks_616_, v___x_617_, v_x_602_);
return v___x_618_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_619_, lean_object* v_x_620_, lean_object* v_x_621_){
_start:
{
size_t v_x_932__boxed_622_; uint8_t v_res_623_; lean_object* v_r_624_; 
v_x_932__boxed_622_ = lean_unbox_usize(v_x_620_);
lean_dec(v_x_620_);
v_res_623_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_619_, v_x_932__boxed_622_, v_x_621_);
lean_dec(v_x_621_);
lean_dec_ref(v_x_619_);
v_r_624_ = lean_box(v_res_623_);
return v_r_624_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(lean_object* v_x_625_, lean_object* v_x_626_){
_start:
{
uint64_t v___x_627_; size_t v___x_628_; uint8_t v___x_629_; 
v___x_627_ = l_Lean_instHashableMVarId_hash(v_x_626_);
v___x_628_ = lean_uint64_to_usize(v___x_627_);
v___x_629_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_625_, v___x_628_, v_x_626_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_630_, lean_object* v_x_631_){
_start:
{
uint8_t v_res_632_; lean_object* v_r_633_; 
v_res_632_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_x_630_, v_x_631_);
lean_dec(v_x_631_);
lean_dec_ref(v_x_630_);
v_r_633_ = lean_box(v_res_632_);
return v_r_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(lean_object* v_mvarId_634_, lean_object* v___y_635_){
_start:
{
lean_object* v___x_637_; lean_object* v_mctx_638_; lean_object* v_eAssignment_639_; uint8_t v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_637_ = lean_st_ref_get(v___y_635_);
v_mctx_638_ = lean_ctor_get(v___x_637_, 0);
lean_inc_ref(v_mctx_638_);
lean_dec(v___x_637_);
v_eAssignment_639_ = lean_ctor_get(v_mctx_638_, 8);
lean_inc_ref(v_eAssignment_639_);
lean_dec_ref(v_mctx_638_);
v___x_640_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_eAssignment_639_, v_mvarId_634_);
lean_dec_ref(v_eAssignment_639_);
v___x_641_ = lean_box(v___x_640_);
v___x_642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_642_, 0, v___x_641_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg___boxed(lean_object* v_mvarId_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_643_, v___y_644_);
lean_dec(v___y_644_);
lean_dec(v_mvarId_643_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(lean_object* v_arg_647_, lean_object* v_mvarCounter_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_){
_start:
{
if (lean_obj_tag(v_arg_647_) == 2)
{
lean_object* v_mvarId_654_; lean_object* v___x_655_; lean_object* v_a_656_; lean_object* v___x_658_; uint8_t v_isShared_659_; uint8_t v_isSharedCheck_686_; 
v_mvarId_654_ = lean_ctor_get(v_arg_647_, 0);
lean_inc(v_mvarId_654_);
lean_dec_ref_known(v_arg_647_, 1);
v___x_655_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_654_, v_a_650_);
v_a_656_ = lean_ctor_get(v___x_655_, 0);
v_isSharedCheck_686_ = !lean_is_exclusive(v___x_655_);
if (v_isSharedCheck_686_ == 0)
{
v___x_658_ = v___x_655_;
v_isShared_659_ = v_isSharedCheck_686_;
goto v_resetjp_657_;
}
else
{
lean_inc(v_a_656_);
lean_dec(v___x_655_);
v___x_658_ = lean_box(0);
v_isShared_659_ = v_isSharedCheck_686_;
goto v_resetjp_657_;
}
v_resetjp_657_:
{
lean_object* v___x_660_; 
lean_inc(v_mvarId_654_);
v___x_660_ = l_Lean_MVarId_getDecl(v_mvarId_654_, v_a_649_, v_a_650_, v_a_651_, v_a_652_);
if (lean_obj_tag(v___x_660_) == 0)
{
lean_object* v_a_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_677_; 
v_a_661_ = lean_ctor_get(v___x_660_, 0);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_660_);
if (v_isSharedCheck_677_ == 0)
{
v___x_663_ = v___x_660_;
v_isShared_664_ = v_isSharedCheck_677_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_a_661_);
lean_dec(v___x_660_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_677_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
uint8_t v___x_670_; 
v___x_670_ = lean_unbox(v_a_656_);
lean_dec(v_a_656_);
if (v___x_670_ == 0)
{
lean_object* v_index_671_; uint8_t v___x_672_; 
v_index_671_ = lean_ctor_get(v_a_661_, 6);
lean_inc(v_index_671_);
lean_dec(v_a_661_);
v___x_672_ = lean_nat_dec_lt(v_index_671_, v_mvarCounter_648_);
lean_dec(v_index_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; lean_object* v___x_675_; 
lean_del_object(v___x_663_);
v___x_673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_673_, 0, v_mvarId_654_);
if (v_isShared_659_ == 0)
{
lean_ctor_set(v___x_658_, 0, v___x_673_);
v___x_675_ = v___x_658_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v___x_673_);
v___x_675_ = v_reuseFailAlloc_676_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
return v___x_675_;
}
}
else
{
lean_del_object(v___x_658_);
lean_dec(v_mvarId_654_);
goto v___jp_665_;
}
}
else
{
lean_dec(v_a_661_);
lean_del_object(v___x_658_);
lean_dec(v_mvarId_654_);
goto v___jp_665_;
}
v___jp_665_:
{
lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_666_ = lean_box(0);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 0, v___x_666_);
v___x_668_ = v___x_663_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 1, 0);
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
}
else
{
lean_object* v_a_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_685_; 
lean_del_object(v___x_658_);
lean_dec(v_a_656_);
lean_dec(v_mvarId_654_);
v_a_678_ = lean_ctor_get(v___x_660_, 0);
v_isSharedCheck_685_ = !lean_is_exclusive(v___x_660_);
if (v_isSharedCheck_685_ == 0)
{
v___x_680_ = v___x_660_;
v_isShared_681_ = v_isSharedCheck_685_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_a_678_);
lean_dec(v___x_660_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_685_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_683_; 
if (v_isShared_681_ == 0)
{
v___x_683_ = v___x_680_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_a_678_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
}
}
}
else
{
lean_object* v___x_687_; lean_object* v___x_688_; 
lean_dec_ref(v_arg_647_);
v___x_687_ = lean_box(0);
v___x_688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_688_, 0, v___x_687_);
return v___x_688_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f___boxed(lean_object* v_arg_689_, lean_object* v_mvarCounter_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(v_arg_689_, v_mvarCounter_690_, v_a_691_, v_a_692_, v_a_693_, v_a_694_);
lean_dec(v_a_694_);
lean_dec_ref(v_a_693_);
lean_dec(v_a_692_);
lean_dec_ref(v_a_691_);
lean_dec(v_mvarCounter_690_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0(lean_object* v_mvarId_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_){
_start:
{
lean_object* v___x_703_; 
v___x_703_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_697_, v___y_699_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___boxed(lean_object* v_mvarId_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0(v_mvarId_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_);
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
lean_dec(v___y_706_);
lean_dec_ref(v___y_705_);
lean_dec(v_mvarId_704_);
return v_res_710_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0(lean_object* v_00_u03b2_711_, lean_object* v_x_712_, lean_object* v_x_713_){
_start:
{
uint8_t v___x_714_; 
v___x_714_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_x_712_, v_x_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_715_, lean_object* v_x_716_, lean_object* v_x_717_){
_start:
{
uint8_t v_res_718_; lean_object* v_r_719_; 
v_res_718_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0(v_00_u03b2_715_, v_x_716_, v_x_717_);
lean_dec(v_x_717_);
lean_dec_ref(v_x_716_);
v_r_719_ = lean_box(v_res_718_);
return v_r_719_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_720_, lean_object* v_x_721_, size_t v_x_722_, lean_object* v_x_723_){
_start:
{
uint8_t v___x_724_; 
v___x_724_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_721_, v_x_722_, v_x_723_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_725_, lean_object* v_x_726_, lean_object* v_x_727_, lean_object* v_x_728_){
_start:
{
size_t v_x_1096__boxed_729_; uint8_t v_res_730_; lean_object* v_r_731_; 
v_x_1096__boxed_729_ = lean_unbox_usize(v_x_727_);
lean_dec(v_x_727_);
v_res_730_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1(v_00_u03b2_725_, v_x_726_, v_x_1096__boxed_729_, v_x_728_);
lean_dec(v_x_728_);
lean_dec_ref(v_x_726_);
v_r_731_ = lean_box(v_res_730_);
return v_r_731_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_732_, lean_object* v_keys_733_, lean_object* v_vals_734_, lean_object* v_heq_735_, lean_object* v_i_736_, lean_object* v_k_737_){
_start:
{
uint8_t v___x_738_; 
v___x_738_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_733_, v_i_736_, v_k_737_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_739_, lean_object* v_keys_740_, lean_object* v_vals_741_, lean_object* v_heq_742_, lean_object* v_i_743_, lean_object* v_k_744_){
_start:
{
uint8_t v_res_745_; lean_object* v_r_746_; 
v_res_745_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_739_, v_keys_740_, v_vals_741_, v_heq_742_, v_i_743_, v_k_744_);
lean_dec(v_k_744_);
lean_dec_ref(v_vals_741_);
lean_dec_ref(v_keys_740_);
v_r_746_ = lean_box(v_res_745_);
return v_r_746_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(lean_object* v_mvarCounter_747_, lean_object* v_as_748_, size_t v_i_749_, size_t v_stop_750_, lean_object* v_b_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
lean_object* v_a_758_; uint8_t v___x_762_; 
v___x_762_ = lean_usize_dec_eq(v_i_749_, v_stop_750_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_763_ = lean_array_uget_borrowed(v_as_748_, v_i_749_);
lean_inc(v___x_763_);
v___x_764_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(v___x_763_, v_mvarCounter_747_, v___y_752_, v___y_753_, v___y_754_, v___y_755_);
if (lean_obj_tag(v___x_764_) == 0)
{
lean_object* v_a_765_; 
v_a_765_ = lean_ctor_get(v___x_764_, 0);
lean_inc(v_a_765_);
lean_dec_ref_known(v___x_764_, 1);
if (lean_obj_tag(v_a_765_) == 0)
{
v_a_758_ = v_b_751_;
goto v___jp_757_;
}
else
{
lean_object* v_val_766_; lean_object* v___x_767_; 
v_val_766_ = lean_ctor_get(v_a_765_, 0);
lean_inc(v_val_766_);
lean_dec_ref_known(v_a_765_, 1);
v___x_767_ = lean_array_push(v_b_751_, v_val_766_);
v_a_758_ = v___x_767_;
goto v___jp_757_;
}
}
else
{
lean_object* v_a_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_775_; 
lean_dec_ref(v_b_751_);
v_a_768_ = lean_ctor_get(v___x_764_, 0);
v_isSharedCheck_775_ = !lean_is_exclusive(v___x_764_);
if (v_isSharedCheck_775_ == 0)
{
v___x_770_ = v___x_764_;
v_isShared_771_ = v_isSharedCheck_775_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_a_768_);
lean_dec(v___x_764_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_775_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v___x_773_; 
if (v_isShared_771_ == 0)
{
v___x_773_ = v___x_770_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v_a_768_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
return v___x_773_;
}
}
}
}
else
{
lean_object* v___x_776_; 
v___x_776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_776_, 0, v_b_751_);
return v___x_776_;
}
v___jp_757_:
{
size_t v___x_759_; size_t v___x_760_; 
v___x_759_ = ((size_t)1ULL);
v___x_760_ = lean_usize_add(v_i_749_, v___x_759_);
v_i_749_ = v___x_760_;
v_b_751_ = v_a_758_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg___boxed(lean_object* v_mvarCounter_777_, lean_object* v_as_778_, lean_object* v_i_779_, lean_object* v_stop_780_, lean_object* v_b_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
size_t v_i_boxed_787_; size_t v_stop_boxed_788_; lean_object* v_res_789_; 
v_i_boxed_787_ = lean_unbox_usize(v_i_779_);
lean_dec(v_i_779_);
v_stop_boxed_788_ = lean_unbox_usize(v_stop_780_);
lean_dec(v_stop_780_);
v_res_789_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_777_, v_as_778_, v_i_boxed_787_, v_stop_boxed_788_, v_b_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_);
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
lean_dec_ref(v_as_778_);
lean_dec(v_mvarCounter_777_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(lean_object* v_mvarCounter_792_, lean_object* v_as_793_, lean_object* v_start_794_, lean_object* v_stop_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_){
_start:
{
lean_object* v___x_803_; uint8_t v___x_804_; 
v___x_803_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0));
v___x_804_ = lean_nat_dec_lt(v_start_794_, v_stop_795_);
if (v___x_804_ == 0)
{
lean_object* v___x_805_; 
v___x_805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_805_, 0, v___x_803_);
return v___x_805_;
}
else
{
lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_806_ = lean_array_get_size(v_as_793_);
v___x_807_ = lean_nat_dec_le(v_stop_795_, v___x_806_);
if (v___x_807_ == 0)
{
uint8_t v___x_808_; 
v___x_808_ = lean_nat_dec_lt(v_start_794_, v___x_806_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; 
v___x_809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_809_, 0, v___x_803_);
return v___x_809_;
}
else
{
size_t v___x_810_; size_t v___x_811_; lean_object* v___x_812_; 
v___x_810_ = lean_usize_of_nat(v_start_794_);
v___x_811_ = lean_usize_of_nat(v___x_806_);
v___x_812_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_792_, v_as_793_, v___x_810_, v___x_811_, v___x_803_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
return v___x_812_;
}
}
else
{
size_t v___x_813_; size_t v___x_814_; lean_object* v___x_815_; 
v___x_813_ = lean_usize_of_nat(v_start_794_);
v___x_814_ = lean_usize_of_nat(v_stop_795_);
v___x_815_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_792_, v_as_793_, v___x_813_, v___x_814_, v___x_803_, v___y_798_, v___y_799_, v___y_800_, v___y_801_);
return v___x_815_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___boxed(lean_object* v_mvarCounter_816_, lean_object* v_as_817_, lean_object* v_start_818_, lean_object* v_stop_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
lean_object* v_res_827_; 
v_res_827_ = l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(v_mvarCounter_816_, v_as_817_, v_start_818_, v_stop_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec(v_stop_819_);
lean_dec(v_start_818_);
lean_dec_ref(v_as_817_);
lean_dec(v_mvarCounter_816_);
return v_res_827_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(size_t v_sz_828_, size_t v_i_829_, lean_object* v_bs_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_){
_start:
{
uint8_t v___x_836_; 
v___x_836_ = lean_usize_dec_lt(v_i_829_, v_sz_828_);
if (v___x_836_ == 0)
{
lean_object* v___x_837_; 
v___x_837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_837_, 0, v_bs_830_);
return v___x_837_;
}
else
{
lean_object* v_v_838_; lean_object* v___x_839_; lean_object* v_bs_x27_840_; lean_object* v___x_841_; 
v_v_838_ = lean_array_uget(v_bs_830_, v_i_829_);
v___x_839_ = lean_unsigned_to_nat(0u);
v_bs_x27_840_ = lean_array_uset(v_bs_830_, v_i_829_, v___x_839_);
v___x_841_ = l_Lean_MVarId_getDecl(v_v_838_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
if (lean_obj_tag(v___x_841_) == 0)
{
lean_object* v_a_842_; lean_object* v_type_843_; size_t v___x_844_; size_t v___x_845_; lean_object* v___x_846_; 
v_a_842_ = lean_ctor_get(v___x_841_, 0);
lean_inc(v_a_842_);
lean_dec_ref_known(v___x_841_, 1);
v_type_843_ = lean_ctor_get(v_a_842_, 2);
lean_inc_ref(v_type_843_);
lean_dec(v_a_842_);
v___x_844_ = ((size_t)1ULL);
v___x_845_ = lean_usize_add(v_i_829_, v___x_844_);
v___x_846_ = lean_array_uset(v_bs_x27_840_, v_i_829_, v_type_843_);
v_i_829_ = v___x_845_;
v_bs_830_ = v___x_846_;
goto _start;
}
else
{
lean_object* v_a_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_855_; 
lean_dec_ref(v_bs_x27_840_);
v_a_848_ = lean_ctor_get(v___x_841_, 0);
v_isSharedCheck_855_ = !lean_is_exclusive(v___x_841_);
if (v_isSharedCheck_855_ == 0)
{
v___x_850_ = v___x_841_;
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_a_848_);
lean_dec(v___x_841_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_853_; 
if (v_isShared_851_ == 0)
{
v___x_853_ = v___x_850_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_a_848_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg___boxed(lean_object* v_sz_856_, lean_object* v_i_857_, lean_object* v_bs_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_){
_start:
{
size_t v_sz_boxed_864_; size_t v_i_boxed_865_; lean_object* v_res_866_; 
v_sz_boxed_864_ = lean_unbox_usize(v_sz_856_);
lean_dec(v_sz_856_);
v_i_boxed_865_ = lean_unbox_usize(v_i_857_);
lean_dec(v_i_857_);
v_res_866_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_boxed_864_, v_i_boxed_865_, v_bs_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_);
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
return v_res_866_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0(lean_object* v_a_867_, lean_object* v_x_868_){
_start:
{
uint8_t v___x_869_; 
v___x_869_ = l_Lean_instBEqMVarId_beq(v_x_868_, v_a_867_);
return v___x_869_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0___boxed(lean_object* v_a_870_, lean_object* v_x_871_){
_start:
{
uint8_t v_res_872_; lean_object* v_r_873_; 
v_res_872_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0(v_a_870_, v_x_871_);
lean_dec(v_x_871_);
lean_dec(v_a_870_);
v_r_873_ = lean_box(v_res_872_);
return v_r_873_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(lean_object* v_a_874_, lean_object* v_as_875_, size_t v_i_876_, size_t v_stop_877_){
_start:
{
uint8_t v___x_878_; 
v___x_878_ = lean_usize_dec_eq(v_i_876_, v_stop_877_);
if (v___x_878_ == 0)
{
lean_object* v___f_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
lean_inc(v_a_874_);
v___f_879_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_879_, 0, v_a_874_);
v___x_880_ = lean_array_uget_borrowed(v_as_875_, v_i_876_);
v___x_881_ = lean_box(0);
lean_inc(v___x_880_);
v___x_882_ = l_Lean_FindMVar_main(v___f_879_, v___x_880_, v___x_881_);
if (lean_obj_tag(v___x_882_) == 0)
{
size_t v___x_883_; size_t v___x_884_; 
v___x_883_ = ((size_t)1ULL);
v___x_884_ = lean_usize_add(v_i_876_, v___x_883_);
v_i_876_ = v___x_884_;
goto _start;
}
else
{
uint8_t v___x_886_; 
lean_dec_ref_known(v___x_882_, 1);
lean_dec(v_a_874_);
v___x_886_ = 1;
return v___x_886_;
}
}
else
{
uint8_t v___x_887_; 
lean_dec(v_a_874_);
v___x_887_ = 0;
return v___x_887_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___boxed(lean_object* v_a_888_, lean_object* v_as_889_, lean_object* v_i_890_, lean_object* v_stop_891_){
_start:
{
size_t v_i_boxed_892_; size_t v_stop_boxed_893_; uint8_t v_res_894_; lean_object* v_r_895_; 
v_i_boxed_892_ = lean_unbox_usize(v_i_890_);
lean_dec(v_i_890_);
v_stop_boxed_893_ = lean_unbox_usize(v_stop_891_);
lean_dec(v_stop_891_);
v_res_894_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(v_a_888_, v_as_889_, v_i_boxed_892_, v_stop_boxed_893_);
lean_dec_ref(v_as_889_);
v_r_895_ = lean_box(v_res_894_);
return v_r_895_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(lean_object* v_a_896_, lean_object* v_as_897_, size_t v_sz_898_, size_t v_i_899_, lean_object* v_b_900_){
_start:
{
lean_object* v_a_903_; uint8_t v___x_907_; 
v___x_907_ = lean_usize_dec_lt(v_i_899_, v_sz_898_);
if (v___x_907_ == 0)
{
lean_object* v___x_908_; 
v___x_908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_908_, 0, v_b_900_);
return v___x_908_;
}
else
{
lean_object* v_fst_909_; lean_object* v_snd_910_; lean_object* v___x_912_; uint8_t v_isShared_913_; uint8_t v_isSharedCheck_928_; 
v_fst_909_ = lean_ctor_get(v_b_900_, 0);
v_snd_910_ = lean_ctor_get(v_b_900_, 1);
v_isSharedCheck_928_ = !lean_is_exclusive(v_b_900_);
if (v_isSharedCheck_928_ == 0)
{
v___x_912_ = v_b_900_;
v_isShared_913_ = v_isSharedCheck_928_;
goto v_resetjp_911_;
}
else
{
lean_inc(v_snd_910_);
lean_inc(v_fst_909_);
lean_dec(v_b_900_);
v___x_912_ = lean_box(0);
v_isShared_913_ = v_isSharedCheck_928_;
goto v_resetjp_911_;
}
v_resetjp_911_:
{
lean_object* v___x_914_; lean_object* v_a_915_; lean_object* v___x_921_; uint8_t v___x_922_; 
v___x_914_ = lean_unsigned_to_nat(0u);
v_a_915_ = lean_array_uget_borrowed(v_as_897_, v_i_899_);
v___x_921_ = lean_array_get_size(v_a_896_);
v___x_922_ = lean_nat_dec_lt(v___x_914_, v___x_921_);
if (v___x_922_ == 0)
{
goto v___jp_916_;
}
else
{
if (v___x_922_ == 0)
{
goto v___jp_916_;
}
else
{
size_t v___x_923_; size_t v___x_924_; uint8_t v___x_925_; 
v___x_923_ = ((size_t)0ULL);
v___x_924_ = lean_usize_of_nat(v___x_921_);
lean_inc(v_a_915_);
v___x_925_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(v_a_915_, v_a_896_, v___x_923_, v___x_924_);
if (v___x_925_ == 0)
{
goto v___jp_916_;
}
else
{
lean_object* v___x_926_; lean_object* v___x_927_; 
lean_del_object(v___x_912_);
lean_inc(v_a_915_);
v___x_926_ = lean_array_push(v_snd_910_, v_a_915_);
v___x_927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_927_, 0, v_fst_909_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
v_a_903_ = v___x_927_;
goto v___jp_902_;
}
}
}
v___jp_916_:
{
lean_object* v___x_917_; lean_object* v___x_919_; 
lean_inc(v_a_915_);
v___x_917_ = lean_array_push(v_fst_909_, v_a_915_);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 0, v___x_917_);
v___x_919_ = v___x_912_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v___x_917_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v_snd_910_);
v___x_919_ = v_reuseFailAlloc_920_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
v_a_903_ = v___x_919_;
goto v___jp_902_;
}
}
}
}
v___jp_902_:
{
size_t v___x_904_; size_t v___x_905_; 
v___x_904_ = ((size_t)1ULL);
v___x_905_ = lean_usize_add(v_i_899_, v___x_904_);
v_i_899_ = v___x_905_;
v_b_900_ = v_a_903_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg___boxed(lean_object* v_a_929_, lean_object* v_as_930_, lean_object* v_sz_931_, lean_object* v_i_932_, lean_object* v_b_933_, lean_object* v___y_934_){
_start:
{
size_t v_sz_boxed_935_; size_t v_i_boxed_936_; lean_object* v_res_937_; 
v_sz_boxed_935_ = lean_unbox_usize(v_sz_931_);
lean_dec(v_sz_931_);
v_i_boxed_936_ = lean_unbox_usize(v_i_932_);
lean_dec(v_i_932_);
v_res_937_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_929_, v_as_930_, v_sz_boxed_935_, v_i_boxed_936_, v_b_933_);
lean_dec_ref(v_as_930_);
lean_dec_ref(v_a_929_);
return v_res_937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(lean_object* v_args_940_, lean_object* v_mvarCounter_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_){
_start:
{
lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_949_ = lean_unsigned_to_nat(0u);
v___x_950_ = lean_array_get_size(v_args_940_);
v___x_951_ = l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(v_mvarCounter_941_, v_args_940_, v___x_949_, v___x_950_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_, v_a_947_);
if (lean_obj_tag(v___x_951_) == 0)
{
lean_object* v_a_952_; size_t v_sz_953_; size_t v___x_954_; lean_object* v___x_955_; 
v_a_952_ = lean_ctor_get(v___x_951_, 0);
lean_inc_n(v_a_952_, 2);
lean_dec_ref_known(v___x_951_, 1);
v_sz_953_ = lean_array_size(v_a_952_);
v___x_954_ = ((size_t)0ULL);
v___x_955_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_953_, v___x_954_, v_a_952_, v_a_944_, v_a_945_, v_a_946_, v_a_947_);
if (lean_obj_tag(v___x_955_) == 0)
{
lean_object* v_a_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v_a_956_ = lean_ctor_get(v___x_955_, 0);
lean_inc(v_a_956_);
lean_dec_ref_known(v___x_955_, 1);
v___x_957_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___closed__0));
v___x_958_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_956_, v_a_952_, v_sz_953_, v___x_954_, v___x_957_);
lean_dec(v_a_952_);
lean_dec(v_a_956_);
if (lean_obj_tag(v___x_958_) == 0)
{
lean_object* v_a_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_970_; 
v_a_959_ = lean_ctor_get(v___x_958_, 0);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_958_);
if (v_isSharedCheck_970_ == 0)
{
v___x_961_ = v___x_958_;
v_isShared_962_ = v_isSharedCheck_970_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_a_959_);
lean_dec(v___x_958_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_970_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v_fst_963_; lean_object* v_snd_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_968_; 
v_fst_963_ = lean_ctor_get(v_a_959_, 0);
lean_inc(v_fst_963_);
v_snd_964_ = lean_ctor_get(v_a_959_, 1);
lean_inc(v_snd_964_);
lean_dec(v_a_959_);
v___x_965_ = l_Array_append___redArg(v_fst_963_, v_snd_964_);
lean_dec(v_snd_964_);
v___x_966_ = lean_array_to_list(v___x_965_);
if (v_isShared_962_ == 0)
{
lean_ctor_set(v___x_961_, 0, v___x_966_);
v___x_968_ = v___x_961_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_966_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
}
else
{
lean_object* v_a_971_; lean_object* v___x_973_; uint8_t v_isShared_974_; uint8_t v_isSharedCheck_978_; 
v_a_971_ = lean_ctor_get(v___x_958_, 0);
v_isSharedCheck_978_ = !lean_is_exclusive(v___x_958_);
if (v_isSharedCheck_978_ == 0)
{
v___x_973_ = v___x_958_;
v_isShared_974_ = v_isSharedCheck_978_;
goto v_resetjp_972_;
}
else
{
lean_inc(v_a_971_);
lean_dec(v___x_958_);
v___x_973_ = lean_box(0);
v_isShared_974_ = v_isSharedCheck_978_;
goto v_resetjp_972_;
}
v_resetjp_972_:
{
lean_object* v___x_976_; 
if (v_isShared_974_ == 0)
{
v___x_976_ = v___x_973_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_a_971_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
return v___x_976_;
}
}
}
}
else
{
lean_object* v_a_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_986_; 
lean_dec(v_a_952_);
v_a_979_ = lean_ctor_get(v___x_955_, 0);
v_isSharedCheck_986_ = !lean_is_exclusive(v___x_955_);
if (v_isSharedCheck_986_ == 0)
{
v___x_981_ = v___x_955_;
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_a_979_);
lean_dec(v___x_955_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_986_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_984_; 
if (v_isShared_982_ == 0)
{
v___x_984_ = v___x_981_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_a_979_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
}
else
{
lean_object* v_a_987_; lean_object* v___x_989_; uint8_t v_isShared_990_; uint8_t v_isSharedCheck_994_; 
v_a_987_ = lean_ctor_get(v___x_951_, 0);
v_isSharedCheck_994_ = !lean_is_exclusive(v___x_951_);
if (v_isSharedCheck_994_ == 0)
{
v___x_989_ = v___x_951_;
v_isShared_990_ = v_isSharedCheck_994_;
goto v_resetjp_988_;
}
else
{
lean_inc(v_a_987_);
lean_dec(v___x_951_);
v___x_989_ = lean_box(0);
v_isShared_990_ = v_isSharedCheck_994_;
goto v_resetjp_988_;
}
v_resetjp_988_:
{
lean_object* v___x_992_; 
if (v_isShared_990_ == 0)
{
v___x_992_ = v___x_989_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_993_; 
v_reuseFailAlloc_993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_993_, 0, v_a_987_);
v___x_992_ = v_reuseFailAlloc_993_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
return v___x_992_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___boxed(lean_object* v_args_995_, lean_object* v_mvarCounter_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_){
_start:
{
lean_object* v_res_1004_; 
v_res_1004_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(v_args_995_, v_mvarCounter_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_);
lean_dec(v_a_1002_);
lean_dec_ref(v_a_1001_);
lean_dec(v_a_1000_);
lean_dec_ref(v_a_999_);
lean_dec(v_a_998_);
lean_dec_ref(v_a_997_);
lean_dec(v_mvarCounter_996_);
lean_dec_ref(v_args_995_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1(size_t v_sz_1005_, size_t v_i_1006_, lean_object* v_bs_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_1005_, v_i_1006_, v_bs_1007_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___boxed(lean_object* v_sz_1016_, lean_object* v_i_1017_, lean_object* v_bs_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
size_t v_sz_boxed_1026_; size_t v_i_boxed_1027_; lean_object* v_res_1028_; 
v_sz_boxed_1026_ = lean_unbox_usize(v_sz_1016_);
lean_dec(v_sz_1016_);
v_i_boxed_1027_ = lean_unbox_usize(v_i_1017_);
lean_dec(v_i_1017_);
v_res_1028_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1(v_sz_boxed_1026_, v_i_boxed_1027_, v_bs_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
lean_dec(v___y_1024_);
lean_dec_ref(v___y_1023_);
lean_dec(v___y_1022_);
lean_dec_ref(v___y_1021_);
lean_dec(v___y_1020_);
lean_dec_ref(v___y_1019_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3(lean_object* v_a_1029_, lean_object* v_as_1030_, size_t v_sz_1031_, size_t v_i_1032_, lean_object* v_b_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v___x_1041_; 
v___x_1041_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_1029_, v_as_1030_, v_sz_1031_, v_i_1032_, v_b_1033_);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___boxed(lean_object* v_a_1042_, lean_object* v_as_1043_, lean_object* v_sz_1044_, lean_object* v_i_1045_, lean_object* v_b_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
size_t v_sz_boxed_1054_; size_t v_i_boxed_1055_; lean_object* v_res_1056_; 
v_sz_boxed_1054_ = lean_unbox_usize(v_sz_1044_);
lean_dec(v_sz_1044_);
v_i_boxed_1055_ = lean_unbox_usize(v_i_1045_);
lean_dec(v_i_1045_);
v_res_1056_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3(v_a_1042_, v_as_1043_, v_sz_boxed_1054_, v_i_boxed_1055_, v_b_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
lean_dec(v___y_1050_);
lean_dec_ref(v___y_1049_);
lean_dec(v___y_1048_);
lean_dec_ref(v___y_1047_);
lean_dec_ref(v_as_1043_);
lean_dec_ref(v_a_1042_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0(lean_object* v_mvarCounter_1057_, lean_object* v_as_1058_, size_t v_i_1059_, size_t v_stop_1060_, lean_object* v_b_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
lean_object* v___x_1069_; 
v___x_1069_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_1057_, v_as_1058_, v_i_1059_, v_stop_1060_, v_b_1061_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___boxed(lean_object* v_mvarCounter_1070_, lean_object* v_as_1071_, lean_object* v_i_1072_, lean_object* v_stop_1073_, lean_object* v_b_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
size_t v_i_boxed_1082_; size_t v_stop_boxed_1083_; lean_object* v_res_1084_; 
v_i_boxed_1082_ = lean_unbox_usize(v_i_1072_);
lean_dec(v_i_1072_);
v_stop_boxed_1083_ = lean_unbox_usize(v_stop_1073_);
lean_dec(v_stop_1073_);
v_res_1084_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0(v_mvarCounter_1070_, v_as_1071_, v_i_boxed_1082_, v_stop_boxed_1083_, v_b_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_);
lean_dec(v___y_1080_);
lean_dec_ref(v___y_1079_);
lean_dec(v___y_1078_);
lean_dec_ref(v___y_1077_);
lean_dec(v___y_1076_);
lean_dec_ref(v___y_1075_);
lean_dec_ref(v_as_1071_);
lean_dec(v_mvarCounter_1070_);
return v_res_1084_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0(lean_object* v_x_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_){
_start:
{
lean_object* v___x_1093_; 
lean_inc(v___y_1087_);
lean_inc_ref(v___y_1086_);
v___x_1093_ = lean_apply_7(v_x_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, lean_box(0));
return v___x_1093_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0___boxed(lean_object* v_x_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v_res_1102_; 
v_res_1102_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0(v_x_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_);
lean_dec(v___y_1096_);
lean_dec_ref(v___y_1095_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(lean_object* v_mvarId_1103_, lean_object* v_x_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
lean_object* v___f_1112_; lean_object* v___x_1113_; 
lean_inc(v___y_1106_);
lean_inc_ref(v___y_1105_);
v___f_1112_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1112_, 0, v_x_1104_);
lean_closure_set(v___f_1112_, 1, v___y_1105_);
lean_closure_set(v___f_1112_, 2, v___y_1106_);
v___x_1113_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1103_, v___f_1112_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_);
if (lean_obj_tag(v___x_1113_) == 0)
{
return v___x_1113_;
}
else
{
lean_object* v_a_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1121_; 
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1121_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1121_ == 0)
{
v___x_1116_ = v___x_1113_;
v_isShared_1117_ = v_isSharedCheck_1121_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_a_1114_);
lean_dec(v___x_1113_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1121_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v___x_1119_; 
if (v_isShared_1117_ == 0)
{
v___x_1119_ = v___x_1116_;
goto v_reusejp_1118_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v_a_1114_);
v___x_1119_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1118_;
}
v_reusejp_1118_:
{
return v___x_1119_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___boxed(lean_object* v_mvarId_1122_, lean_object* v_x_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_){
_start:
{
lean_object* v_res_1131_; 
v_res_1131_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1122_, v_x_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_);
lean_dec(v___y_1129_);
lean_dec_ref(v___y_1128_);
lean_dec(v___y_1127_);
lean_dec_ref(v___y_1126_);
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
return v_res_1131_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2(lean_object* v_00_u03b1_1132_, lean_object* v_mvarId_1133_, lean_object* v_x_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v___x_1142_; 
v___x_1142_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1133_, v_x_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___boxed(lean_object* v_00_u03b1_1143_, lean_object* v_mvarId_1144_, lean_object* v_x_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2(v_00_u03b1_1143_, v_mvarId_1144_, v_x_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(lean_object* v_val_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_){
_start:
{
if (lean_obj_tag(v_a_1155_) == 0)
{
lean_object* v___x_1157_; 
v___x_1157_ = l_List_reverse___redArg(v_a_1156_);
return v___x_1157_;
}
else
{
lean_object* v_head_1158_; lean_object* v_tail_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1171_; 
v_head_1158_ = lean_ctor_get(v_a_1155_, 0);
v_tail_1159_ = lean_ctor_get(v_a_1155_, 1);
v_isSharedCheck_1171_ = !lean_is_exclusive(v_a_1155_);
if (v_isSharedCheck_1171_ == 0)
{
v___x_1161_ = v_a_1155_;
v_isShared_1162_ = v_isSharedCheck_1171_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_tail_1159_);
lean_inc(v_head_1158_);
lean_dec(v_a_1155_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1171_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v_args_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1168_; 
v_args_1163_ = lean_ctor_get(v_val_1154_, 1);
v___x_1164_ = l_Lean_instInhabitedExpr;
v___x_1165_ = lean_array_get_borrowed(v___x_1164_, v_args_1163_, v_head_1158_);
lean_dec(v_head_1158_);
v___x_1166_ = l_Lean_Expr_mvarId_x21(v___x_1165_);
if (v_isShared_1162_ == 0)
{
lean_ctor_set(v___x_1161_, 1, v_a_1156_);
lean_ctor_set(v___x_1161_, 0, v___x_1166_);
v___x_1168_ = v___x_1161_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v___x_1166_);
lean_ctor_set(v_reuseFailAlloc_1170_, 1, v_a_1156_);
v___x_1168_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
v_a_1155_ = v_tail_1159_;
v_a_1156_ = v___x_1168_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1___boxed(lean_object* v_val_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_){
_start:
{
lean_object* v_res_1175_; 
v_res_1175_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(v_val_1172_, v_a_1173_, v_a_1174_);
lean_dec_ref(v_val_1172_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object* v_x_1176_, lean_object* v_x_1177_, lean_object* v_x_1178_, lean_object* v_x_1179_){
_start:
{
lean_object* v_ks_1180_; lean_object* v_vs_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1205_; 
v_ks_1180_ = lean_ctor_get(v_x_1176_, 0);
v_vs_1181_ = lean_ctor_get(v_x_1176_, 1);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_x_1176_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1183_ = v_x_1176_;
v_isShared_1184_ = v_isSharedCheck_1205_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_vs_1181_);
lean_inc(v_ks_1180_);
lean_dec(v_x_1176_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1205_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v___x_1185_; uint8_t v___x_1186_; 
v___x_1185_ = lean_array_get_size(v_ks_1180_);
v___x_1186_ = lean_nat_dec_lt(v_x_1177_, v___x_1185_);
if (v___x_1186_ == 0)
{
lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1190_; 
lean_dec(v_x_1177_);
v___x_1187_ = lean_array_push(v_ks_1180_, v_x_1178_);
v___x_1188_ = lean_array_push(v_vs_1181_, v_x_1179_);
if (v_isShared_1184_ == 0)
{
lean_ctor_set(v___x_1183_, 1, v___x_1188_);
lean_ctor_set(v___x_1183_, 0, v___x_1187_);
v___x_1190_ = v___x_1183_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v___x_1187_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v___x_1188_);
v___x_1190_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
return v___x_1190_;
}
}
else
{
lean_object* v_k_x27_1192_; uint8_t v___x_1193_; 
v_k_x27_1192_ = lean_array_fget_borrowed(v_ks_1180_, v_x_1177_);
v___x_1193_ = l_Lean_instBEqMVarId_beq(v_x_1178_, v_k_x27_1192_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1195_; 
if (v_isShared_1184_ == 0)
{
v___x_1195_ = v___x_1183_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_ks_1180_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_vs_1181_);
v___x_1195_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1196_ = lean_unsigned_to_nat(1u);
v___x_1197_ = lean_nat_add(v_x_1177_, v___x_1196_);
lean_dec(v_x_1177_);
v_x_1176_ = v___x_1195_;
v_x_1177_ = v___x_1197_;
goto _start;
}
}
else
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1203_; 
v___x_1200_ = lean_array_fset(v_ks_1180_, v_x_1177_, v_x_1178_);
v___x_1201_ = lean_array_fset(v_vs_1181_, v_x_1177_, v_x_1179_);
lean_dec(v_x_1177_);
if (v_isShared_1184_ == 0)
{
lean_ctor_set(v___x_1183_, 1, v___x_1201_);
lean_ctor_set(v___x_1183_, 0, v___x_1200_);
v___x_1203_ = v___x_1183_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v___x_1200_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v___x_1201_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
return v___x_1203_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_n_1206_, lean_object* v_k_1207_, lean_object* v_v_1208_){
_start:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1209_ = lean_unsigned_to_nat(0u);
v___x_1210_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_n_1206_, v___x_1209_, v_k_1207_, v_v_1208_);
return v___x_1210_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1211_; 
v___x_1211_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(lean_object* v_x_1212_, size_t v_x_1213_, size_t v_x_1214_, lean_object* v_x_1215_, lean_object* v_x_1216_){
_start:
{
if (lean_obj_tag(v_x_1212_) == 0)
{
lean_object* v_es_1217_; size_t v___x_1218_; size_t v___x_1219_; lean_object* v_j_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v_es_1217_ = lean_ctor_get(v_x_1212_, 0);
v___x_1218_ = ((size_t)31ULL);
v___x_1219_ = lean_usize_land(v_x_1213_, v___x_1218_);
v_j_1220_ = lean_usize_to_nat(v___x_1219_);
v___x_1221_ = lean_array_get_size(v_es_1217_);
v___x_1222_ = lean_nat_dec_lt(v_j_1220_, v___x_1221_);
if (v___x_1222_ == 0)
{
lean_dec(v_j_1220_);
lean_dec(v_x_1216_);
lean_dec(v_x_1215_);
return v_x_1212_;
}
else
{
lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1261_; 
lean_inc_ref(v_es_1217_);
v_isSharedCheck_1261_ = !lean_is_exclusive(v_x_1212_);
if (v_isSharedCheck_1261_ == 0)
{
lean_object* v_unused_1262_; 
v_unused_1262_ = lean_ctor_get(v_x_1212_, 0);
lean_dec(v_unused_1262_);
v___x_1224_ = v_x_1212_;
v_isShared_1225_ = v_isSharedCheck_1261_;
goto v_resetjp_1223_;
}
else
{
lean_dec(v_x_1212_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1261_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v_v_1226_; lean_object* v___x_1227_; lean_object* v_xs_x27_1228_; lean_object* v___y_1230_; 
v_v_1226_ = lean_array_fget(v_es_1217_, v_j_1220_);
v___x_1227_ = lean_box(0);
v_xs_x27_1228_ = lean_array_fset(v_es_1217_, v_j_1220_, v___x_1227_);
switch(lean_obj_tag(v_v_1226_))
{
case 0:
{
lean_object* v_key_1235_; lean_object* v_val_1236_; lean_object* v___x_1238_; uint8_t v_isShared_1239_; uint8_t v_isSharedCheck_1246_; 
v_key_1235_ = lean_ctor_get(v_v_1226_, 0);
v_val_1236_ = lean_ctor_get(v_v_1226_, 1);
v_isSharedCheck_1246_ = !lean_is_exclusive(v_v_1226_);
if (v_isSharedCheck_1246_ == 0)
{
v___x_1238_ = v_v_1226_;
v_isShared_1239_ = v_isSharedCheck_1246_;
goto v_resetjp_1237_;
}
else
{
lean_inc(v_val_1236_);
lean_inc(v_key_1235_);
lean_dec(v_v_1226_);
v___x_1238_ = lean_box(0);
v_isShared_1239_ = v_isSharedCheck_1246_;
goto v_resetjp_1237_;
}
v_resetjp_1237_:
{
uint8_t v___x_1240_; 
v___x_1240_ = l_Lean_instBEqMVarId_beq(v_x_1215_, v_key_1235_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1241_; lean_object* v___x_1242_; 
lean_del_object(v___x_1238_);
v___x_1241_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1235_, v_val_1236_, v_x_1215_, v_x_1216_);
v___x_1242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1242_, 0, v___x_1241_);
v___y_1230_ = v___x_1242_;
goto v___jp_1229_;
}
else
{
lean_object* v___x_1244_; 
lean_dec(v_val_1236_);
lean_dec(v_key_1235_);
if (v_isShared_1239_ == 0)
{
lean_ctor_set(v___x_1238_, 1, v_x_1216_);
lean_ctor_set(v___x_1238_, 0, v_x_1215_);
v___x_1244_ = v___x_1238_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v_x_1215_);
lean_ctor_set(v_reuseFailAlloc_1245_, 1, v_x_1216_);
v___x_1244_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
v___y_1230_ = v___x_1244_;
goto v___jp_1229_;
}
}
}
}
case 1:
{
lean_object* v_node_1247_; lean_object* v___x_1249_; uint8_t v_isShared_1250_; uint8_t v_isSharedCheck_1259_; 
v_node_1247_ = lean_ctor_get(v_v_1226_, 0);
v_isSharedCheck_1259_ = !lean_is_exclusive(v_v_1226_);
if (v_isSharedCheck_1259_ == 0)
{
v___x_1249_ = v_v_1226_;
v_isShared_1250_ = v_isSharedCheck_1259_;
goto v_resetjp_1248_;
}
else
{
lean_inc(v_node_1247_);
lean_dec(v_v_1226_);
v___x_1249_ = lean_box(0);
v_isShared_1250_ = v_isSharedCheck_1259_;
goto v_resetjp_1248_;
}
v_resetjp_1248_:
{
size_t v___x_1251_; size_t v___x_1252_; size_t v___x_1253_; size_t v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1257_; 
v___x_1251_ = ((size_t)5ULL);
v___x_1252_ = lean_usize_shift_right(v_x_1213_, v___x_1251_);
v___x_1253_ = ((size_t)1ULL);
v___x_1254_ = lean_usize_add(v_x_1214_, v___x_1253_);
v___x_1255_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_node_1247_, v___x_1252_, v___x_1254_, v_x_1215_, v_x_1216_);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 0, v___x_1255_);
v___x_1257_ = v___x_1249_;
goto v_reusejp_1256_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v___x_1255_);
v___x_1257_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1256_;
}
v_reusejp_1256_:
{
v___y_1230_ = v___x_1257_;
goto v___jp_1229_;
}
}
}
default: 
{
lean_object* v___x_1260_; 
v___x_1260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1260_, 0, v_x_1215_);
lean_ctor_set(v___x_1260_, 1, v_x_1216_);
v___y_1230_ = v___x_1260_;
goto v___jp_1229_;
}
}
v___jp_1229_:
{
lean_object* v___x_1231_; lean_object* v___x_1233_; 
v___x_1231_ = lean_array_fset(v_xs_x27_1228_, v_j_1220_, v___y_1230_);
lean_dec(v_j_1220_);
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 0, v___x_1231_);
v___x_1233_ = v___x_1224_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v___x_1231_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
return v___x_1233_;
}
}
}
}
}
else
{
lean_object* v_ks_1263_; lean_object* v_vs_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1282_; 
v_ks_1263_ = lean_ctor_get(v_x_1212_, 0);
v_vs_1264_ = lean_ctor_get(v_x_1212_, 1);
v_isSharedCheck_1282_ = !lean_is_exclusive(v_x_1212_);
if (v_isSharedCheck_1282_ == 0)
{
v___x_1266_ = v_x_1212_;
v_isShared_1267_ = v_isSharedCheck_1282_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_vs_1264_);
lean_inc(v_ks_1263_);
lean_dec(v_x_1212_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1282_;
goto v_resetjp_1265_;
}
v_resetjp_1265_:
{
lean_object* v___x_1269_; 
if (v_isShared_1267_ == 0)
{
v___x_1269_ = v___x_1266_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v_ks_1263_);
lean_ctor_set(v_reuseFailAlloc_1281_, 1, v_vs_1264_);
v___x_1269_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
lean_object* v_newNode_1270_; size_t v___x_1271_; uint8_t v___x_1272_; 
v_newNode_1270_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(v___x_1269_, v_x_1215_, v_x_1216_);
v___x_1271_ = ((size_t)7ULL);
v___x_1272_ = lean_usize_dec_le(v___x_1271_, v_x_1214_);
if (v___x_1272_ == 0)
{
lean_object* v___x_1273_; lean_object* v___x_1274_; uint8_t v___x_1275_; 
v___x_1273_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1270_);
v___x_1274_ = lean_unsigned_to_nat(4u);
v___x_1275_ = lean_nat_dec_lt(v___x_1273_, v___x_1274_);
lean_dec(v___x_1273_);
if (v___x_1275_ == 0)
{
lean_object* v_ks_1276_; lean_object* v_vs_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; 
v_ks_1276_ = lean_ctor_get(v_newNode_1270_, 0);
lean_inc_ref(v_ks_1276_);
v_vs_1277_ = lean_ctor_get(v_newNode_1270_, 1);
lean_inc_ref(v_vs_1277_);
lean_dec_ref(v_newNode_1270_);
v___x_1278_ = lean_unsigned_to_nat(0u);
v___x_1279_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_1280_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_x_1214_, v_ks_1276_, v_vs_1277_, v___x_1278_, v___x_1279_);
lean_dec_ref(v_vs_1277_);
lean_dec_ref(v_ks_1276_);
return v___x_1280_;
}
else
{
return v_newNode_1270_;
}
}
else
{
return v_newNode_1270_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(size_t v_depth_1283_, lean_object* v_keys_1284_, lean_object* v_vals_1285_, lean_object* v_i_1286_, lean_object* v_entries_1287_){
_start:
{
lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1288_ = lean_array_get_size(v_keys_1284_);
v___x_1289_ = lean_nat_dec_lt(v_i_1286_, v___x_1288_);
if (v___x_1289_ == 0)
{
lean_dec(v_i_1286_);
return v_entries_1287_;
}
else
{
lean_object* v_k_1290_; lean_object* v_v_1291_; uint64_t v___x_1292_; size_t v_h_1293_; size_t v___x_1294_; lean_object* v___x_1295_; size_t v___x_1296_; size_t v___x_1297_; size_t v___x_1298_; size_t v_h_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v_k_1290_ = lean_array_fget_borrowed(v_keys_1284_, v_i_1286_);
v_v_1291_ = lean_array_fget_borrowed(v_vals_1285_, v_i_1286_);
v___x_1292_ = l_Lean_instHashableMVarId_hash(v_k_1290_);
v_h_1293_ = lean_uint64_to_usize(v___x_1292_);
v___x_1294_ = ((size_t)5ULL);
v___x_1295_ = lean_unsigned_to_nat(1u);
v___x_1296_ = ((size_t)1ULL);
v___x_1297_ = lean_usize_sub(v_depth_1283_, v___x_1296_);
v___x_1298_ = lean_usize_mul(v___x_1294_, v___x_1297_);
v_h_1299_ = lean_usize_shift_right(v_h_1293_, v___x_1298_);
v___x_1300_ = lean_nat_add(v_i_1286_, v___x_1295_);
lean_dec(v_i_1286_);
lean_inc(v_v_1291_);
lean_inc(v_k_1290_);
v___x_1301_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_entries_1287_, v_h_1299_, v_depth_1283_, v_k_1290_, v_v_1291_);
v_i_1286_ = v___x_1300_;
v_entries_1287_ = v___x_1301_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_depth_1303_, lean_object* v_keys_1304_, lean_object* v_vals_1305_, lean_object* v_i_1306_, lean_object* v_entries_1307_){
_start:
{
size_t v_depth_boxed_1308_; lean_object* v_res_1309_; 
v_depth_boxed_1308_ = lean_unbox_usize(v_depth_1303_);
lean_dec(v_depth_1303_);
v_res_1309_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_boxed_1308_, v_keys_1304_, v_vals_1305_, v_i_1306_, v_entries_1307_);
lean_dec_ref(v_vals_1305_);
lean_dec_ref(v_keys_1304_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_1310_, lean_object* v_x_1311_, lean_object* v_x_1312_, lean_object* v_x_1313_, lean_object* v_x_1314_){
_start:
{
size_t v_x_4843__boxed_1315_; size_t v_x_4844__boxed_1316_; lean_object* v_res_1317_; 
v_x_4843__boxed_1315_ = lean_unbox_usize(v_x_1311_);
lean_dec(v_x_1311_);
v_x_4844__boxed_1316_ = lean_unbox_usize(v_x_1312_);
lean_dec(v_x_1312_);
v_res_1317_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1310_, v_x_4843__boxed_1315_, v_x_4844__boxed_1316_, v_x_1313_, v_x_1314_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(lean_object* v_x_1318_, lean_object* v_x_1319_, lean_object* v_x_1320_){
_start:
{
uint64_t v___x_1321_; size_t v___x_1322_; size_t v___x_1323_; lean_object* v___x_1324_; 
v___x_1321_ = l_Lean_instHashableMVarId_hash(v_x_1319_);
v___x_1322_ = lean_uint64_to_usize(v___x_1321_);
v___x_1323_ = ((size_t)1ULL);
v___x_1324_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1318_, v___x_1322_, v___x_1323_, v_x_1319_, v_x_1320_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(lean_object* v_mvarId_1325_, lean_object* v_val_1326_, lean_object* v___y_1327_){
_start:
{
lean_object* v___x_1329_; lean_object* v_mctx_1330_; lean_object* v_cache_1331_; lean_object* v_zetaDeltaFVarIds_1332_; lean_object* v_postponed_1333_; lean_object* v_diag_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1363_; 
v___x_1329_ = lean_st_ref_take(v___y_1327_);
v_mctx_1330_ = lean_ctor_get(v___x_1329_, 0);
v_cache_1331_ = lean_ctor_get(v___x_1329_, 1);
v_zetaDeltaFVarIds_1332_ = lean_ctor_get(v___x_1329_, 2);
v_postponed_1333_ = lean_ctor_get(v___x_1329_, 3);
v_diag_1334_ = lean_ctor_get(v___x_1329_, 4);
v_isSharedCheck_1363_ = !lean_is_exclusive(v___x_1329_);
if (v_isSharedCheck_1363_ == 0)
{
v___x_1336_ = v___x_1329_;
v_isShared_1337_ = v_isSharedCheck_1363_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_diag_1334_);
lean_inc(v_postponed_1333_);
lean_inc(v_zetaDeltaFVarIds_1332_);
lean_inc(v_cache_1331_);
lean_inc(v_mctx_1330_);
lean_dec(v___x_1329_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1363_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v_depth_1338_; lean_object* v_levelAssignDepth_1339_; lean_object* v_lmvarCounter_1340_; lean_object* v_mvarCounter_1341_; lean_object* v_lDecls_1342_; lean_object* v_decls_1343_; lean_object* v_userNames_1344_; lean_object* v_lAssignment_1345_; lean_object* v_eAssignment_1346_; lean_object* v_dAssignment_1347_; lean_object* v_instanceTypedMVars_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1362_; 
v_depth_1338_ = lean_ctor_get(v_mctx_1330_, 0);
v_levelAssignDepth_1339_ = lean_ctor_get(v_mctx_1330_, 1);
v_lmvarCounter_1340_ = lean_ctor_get(v_mctx_1330_, 2);
v_mvarCounter_1341_ = lean_ctor_get(v_mctx_1330_, 3);
v_lDecls_1342_ = lean_ctor_get(v_mctx_1330_, 4);
v_decls_1343_ = lean_ctor_get(v_mctx_1330_, 5);
v_userNames_1344_ = lean_ctor_get(v_mctx_1330_, 6);
v_lAssignment_1345_ = lean_ctor_get(v_mctx_1330_, 7);
v_eAssignment_1346_ = lean_ctor_get(v_mctx_1330_, 8);
v_dAssignment_1347_ = lean_ctor_get(v_mctx_1330_, 9);
v_instanceTypedMVars_1348_ = lean_ctor_get(v_mctx_1330_, 10);
v_isSharedCheck_1362_ = !lean_is_exclusive(v_mctx_1330_);
if (v_isSharedCheck_1362_ == 0)
{
v___x_1350_ = v_mctx_1330_;
v_isShared_1351_ = v_isSharedCheck_1362_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_instanceTypedMVars_1348_);
lean_inc(v_dAssignment_1347_);
lean_inc(v_eAssignment_1346_);
lean_inc(v_lAssignment_1345_);
lean_inc(v_userNames_1344_);
lean_inc(v_decls_1343_);
lean_inc(v_lDecls_1342_);
lean_inc(v_mvarCounter_1341_);
lean_inc(v_lmvarCounter_1340_);
lean_inc(v_levelAssignDepth_1339_);
lean_inc(v_depth_1338_);
lean_dec(v_mctx_1330_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1362_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1355_; 
v___x_1352_ = lean_box(0);
v___x_1353_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(v_eAssignment_1346_, v_mvarId_1325_, v_val_1326_);
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 8, v___x_1353_);
v___x_1355_ = v___x_1350_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v_depth_1338_);
lean_ctor_set(v_reuseFailAlloc_1361_, 1, v_levelAssignDepth_1339_);
lean_ctor_set(v_reuseFailAlloc_1361_, 2, v_lmvarCounter_1340_);
lean_ctor_set(v_reuseFailAlloc_1361_, 3, v_mvarCounter_1341_);
lean_ctor_set(v_reuseFailAlloc_1361_, 4, v_lDecls_1342_);
lean_ctor_set(v_reuseFailAlloc_1361_, 5, v_decls_1343_);
lean_ctor_set(v_reuseFailAlloc_1361_, 6, v_userNames_1344_);
lean_ctor_set(v_reuseFailAlloc_1361_, 7, v_lAssignment_1345_);
lean_ctor_set(v_reuseFailAlloc_1361_, 8, v___x_1353_);
lean_ctor_set(v_reuseFailAlloc_1361_, 9, v_dAssignment_1347_);
lean_ctor_set(v_reuseFailAlloc_1361_, 10, v_instanceTypedMVars_1348_);
v___x_1355_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
lean_object* v___x_1357_; 
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 0, v___x_1355_);
v___x_1357_ = v___x_1336_;
goto v_reusejp_1356_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v___x_1355_);
lean_ctor_set(v_reuseFailAlloc_1360_, 1, v_cache_1331_);
lean_ctor_set(v_reuseFailAlloc_1360_, 2, v_zetaDeltaFVarIds_1332_);
lean_ctor_set(v_reuseFailAlloc_1360_, 3, v_postponed_1333_);
lean_ctor_set(v_reuseFailAlloc_1360_, 4, v_diag_1334_);
v___x_1357_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1356_;
}
v_reusejp_1356_:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1358_ = lean_st_ref_put(v___y_1327_, v___x_1357_);
v___x_1359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1352_);
return v___x_1359_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg___boxed(lean_object* v_mvarId_1364_, lean_object* v_val_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
lean_object* v_res_1368_; 
v_res_1368_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1364_, v_val_1365_, v___y_1366_);
lean_dec(v___y_1366_);
return v_res_1368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___lam__0(lean_object* v_mvarId_1369_, lean_object* v_rule_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v___x_1378_; 
lean_inc(v_mvarId_1369_);
v___x_1378_ = l_Lean_MVarId_getDecl(v_mvarId_1369_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_);
if (lean_obj_tag(v___x_1378_) == 0)
{
lean_object* v_a_1379_; lean_object* v___x_1381_; uint8_t v_isShared_1382_; uint8_t v_isSharedCheck_1467_; 
v_a_1379_ = lean_ctor_get(v___x_1378_, 0);
v_isSharedCheck_1467_ = !lean_is_exclusive(v___x_1378_);
if (v_isSharedCheck_1467_ == 0)
{
v___x_1381_ = v___x_1378_;
v_isShared_1382_ = v_isSharedCheck_1467_;
goto v_resetjp_1380_;
}
else
{
lean_inc(v_a_1379_);
lean_dec(v___x_1378_);
v___x_1381_ = lean_box(0);
v_isShared_1382_ = v_isSharedCheck_1467_;
goto v_resetjp_1380_;
}
v_resetjp_1380_:
{
lean_object* v___x_1383_; lean_object* v_mctx_1384_; lean_object* v___y_1386_; lean_object* v_expr_1405_; lean_object* v_pattern_1406_; lean_object* v_resultPos_1407_; lean_object* v_type_1408_; uint8_t v___x_1409_; lean_object* v___x_1410_; 
v___x_1383_ = lean_st_ref_get(v___y_1374_);
v_mctx_1384_ = lean_ctor_get(v___x_1383_, 0);
lean_inc_ref(v_mctx_1384_);
lean_dec(v___x_1383_);
v_expr_1405_ = lean_ctor_get(v_rule_1370_, 0);
lean_inc_ref(v_expr_1405_);
v_pattern_1406_ = lean_ctor_get(v_rule_1370_, 1);
lean_inc_ref_n(v_pattern_1406_, 2);
v_resultPos_1407_ = lean_ctor_get(v_rule_1370_, 2);
lean_inc(v_resultPos_1407_);
lean_dec_ref(v_rule_1370_);
v_type_1408_ = lean_ctor_get(v_a_1379_, 2);
lean_inc_ref(v_type_1408_);
lean_dec(v_a_1379_);
v___x_1409_ = 1;
v___x_1410_ = l_Lean_Meta_Sym_Pattern_unify_x3f(v_pattern_1406_, v_type_1408_, v___x_1409_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_);
if (lean_obj_tag(v___x_1410_) == 0)
{
lean_object* v_a_1411_; 
v_a_1411_ = lean_ctor_get(v___x_1410_, 0);
lean_inc(v_a_1411_);
lean_dec_ref_known(v___x_1410_, 1);
if (lean_obj_tag(v_a_1411_) == 1)
{
lean_object* v_val_1412_; lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1458_; 
v_val_1412_ = lean_ctor_get(v_a_1411_, 0);
v_isSharedCheck_1458_ = !lean_is_exclusive(v_a_1411_);
if (v_isSharedCheck_1458_ == 0)
{
v___x_1414_ = v_a_1411_;
v_isShared_1415_ = v_isSharedCheck_1458_;
goto v_resetjp_1413_;
}
else
{
lean_inc(v_val_1412_);
lean_dec(v_a_1411_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1458_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v_args_1416_; uint8_t v_assignedOld_1417_; lean_object* v_unresolvedInsts_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; uint8_t v___x_1421_; 
v_args_1416_ = lean_ctor_get(v_val_1412_, 1);
v_assignedOld_1417_ = lean_ctor_get_uint8(v_val_1412_, sizeof(void*)*3);
v_unresolvedInsts_1418_ = lean_ctor_get(v_val_1412_, 2);
v___x_1419_ = lean_array_get_size(v_unresolvedInsts_1418_);
v___x_1420_ = lean_unsigned_to_nat(0u);
v___x_1421_ = lean_nat_dec_eq(v___x_1419_, v___x_1420_);
if (v___x_1421_ == 0)
{
lean_del_object(v___x_1414_);
lean_dec(v_val_1412_);
lean_dec(v_resultPos_1407_);
lean_dec_ref(v_pattern_1406_);
lean_dec_ref(v_expr_1405_);
lean_dec(v_mvarId_1369_);
v___y_1386_ = v___y_1374_;
goto v___jp_1385_;
}
else
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1425_; uint8_t v_isShared_1426_; uint8_t v_isSharedCheck_1456_; 
lean_del_object(v___x_1381_);
lean_inc(v_val_1412_);
v___x_1422_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(v_expr_1405_, v_pattern_1406_, v_val_1412_);
lean_dec_ref(v_pattern_1406_);
v___x_1423_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1369_, v___x_1422_, v___y_1374_);
v_isSharedCheck_1456_ = !lean_is_exclusive(v___x_1423_);
if (v_isSharedCheck_1456_ == 0)
{
lean_object* v_unused_1457_; 
v_unused_1457_ = lean_ctor_get(v___x_1423_, 0);
lean_dec(v_unused_1457_);
v___x_1425_ = v___x_1423_;
v_isShared_1426_ = v_isSharedCheck_1456_;
goto v_resetjp_1424_;
}
else
{
lean_dec(v___x_1423_);
v___x_1425_ = lean_box(0);
v_isShared_1426_ = v_isSharedCheck_1456_;
goto v_resetjp_1424_;
}
v_resetjp_1424_:
{
if (v_assignedOld_1417_ == 0)
{
lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1430_; 
lean_dec_ref(v_mctx_1384_);
v___x_1427_ = lean_box(0);
v___x_1428_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(v_val_1412_, v_resultPos_1407_, v___x_1427_);
lean_dec(v_val_1412_);
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 0, v___x_1428_);
v___x_1430_ = v___x_1414_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1428_);
v___x_1430_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
lean_object* v___x_1432_; 
if (v_isShared_1426_ == 0)
{
lean_ctor_set(v___x_1425_, 0, v___x_1430_);
v___x_1432_ = v___x_1425_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1430_);
v___x_1432_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
return v___x_1432_;
}
}
}
else
{
lean_object* v_mvarCounter_1435_; lean_object* v___x_1436_; 
lean_inc_ref(v_args_1416_);
lean_del_object(v___x_1425_);
lean_dec(v_val_1412_);
lean_dec(v_resultPos_1407_);
v_mvarCounter_1435_ = lean_ctor_get(v_mctx_1384_, 3);
lean_inc(v_mvarCounter_1435_);
lean_dec_ref(v_mctx_1384_);
v___x_1436_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(v_args_1416_, v_mvarCounter_1435_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_);
lean_dec(v_mvarCounter_1435_);
lean_dec_ref(v_args_1416_);
if (lean_obj_tag(v___x_1436_) == 0)
{
lean_object* v_a_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1447_; 
v_a_1437_ = lean_ctor_get(v___x_1436_, 0);
v_isSharedCheck_1447_ = !lean_is_exclusive(v___x_1436_);
if (v_isSharedCheck_1447_ == 0)
{
v___x_1439_ = v___x_1436_;
v_isShared_1440_ = v_isSharedCheck_1447_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_a_1437_);
lean_dec(v___x_1436_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1447_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v___x_1442_; 
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 0, v_a_1437_);
v___x_1442_ = v___x_1414_;
goto v_reusejp_1441_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v_a_1437_);
v___x_1442_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1441_;
}
v_reusejp_1441_:
{
lean_object* v___x_1444_; 
if (v_isShared_1440_ == 0)
{
lean_ctor_set(v___x_1439_, 0, v___x_1442_);
v___x_1444_ = v___x_1439_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v___x_1442_);
v___x_1444_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
return v___x_1444_;
}
}
}
}
else
{
lean_object* v_a_1448_; lean_object* v___x_1450_; uint8_t v_isShared_1451_; uint8_t v_isSharedCheck_1455_; 
lean_del_object(v___x_1414_);
v_a_1448_ = lean_ctor_get(v___x_1436_, 0);
v_isSharedCheck_1455_ = !lean_is_exclusive(v___x_1436_);
if (v_isSharedCheck_1455_ == 0)
{
v___x_1450_ = v___x_1436_;
v_isShared_1451_ = v_isSharedCheck_1455_;
goto v_resetjp_1449_;
}
else
{
lean_inc(v_a_1448_);
lean_dec(v___x_1436_);
v___x_1450_ = lean_box(0);
v_isShared_1451_ = v_isSharedCheck_1455_;
goto v_resetjp_1449_;
}
v_resetjp_1449_:
{
lean_object* v___x_1453_; 
if (v_isShared_1451_ == 0)
{
v___x_1453_ = v___x_1450_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1454_; 
v_reuseFailAlloc_1454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1454_, 0, v_a_1448_);
v___x_1453_ = v_reuseFailAlloc_1454_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
return v___x_1453_;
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
lean_dec(v_a_1411_);
lean_dec(v_resultPos_1407_);
lean_dec_ref(v_pattern_1406_);
lean_dec_ref(v_expr_1405_);
lean_dec(v_mvarId_1369_);
v___y_1386_ = v___y_1374_;
goto v___jp_1385_;
}
}
else
{
lean_object* v_a_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1466_; 
lean_dec(v_resultPos_1407_);
lean_dec_ref(v_pattern_1406_);
lean_dec_ref(v_expr_1405_);
lean_dec_ref(v_mctx_1384_);
lean_del_object(v___x_1381_);
lean_dec(v_mvarId_1369_);
v_a_1459_ = lean_ctor_get(v___x_1410_, 0);
v_isSharedCheck_1466_ = !lean_is_exclusive(v___x_1410_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1461_ = v___x_1410_;
v_isShared_1462_ = v_isSharedCheck_1466_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_a_1459_);
lean_dec(v___x_1410_);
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
v___jp_1385_:
{
lean_object* v___x_1387_; lean_object* v_cache_1388_; lean_object* v_zetaDeltaFVarIds_1389_; lean_object* v_postponed_1390_; lean_object* v_diag_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1403_; 
v___x_1387_ = lean_st_ref_take(v___y_1386_);
v_cache_1388_ = lean_ctor_get(v___x_1387_, 1);
v_zetaDeltaFVarIds_1389_ = lean_ctor_get(v___x_1387_, 2);
v_postponed_1390_ = lean_ctor_get(v___x_1387_, 3);
v_diag_1391_ = lean_ctor_get(v___x_1387_, 4);
v_isSharedCheck_1403_ = !lean_is_exclusive(v___x_1387_);
if (v_isSharedCheck_1403_ == 0)
{
lean_object* v_unused_1404_; 
v_unused_1404_ = lean_ctor_get(v___x_1387_, 0);
lean_dec(v_unused_1404_);
v___x_1393_ = v___x_1387_;
v_isShared_1394_ = v_isSharedCheck_1403_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_diag_1391_);
lean_inc(v_postponed_1390_);
lean_inc(v_zetaDeltaFVarIds_1389_);
lean_inc(v_cache_1388_);
lean_dec(v___x_1387_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1403_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1396_; 
if (v_isShared_1394_ == 0)
{
lean_ctor_set(v___x_1393_, 0, v_mctx_1384_);
v___x_1396_ = v___x_1393_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v_mctx_1384_);
lean_ctor_set(v_reuseFailAlloc_1402_, 1, v_cache_1388_);
lean_ctor_set(v_reuseFailAlloc_1402_, 2, v_zetaDeltaFVarIds_1389_);
lean_ctor_set(v_reuseFailAlloc_1402_, 3, v_postponed_1390_);
lean_ctor_set(v_reuseFailAlloc_1402_, 4, v_diag_1391_);
v___x_1396_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1400_; 
v___x_1397_ = lean_st_ref_put(v___y_1386_, v___x_1396_);
v___x_1398_ = lean_box(0);
if (v_isShared_1382_ == 0)
{
lean_ctor_set(v___x_1381_, 0, v___x_1398_);
v___x_1400_ = v___x_1381_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v___x_1398_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
return v___x_1400_;
}
}
}
}
}
}
else
{
lean_object* v_a_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1475_; 
lean_dec_ref(v_rule_1370_);
lean_dec(v_mvarId_1369_);
v_a_1468_ = lean_ctor_get(v___x_1378_, 0);
v_isSharedCheck_1475_ = !lean_is_exclusive(v___x_1378_);
if (v_isSharedCheck_1475_ == 0)
{
v___x_1470_ = v___x_1378_;
v_isShared_1471_ = v_isSharedCheck_1475_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_a_1468_);
lean_dec(v___x_1378_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1475_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v___x_1473_; 
if (v_isShared_1471_ == 0)
{
v___x_1473_ = v___x_1470_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1474_; 
v_reuseFailAlloc_1474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1474_, 0, v_a_1468_);
v___x_1473_ = v_reuseFailAlloc_1474_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
return v___x_1473_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___lam__0___boxed(lean_object* v_mvarId_1476_, lean_object* v_rule_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_){
_start:
{
lean_object* v_res_1485_; 
v_res_1485_ = l_Lean_Meta_Sym_BackwardRule_apply___lam__0(v_mvarId_1476_, v_rule_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_);
lean_dec(v___y_1483_);
lean_dec_ref(v___y_1482_);
lean_dec(v___y_1481_);
lean_dec_ref(v___y_1480_);
lean_dec(v___y_1479_);
lean_dec_ref(v___y_1478_);
return v_res_1485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply(lean_object* v_mvarId_1486_, lean_object* v_rule_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_){
_start:
{
lean_object* v___f_1495_; lean_object* v___x_1496_; 
lean_inc(v_mvarId_1486_);
v___f_1495_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_BackwardRule_apply___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1495_, 0, v_mvarId_1486_);
lean_closure_set(v___f_1495_, 1, v_rule_1487_);
v___x_1496_ = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1486_, v___f_1495_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___boxed(lean_object* v_mvarId_1497_, lean_object* v_rule_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_){
_start:
{
lean_object* v_res_1506_; 
v_res_1506_ = l_Lean_Meta_Sym_BackwardRule_apply(v_mvarId_1497_, v_rule_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_, v_a_1504_);
lean_dec(v_a_1504_);
lean_dec_ref(v_a_1503_);
lean_dec(v_a_1502_);
lean_dec_ref(v_a_1501_);
lean_dec(v_a_1500_);
lean_dec_ref(v_a_1499_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0(lean_object* v_mvarId_1507_, lean_object* v_val_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_){
_start:
{
lean_object* v___x_1516_; 
v___x_1516_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1507_, v_val_1508_, v___y_1512_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___boxed(lean_object* v_mvarId_1517_, lean_object* v_val_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_){
_start:
{
lean_object* v_res_1526_; 
v_res_1526_ = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0(v_mvarId_1517_, v_val_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_);
lean_dec(v___y_1524_);
lean_dec_ref(v___y_1523_);
lean_dec(v___y_1522_);
lean_dec_ref(v___y_1521_);
lean_dec(v___y_1520_);
lean_dec_ref(v___y_1519_);
return v_res_1526_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0(lean_object* v_00_u03b2_1527_, lean_object* v_x_1528_, lean_object* v_x_1529_, lean_object* v_x_1530_){
_start:
{
lean_object* v___x_1531_; 
v___x_1531_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(v_x_1528_, v_x_1529_, v_x_1530_);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1532_, lean_object* v_x_1533_, size_t v_x_1534_, size_t v_x_1535_, lean_object* v_x_1536_, lean_object* v_x_1537_){
_start:
{
lean_object* v___x_1538_; 
v___x_1538_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1533_, v_x_1534_, v_x_1535_, v_x_1536_, v_x_1537_);
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1539_, lean_object* v_x_1540_, lean_object* v_x_1541_, lean_object* v_x_1542_, lean_object* v_x_1543_, lean_object* v_x_1544_){
_start:
{
size_t v_x_5283__boxed_1545_; size_t v_x_5284__boxed_1546_; lean_object* v_res_1547_; 
v_x_5283__boxed_1545_ = lean_unbox_usize(v_x_1541_);
lean_dec(v_x_1541_);
v_x_5284__boxed_1546_ = lean_unbox_usize(v_x_1542_);
lean_dec(v_x_1542_);
v_res_1547_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2(v_00_u03b2_1539_, v_x_1540_, v_x_5283__boxed_1545_, v_x_5284__boxed_1546_, v_x_1543_, v_x_1544_);
return v_res_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_1548_, lean_object* v_n_1549_, lean_object* v_k_1550_, lean_object* v_v_1551_){
_start:
{
lean_object* v___x_1552_; 
v___x_1552_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(v_n_1549_, v_k_1550_, v_v_1551_);
return v___x_1552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_1553_, size_t v_depth_1554_, lean_object* v_keys_1555_, lean_object* v_vals_1556_, lean_object* v_heq_1557_, lean_object* v_i_1558_, lean_object* v_entries_1559_){
_start:
{
lean_object* v___x_1560_; 
v___x_1560_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_1554_, v_keys_1555_, v_vals_1556_, v_i_1558_, v_entries_1559_);
return v___x_1560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1561_, lean_object* v_depth_1562_, lean_object* v_keys_1563_, lean_object* v_vals_1564_, lean_object* v_heq_1565_, lean_object* v_i_1566_, lean_object* v_entries_1567_){
_start:
{
size_t v_depth_boxed_1568_; lean_object* v_res_1569_; 
v_depth_boxed_1568_ = lean_unbox_usize(v_depth_1562_);
lean_dec(v_depth_1562_);
v_res_1569_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5(v_00_u03b2_1561_, v_depth_boxed_1568_, v_keys_1563_, v_vals_1564_, v_heq_1565_, v_i_1566_, v_entries_1567_);
lean_dec_ref(v_vals_1564_);
lean_dec_ref(v_keys_1563_);
return v_res_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1570_, lean_object* v_x_1571_, lean_object* v_x_1572_, lean_object* v_x_1573_, lean_object* v_x_1574_){
_start:
{
lean_object* v___x_1575_; 
v___x_1575_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_x_1571_, v_x_1572_, v_x_1573_, v_x_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(lean_object* v_msgData_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_){
_start:
{
lean_object* v___x_1582_; lean_object* v_env_1583_; uint8_t v___x_1584_; lean_object* v_env_1585_; lean_object* v___x_1586_; lean_object* v_toCold_1587_; lean_object* v_mctx_1588_; lean_object* v_lctx_1589_; lean_object* v_options_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1582_ = lean_st_ref_get(v___y_1580_);
v_env_1583_ = lean_ctor_get(v___x_1582_, 0);
lean_inc_ref(v_env_1583_);
lean_dec(v___x_1582_);
v___x_1584_ = 0;
v_env_1585_ = l_Lean_Environment_setRecordingDeps(v_env_1583_, v___x_1584_);
v___x_1586_ = lean_st_ref_get(v___y_1578_);
v_toCold_1587_ = lean_ctor_get(v___y_1579_, 0);
v_mctx_1588_ = lean_ctor_get(v___x_1586_, 0);
lean_inc_ref(v_mctx_1588_);
lean_dec(v___x_1586_);
v_lctx_1589_ = lean_ctor_get(v___y_1577_, 2);
v_options_1590_ = lean_ctor_get(v_toCold_1587_, 2);
lean_inc_ref(v_options_1590_);
lean_inc_ref(v_lctx_1589_);
v___x_1591_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1591_, 0, v_env_1585_);
lean_ctor_set(v___x_1591_, 1, v_mctx_1588_);
lean_ctor_set(v___x_1591_, 2, v_lctx_1589_);
lean_ctor_set(v___x_1591_, 3, v_options_1590_);
v___x_1592_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1591_);
lean_ctor_set(v___x_1592_, 1, v_msgData_1576_);
v___x_1593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1592_);
return v___x_1593_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0___boxed(lean_object* v_msgData_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_){
_start:
{
lean_object* v_res_1600_; 
v_res_1600_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(v_msgData_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_);
lean_dec(v___y_1598_);
lean_dec_ref(v___y_1597_);
lean_dec(v___y_1596_);
lean_dec_ref(v___y_1595_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(lean_object* v_msg_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_){
_start:
{
lean_object* v_ref_1607_; lean_object* v___x_1608_; lean_object* v_a_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1617_; 
v_ref_1607_ = lean_ctor_get(v___y_1604_, 2);
v___x_1608_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(v_msg_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_);
v_a_1609_ = lean_ctor_get(v___x_1608_, 0);
v_isSharedCheck_1617_ = !lean_is_exclusive(v___x_1608_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1611_ = v___x_1608_;
v_isShared_1612_ = v_isSharedCheck_1617_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_a_1609_);
lean_dec(v___x_1608_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1617_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___x_1613_; lean_object* v___x_1615_; 
lean_inc(v_ref_1607_);
v___x_1613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1613_, 0, v_ref_1607_);
lean_ctor_set(v___x_1613_, 1, v_a_1609_);
if (v_isShared_1612_ == 0)
{
lean_ctor_set_tag(v___x_1611_, 1);
lean_ctor_set(v___x_1611_, 0, v___x_1613_);
v___x_1615_ = v___x_1611_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg___boxed(lean_object* v_msg_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_){
_start:
{
lean_object* v_res_1624_; 
v_res_1624_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v_msg_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_);
lean_dec(v___y_1622_);
lean_dec_ref(v___y_1621_);
lean_dec(v___y_1620_);
lean_dec_ref(v___y_1619_);
return v_res_1624_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1(void){
_start:
{
lean_object* v___x_1626_; lean_object* v___x_1627_; 
v___x_1626_ = ((lean_object*)(l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__0));
v___x_1627_ = l_Lean_stringToMessageData(v___x_1626_);
return v___x_1627_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3(void){
_start:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; 
v___x_1629_ = ((lean_object*)(l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__2));
v___x_1630_ = l_Lean_stringToMessageData(v___x_1629_);
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27(lean_object* v_mvarId_1631_, lean_object* v_rule_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_){
_start:
{
lean_object* v___x_1640_; 
lean_inc_ref(v_rule_1632_);
lean_inc(v_mvarId_1631_);
v___x_1640_ = l_Lean_Meta_Sym_BackwardRule_apply(v_mvarId_1631_, v_rule_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_, v_a_1638_);
if (lean_obj_tag(v___x_1640_) == 0)
{
lean_object* v_a_1641_; lean_object* v___x_1643_; uint8_t v_isShared_1644_; uint8_t v_isSharedCheck_1658_; 
v_a_1641_ = lean_ctor_get(v___x_1640_, 0);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1640_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1643_ = v___x_1640_;
v_isShared_1644_ = v_isSharedCheck_1658_;
goto v_resetjp_1642_;
}
else
{
lean_inc(v_a_1641_);
lean_dec(v___x_1640_);
v___x_1643_ = lean_box(0);
v_isShared_1644_ = v_isSharedCheck_1658_;
goto v_resetjp_1642_;
}
v_resetjp_1642_:
{
if (lean_obj_tag(v_a_1641_) == 1)
{
lean_object* v_mvarIds_1645_; lean_object* v___x_1647_; 
lean_dec_ref(v_rule_1632_);
lean_dec(v_mvarId_1631_);
v_mvarIds_1645_ = lean_ctor_get(v_a_1641_, 0);
lean_inc(v_mvarIds_1645_);
lean_dec_ref_known(v_a_1641_, 1);
if (v_isShared_1644_ == 0)
{
lean_ctor_set(v___x_1643_, 0, v_mvarIds_1645_);
v___x_1647_ = v___x_1643_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_mvarIds_1645_);
v___x_1647_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
return v___x_1647_;
}
}
else
{
lean_object* v_expr_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; 
lean_del_object(v___x_1643_);
lean_dec(v_a_1641_);
v_expr_1649_ = lean_ctor_get(v_rule_1632_, 0);
lean_inc_ref(v_expr_1649_);
lean_dec_ref(v_rule_1632_);
v___x_1650_ = lean_obj_once(&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1, &l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1_once, _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1);
v___x_1651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1651_, 0, v_mvarId_1631_);
v___x_1652_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1650_);
lean_ctor_set(v___x_1652_, 1, v___x_1651_);
v___x_1653_ = lean_obj_once(&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3, &l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3_once, _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3);
v___x_1654_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1654_, 0, v___x_1652_);
lean_ctor_set(v___x_1654_, 1, v___x_1653_);
v___x_1655_ = l_Lean_indentExpr(v_expr_1649_);
v___x_1656_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1656_, 0, v___x_1654_);
lean_ctor_set(v___x_1656_, 1, v___x_1655_);
v___x_1657_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v___x_1656_, v_a_1635_, v_a_1636_, v_a_1637_, v_a_1638_);
return v___x_1657_;
}
}
}
else
{
lean_object* v_a_1659_; lean_object* v___x_1661_; uint8_t v_isShared_1662_; uint8_t v_isSharedCheck_1666_; 
lean_dec_ref(v_rule_1632_);
lean_dec(v_mvarId_1631_);
v_a_1659_ = lean_ctor_get(v___x_1640_, 0);
v_isSharedCheck_1666_ = !lean_is_exclusive(v___x_1640_);
if (v_isSharedCheck_1666_ == 0)
{
v___x_1661_ = v___x_1640_;
v_isShared_1662_ = v_isSharedCheck_1666_;
goto v_resetjp_1660_;
}
else
{
lean_inc(v_a_1659_);
lean_dec(v___x_1640_);
v___x_1661_ = lean_box(0);
v_isShared_1662_ = v_isSharedCheck_1666_;
goto v_resetjp_1660_;
}
v_resetjp_1660_:
{
lean_object* v___x_1664_; 
if (v_isShared_1662_ == 0)
{
v___x_1664_ = v___x_1661_;
goto v_reusejp_1663_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v_a_1659_);
v___x_1664_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1663_;
}
v_reusejp_1663_:
{
return v___x_1664_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___boxed(lean_object* v_mvarId_1667_, lean_object* v_rule_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_){
_start:
{
lean_object* v_res_1676_; 
v_res_1676_ = l_Lean_Meta_Sym_BackwardRule_apply_x27(v_mvarId_1667_, v_rule_1668_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_);
lean_dec(v_a_1674_);
lean_dec_ref(v_a_1673_);
lean_dec(v_a_1672_);
lean_dec_ref(v_a_1671_);
lean_dec(v_a_1670_);
lean_dec_ref(v_a_1669_);
return v_res_1676_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0(lean_object* v_00_u03b1_1677_, lean_object* v_msg_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v_msg_1678_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___boxed(lean_object* v_00_u03b1_1687_, lean_object* v_msg_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_){
_start:
{
lean_object* v_res_1696_; 
v_res_1696_ = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0(v_00_u03b1_1687_, v_msg_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
lean_dec(v___y_1694_);
lean_dec_ref(v___y_1693_);
lean_dec(v___y_1692_);
lean_dec_ref(v___y_1691_);
lean_dec(v___y_1690_);
lean_dec_ref(v___y_1689_);
return v_res_1696_;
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
