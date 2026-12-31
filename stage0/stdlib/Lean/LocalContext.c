// Lean compiler output
// Module: Lean.LocalContext
// Imports: public import Init.Data.Nat.Control public import Lean.Data.PersistentArray public import Lean.Expr import Init.Data.ToString.Macro import Init.Omega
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_PersistentArray_forM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVarId(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_PersistentArray_anyM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_set___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isImplementationDetail(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_pop___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_findSomeM_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_isUnaryNode___redArg(lean_object*);
lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_expr_abstract_range(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
lean_object* lean_expr_lower_loose_bvars(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instBEqFVarId_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_instHashableFVarId_hash___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_PersistentHashMap_Node_isEmpty___redArg(lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_sanitizeName(lean_object*, lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_foldRev___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t l_Lean_getSanitizeNames(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
uint8_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_default_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_default_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_default_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_default_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_implDetail_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_implDetail_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_implDetail_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_implDetail_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_auxDecl_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_auxDecl_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_auxDecl_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_auxDecl_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instInhabitedLocalDeclKind_default;
LEAN_EXPORT uint8_t l_Lean_instInhabitedLocalDeclKind;
static const lean_string_object l_Lean_instReprLocalDeclKind_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.LocalDeclKind.default"};
static const lean_object* l_Lean_instReprLocalDeclKind_repr___closed__0 = (const lean_object*)&l_Lean_instReprLocalDeclKind_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprLocalDeclKind_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLocalDeclKind_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprLocalDeclKind_repr___closed__1 = (const lean_object*)&l_Lean_instReprLocalDeclKind_repr___closed__1_value;
static const lean_string_object l_Lean_instReprLocalDeclKind_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.LocalDeclKind.implDetail"};
static const lean_object* l_Lean_instReprLocalDeclKind_repr___closed__2 = (const lean_object*)&l_Lean_instReprLocalDeclKind_repr___closed__2_value;
static const lean_ctor_object l_Lean_instReprLocalDeclKind_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLocalDeclKind_repr___closed__2_value)}};
static const lean_object* l_Lean_instReprLocalDeclKind_repr___closed__3 = (const lean_object*)&l_Lean_instReprLocalDeclKind_repr___closed__3_value;
static const lean_string_object l_Lean_instReprLocalDeclKind_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.LocalDeclKind.auxDecl"};
static const lean_object* l_Lean_instReprLocalDeclKind_repr___closed__4 = (const lean_object*)&l_Lean_instReprLocalDeclKind_repr___closed__4_value;
static const lean_ctor_object l_Lean_instReprLocalDeclKind_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprLocalDeclKind_repr___closed__4_value)}};
static const lean_object* l_Lean_instReprLocalDeclKind_repr___closed__5 = (const lean_object*)&l_Lean_instReprLocalDeclKind_repr___closed__5_value;
static lean_once_cell_t l_Lean_instReprLocalDeclKind_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLocalDeclKind_repr___closed__6;
static lean_once_cell_t l_Lean_instReprLocalDeclKind_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprLocalDeclKind_repr___closed__7;
LEAN_EXPORT lean_object* l_Lean_instReprLocalDeclKind_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprLocalDeclKind_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprLocalDeclKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprLocalDeclKind_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprLocalDeclKind___closed__0 = (const lean_object*)&l_Lean_instReprLocalDeclKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprLocalDeclKind = (const lean_object*)&l_Lean_instReprLocalDeclKind___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_LocalDeclKind_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_instDecidableEqLocalDeclKind(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_instDecidableEqLocalDeclKind___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_instHashableLocalDeclKind_hash(uint8_t);
LEAN_EXPORT lean_object* l_Lean_instHashableLocalDeclKind_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_instHashableLocalDeclKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableLocalDeclKind_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instHashableLocalDeclKind___closed__0 = (const lean_object*)&l_Lean_instHashableLocalDeclKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instHashableLocalDeclKind = (const lean_object*)&l_Lean_instHashableLocalDeclKind___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_LocalDeclKind_ofBinderName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ofBinderName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_cdecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_cdecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ldecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ldecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instInhabitedLocalDecl_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_instInhabitedLocalDecl_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedLocalDecl_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedLocalDecl_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedLocalDecl_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_instInhabitedLocalDecl_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedLocalDecl_default___closed__1_value;
static lean_once_cell_t l_Lean_instInhabitedLocalDecl_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedLocalDecl_default___closed__2;
static lean_once_cell_t l_Lean_instInhabitedLocalDecl_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedLocalDecl_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_instInhabitedLocalDecl_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedLocalDecl;
LEAN_EXPORT lean_object* lean_mk_local_decl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkLocalDeclEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_mk_let_decl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkLetDeclEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_local_decl_nondep(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_nondepEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_local_decl_binder_info(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_binderInfoEx___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isLet___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_index(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_index___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setIndex(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_fvarId___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_userName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_userName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_type(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_type___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setType(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalDecl_binderInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_binderInfo___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalDecl_kind(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_kind___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isAuxDecl___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isImplementationDetail___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_LocalDecl_value_spec__0(lean_object*);
static const lean_string_object l_Lean_LocalDecl_value___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Lean.LocalContext"};
static const lean_object* l_Lean_LocalDecl_value___closed__0 = (const lean_object*)&l_Lean_LocalDecl_value___closed__0_value;
static const lean_string_object l_Lean_LocalDecl_value___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.LocalDecl.value"};
static const lean_object* l_Lean_LocalDecl_value___closed__1 = (const lean_object*)&l_Lean_LocalDecl_value___closed__1_value;
static const lean_string_object l_Lean_LocalDecl_value___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "let declaration expected"};
static const lean_object* l_Lean_LocalDecl_value___closed__2 = (const lean_object*)&l_Lean_LocalDecl_value___closed__2_value;
static lean_once_cell_t l_Lean_LocalDecl_value___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_LocalDecl_value___closed__3;
static const lean_string_object l_Lean_LocalDecl_value___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "dependent let declaration expected"};
static const lean_object* l_Lean_LocalDecl_value___closed__4 = (const lean_object*)&l_Lean_LocalDecl_value___closed__4_value;
static lean_once_cell_t l_Lean_LocalDecl_value___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_LocalDecl_value___closed__5;
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalDecl_hasValue(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_hasValue___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setValue(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setNondep(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setNondep___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isNondep(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isNondep___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setUserName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(lean_object*);
static const lean_string_object l_Lean_LocalDecl_setBinderInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.LocalDecl.setBinderInfo"};
static const lean_object* l_Lean_LocalDecl_setBinderInfo___closed__0 = (const lean_object*)&l_Lean_LocalDecl_setBinderInfo___closed__0_value;
static const lean_string_object l_Lean_LocalDecl_setBinderInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "unexpected let declaration"};
static const lean_object* l_Lean_LocalDecl_setBinderInfo___closed__1 = (const lean_object*)&l_Lean_LocalDecl_setBinderInfo___closed__1_value;
static lean_once_cell_t l_Lean_LocalDecl_setBinderInfo___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_LocalDecl_setBinderInfo___closed__2;
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setBinderInfo(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setBinderInfo___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalDecl_hasExprMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_hasExprMVar___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setKind(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setKind___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedLocalContext_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedLocalContext_default___closed__0;
static lean_once_cell_t l_Lean_instInhabitedLocalContext_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedLocalContext_default___closed__1;
static lean_once_cell_t l_Lean_instInhabitedLocalContext_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedLocalContext_default___closed__2;
static lean_once_cell_t l_Lean_instInhabitedLocalContext_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedLocalContext_default___closed__3;
static lean_once_cell_t l_Lean_instInhabitedLocalContext_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedLocalContext_default___closed__4;
LEAN_EXPORT lean_object* l_Lean_instInhabitedLocalContext_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedLocalContext;
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkEmpty___redArg();
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkEmpty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_LocalContext_mkEmpty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_LocalContext_mkEmpty___closed__0;
LEAN_EXPORT lean_object* lean_mk_empty_local_ctx(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_empty;
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_isEmpty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_local_ctx_mk_local_decl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_mkLocalDeclExported___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_local_ctx_mk_let_decl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_mkLetDeclExported___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkAuxDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_addDecl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_local_ctx_find(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_find_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFVar_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFVar_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_LocalContext_get_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.LocalContext.get!"};
static const lean_object* l_Lean_LocalContext_get_x21___closed__0 = (const lean_object*)&l_Lean_LocalContext_get_x21___closed__0_value;
static const lean_string_object l_Lean_LocalContext_get_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unknown free variable"};
static const lean_object* l_Lean_LocalContext_get_x21___closed__1 = (const lean_object*)&l_Lean_LocalContext_get_x21___closed__1_value;
static lean_once_cell_t l_Lean_LocalContext_get_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_LocalContext_get_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_LocalContext_get_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_get_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVar_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVar_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_contains(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_contains___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_containsFVar(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_containsFVar___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_LocalContext_getFVarIds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_LocalContext_getFVarIds___closed__0 = (const lean_object*)&l_Lean_LocalContext_getFVarIds___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVarIds(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVarIds___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVars(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVars___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_pop(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_LocalContext_getFromUserName_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.LocalContext.getFromUserName!"};
static const lean_object* l_Lean_LocalContext_getFromUserName_x21___closed__0 = (const lean_object*)&l_Lean_LocalContext_getFromUserName_x21___closed__0_value;
static const lean_string_object l_Lean_LocalContext_getFromUserName_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unknown local declaration `"};
static const lean_object* l_Lean_LocalContext_getFromUserName_x21___closed__1 = (const lean_object*)&l_Lean_LocalContext_getFromUserName_x21___closed__1_value;
static const lean_string_object l_Lean_LocalContext_getFromUserName_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_LocalContext_getFromUserName_x21___closed__2 = (const lean_object*)&l_Lean_LocalContext_getFromUserName_x21___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_usesUserName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_usesUserName___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_LocalContext_modifyLocalDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqFVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_LocalContext_modifyLocalDecl___closed__0 = (const lean_object*)&l_Lean_LocalContext_modifyLocalDecl___closed__0_value;
static const lean_closure_object l_Lean_LocalContext_modifyLocalDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableFVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_LocalContext_modifyLocalDecl___closed__1 = (const lean_object*)&l_Lean_LocalContext_modifyLocalDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecls(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_local_ctx_num_indices(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_numIndices___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_LocalContext_foldl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_LocalContext_foldl___redArg___closed__0 = (const lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__0_value;
static const lean_closure_object l_Lean_LocalContext_foldl___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_LocalContext_foldl___redArg___closed__1 = (const lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__1_value;
static const lean_closure_object l_Lean_LocalContext_foldl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_LocalContext_foldl___redArg___closed__2 = (const lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__2_value;
static const lean_closure_object l_Lean_LocalContext_foldl___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_LocalContext_foldl___redArg___closed__3 = (const lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__3_value;
static const lean_closure_object l_Lean_LocalContext_foldl___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_LocalContext_foldl___redArg___closed__4 = (const lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__4_value;
static const lean_closure_object l_Lean_LocalContext_foldl___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_LocalContext_foldl___redArg___closed__5 = (const lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__5_value;
static const lean_closure_object l_Lean_LocalContext_foldl___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_LocalContext_foldl___redArg___closed__6 = (const lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__6_value;
static const lean_ctor_object l_Lean_LocalContext_foldl___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__0_value),((lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__1_value)}};
static const lean_object* l_Lean_LocalContext_foldl___redArg___closed__7 = (const lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__7_value;
static const lean_ctor_object l_Lean_LocalContext_foldl___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__7_value),((lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__2_value),((lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__3_value),((lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__4_value),((lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__5_value)}};
static const lean_object* l_Lean_LocalContext_foldl___redArg___closed__8 = (const lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__8_value;
static const lean_ctor_object l_Lean_LocalContext_foldl___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__8_value),((lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__6_value)}};
static const lean_object* l_Lean_LocalContext_foldl___redArg___closed__9 = (const lean_object*)&l_Lean_LocalContext_foldl___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_size(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_size___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOfAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOfAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOf(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOf___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_LocalContext_mkBinding___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.LocalContext.mkBinding"};
static const lean_object* l_Lean_LocalContext_mkBinding___lam__0___closed__0 = (const lean_object*)&l_Lean_LocalContext_mkBinding___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_LocalContext_mkBinding___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_LocalContext_mkBinding___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding(uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_any___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_any(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_all___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_all(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_sanitizeNames(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_LocalContext_sortFVarsByContextOrder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_LocalContext_sortFVarsByContextOrder___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___closed__0 = (const lean_object*)&l_Lean_LocalContext_sortFVarsByContextOrder___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg___boxed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_LocalContext_findFromUserNames___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_LocalContext_findFromUserNames___redArg___closed__0 = (const lean_object*)&l_Lean_LocalContext_findFromUserNames___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadLCtxOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadLCtxOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_getLocalHyps___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_getLocalHyps___redArg___closed__0 = (const lean_object*)&l_Lean_getLocalHyps___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getLocalHyps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_replaceFVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDecl_replaceFVarId___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(lean_object*, lean_object*);
static const lean_array_object l_Lean_LocalContext_replaceFVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_LocalContext_replaceFVarId___closed__0 = (const lean_object*)&l_Lean_LocalContext_replaceFVarId___closed__0_value;
static const lean_ctor_object l_Lean_LocalContext_replaceFVarId___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_LocalContext_replaceFVarId___closed__0_value)}};
static const lean_object* l_Lean_LocalContext_replaceFVarId___closed__1 = (const lean_object*)&l_Lean_LocalContext_replaceFVarId___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lean_LocalDeclKind_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_LocalDeclKind_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lean_LocalDeclKind_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_default_elim___redArg(lean_object* v_default_22_){
_start:
{
lean_inc(v_default_22_);
return v_default_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_default_elim___redArg___boxed(lean_object* v_default_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_LocalDeclKind_default_elim___redArg(v_default_23_);
lean_dec(v_default_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_default_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_default_28_){
_start:
{
lean_inc(v_default_28_);
return v_default_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_default_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_default_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lean_LocalDeclKind_default_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_default_32_);
lean_dec(v_default_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_implDetail_elim___redArg(lean_object* v_implDetail_35_){
_start:
{
lean_inc(v_implDetail_35_);
return v_implDetail_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_implDetail_elim___redArg___boxed(lean_object* v_implDetail_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_LocalDeclKind_implDetail_elim___redArg(v_implDetail_36_);
lean_dec(v_implDetail_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_implDetail_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_implDetail_41_){
_start:
{
lean_inc(v_implDetail_41_);
return v_implDetail_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_implDetail_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_implDetail_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lean_LocalDeclKind_implDetail_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_implDetail_45_);
lean_dec(v_implDetail_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_auxDecl_elim___redArg(lean_object* v_auxDecl_48_){
_start:
{
lean_inc(v_auxDecl_48_);
return v_auxDecl_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_auxDecl_elim___redArg___boxed(lean_object* v_auxDecl_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_LocalDeclKind_auxDecl_elim___redArg(v_auxDecl_49_);
lean_dec(v_auxDecl_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_auxDecl_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_auxDecl_54_){
_start:
{
lean_inc(v_auxDecl_54_);
return v_auxDecl_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_auxDecl_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_auxDecl_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Lean_LocalDeclKind_auxDecl_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_auxDecl_58_);
lean_dec(v_auxDecl_58_);
return v_res_60_;
}
}
static uint8_t _init_l_Lean_instInhabitedLocalDeclKind_default(void){
_start:
{
uint8_t v___x_61_; 
v___x_61_ = 0;
return v___x_61_;
}
}
static uint8_t _init_l_Lean_instInhabitedLocalDeclKind(void){
_start:
{
uint8_t v___x_62_; 
v___x_62_ = 0;
return v___x_62_;
}
}
static lean_object* _init_l_Lean_instReprLocalDeclKind_repr___closed__6(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(2u);
v___x_73_ = lean_nat_to_int(v___x_72_);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_instReprLocalDeclKind_repr___closed__7(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_74_ = lean_unsigned_to_nat(1u);
v___x_75_ = lean_nat_to_int(v___x_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLocalDeclKind_repr(uint8_t v_x_76_, lean_object* v_prec_77_){
_start:
{
lean_object* v___y_79_; lean_object* v___y_86_; lean_object* v___y_93_; 
switch(v_x_76_)
{
case 0:
{
lean_object* v___x_99_; uint8_t v___x_100_; 
v___x_99_ = lean_unsigned_to_nat(1024u);
v___x_100_ = lean_nat_dec_le(v___x_99_, v_prec_77_);
if (v___x_100_ == 0)
{
lean_object* v___x_101_; 
v___x_101_ = lean_obj_once(&l_Lean_instReprLocalDeclKind_repr___closed__6, &l_Lean_instReprLocalDeclKind_repr___closed__6_once, _init_l_Lean_instReprLocalDeclKind_repr___closed__6);
v___y_79_ = v___x_101_;
goto v___jp_78_;
}
else
{
lean_object* v___x_102_; 
v___x_102_ = lean_obj_once(&l_Lean_instReprLocalDeclKind_repr___closed__7, &l_Lean_instReprLocalDeclKind_repr___closed__7_once, _init_l_Lean_instReprLocalDeclKind_repr___closed__7);
v___y_79_ = v___x_102_;
goto v___jp_78_;
}
}
case 1:
{
lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_103_ = lean_unsigned_to_nat(1024u);
v___x_104_ = lean_nat_dec_le(v___x_103_, v_prec_77_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; 
v___x_105_ = lean_obj_once(&l_Lean_instReprLocalDeclKind_repr___closed__6, &l_Lean_instReprLocalDeclKind_repr___closed__6_once, _init_l_Lean_instReprLocalDeclKind_repr___closed__6);
v___y_86_ = v___x_105_;
goto v___jp_85_;
}
else
{
lean_object* v___x_106_; 
v___x_106_ = lean_obj_once(&l_Lean_instReprLocalDeclKind_repr___closed__7, &l_Lean_instReprLocalDeclKind_repr___closed__7_once, _init_l_Lean_instReprLocalDeclKind_repr___closed__7);
v___y_86_ = v___x_106_;
goto v___jp_85_;
}
}
case 2:
{
lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_107_ = lean_unsigned_to_nat(1024u);
v___x_108_ = lean_nat_dec_le(v___x_107_, v_prec_77_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; 
v___x_109_ = lean_obj_once(&l_Lean_instReprLocalDeclKind_repr___closed__6, &l_Lean_instReprLocalDeclKind_repr___closed__6_once, _init_l_Lean_instReprLocalDeclKind_repr___closed__6);
v___y_93_ = v___x_109_;
goto v___jp_92_;
}
else
{
lean_object* v___x_110_; 
v___x_110_ = lean_obj_once(&l_Lean_instReprLocalDeclKind_repr___closed__7, &l_Lean_instReprLocalDeclKind_repr___closed__7_once, _init_l_Lean_instReprLocalDeclKind_repr___closed__7);
v___y_93_ = v___x_110_;
goto v___jp_92_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_78_:
{
lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_80_ = ((lean_object*)(l_Lean_instReprLocalDeclKind_repr___closed__1));
lean_inc(v___y_79_);
v___x_81_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_81_, 0, v___y_79_);
lean_ctor_set(v___x_81_, 1, v___x_80_);
v___x_82_ = 0;
v___x_83_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_83_, 0, v___x_81_);
lean_ctor_set_uint8(v___x_83_, sizeof(void*)*1, v___x_82_);
v___x_84_ = l_Repr_addAppParen(v___x_83_, v_prec_77_);
return v___x_84_;
}
v___jp_85_:
{
lean_object* v___x_87_; lean_object* v___x_88_; uint8_t v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_87_ = ((lean_object*)(l_Lean_instReprLocalDeclKind_repr___closed__3));
lean_inc(v___y_86_);
v___x_88_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_88_, 0, v___y_86_);
lean_ctor_set(v___x_88_, 1, v___x_87_);
v___x_89_ = 0;
v___x_90_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_90_, 0, v___x_88_);
lean_ctor_set_uint8(v___x_90_, sizeof(void*)*1, v___x_89_);
v___x_91_ = l_Repr_addAppParen(v___x_90_, v_prec_77_);
return v___x_91_;
}
v___jp_92_:
{
lean_object* v___x_94_; lean_object* v___x_95_; uint8_t v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_94_ = ((lean_object*)(l_Lean_instReprLocalDeclKind_repr___closed__5));
lean_inc(v___y_93_);
v___x_95_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_95_, 0, v___y_93_);
lean_ctor_set(v___x_95_, 1, v___x_94_);
v___x_96_ = 0;
v___x_97_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_97_, 0, v___x_95_);
lean_ctor_set_uint8(v___x_97_, sizeof(void*)*1, v___x_96_);
v___x_98_ = l_Repr_addAppParen(v___x_97_, v_prec_77_);
return v___x_98_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprLocalDeclKind_repr___boxed(lean_object* v_x_111_, lean_object* v_prec_112_){
_start:
{
uint8_t v_x_171__boxed_113_; lean_object* v_res_114_; 
v_x_171__boxed_113_ = lean_unbox(v_x_111_);
v_res_114_ = l_Lean_instReprLocalDeclKind_repr(v_x_171__boxed_113_, v_prec_112_);
lean_dec(v_prec_112_);
return v_res_114_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDeclKind_ofNat(lean_object* v_n_117_){
_start:
{
lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_118_ = lean_unsigned_to_nat(0u);
v___x_119_ = lean_nat_dec_le(v_n_117_, v___x_118_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_120_ = lean_unsigned_to_nat(1u);
v___x_121_ = lean_nat_dec_le(v_n_117_, v___x_120_);
if (v___x_121_ == 0)
{
uint8_t v___x_122_; 
v___x_122_ = 2;
return v___x_122_;
}
else
{
uint8_t v___x_123_; 
v___x_123_ = 1;
return v___x_123_;
}
}
else
{
uint8_t v___x_124_; 
v___x_124_ = 0;
return v___x_124_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ofNat___boxed(lean_object* v_n_125_){
_start:
{
uint8_t v_res_126_; lean_object* v_r_127_; 
v_res_126_ = l_Lean_LocalDeclKind_ofNat(v_n_125_);
lean_dec(v_n_125_);
v_r_127_ = lean_box(v_res_126_);
return v_r_127_;
}
}
LEAN_EXPORT uint8_t l_Lean_instDecidableEqLocalDeclKind(uint8_t v_x_128_, uint8_t v_y_129_){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v___x_130_ = lean_box(v_x_128_);
v___x_131_ = lean_obj_tag_nat(v___x_130_);
lean_dec(v___x_130_);
v___x_132_ = lean_box(v_y_129_);
v___x_133_ = lean_obj_tag_nat(v___x_132_);
lean_dec(v___x_132_);
v___x_134_ = lean_nat_dec_eq(v___x_131_, v___x_133_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_instDecidableEqLocalDeclKind___boxed(lean_object* v_x_135_, lean_object* v_y_136_){
_start:
{
uint8_t v_x_23__boxed_137_; uint8_t v_y_24__boxed_138_; uint8_t v_res_139_; lean_object* v_r_140_; 
v_x_23__boxed_137_ = lean_unbox(v_x_135_);
v_y_24__boxed_138_ = lean_unbox(v_y_136_);
v_res_139_ = l_Lean_instDecidableEqLocalDeclKind(v_x_23__boxed_137_, v_y_24__boxed_138_);
v_r_140_ = lean_box(v_res_139_);
return v_r_140_;
}
}
LEAN_EXPORT uint64_t l_Lean_instHashableLocalDeclKind_hash(uint8_t v_t_141_){
_start:
{
switch(v_t_141_)
{
case 0:
{
uint64_t v___x_142_; 
v___x_142_ = 0ULL;
return v___x_142_;
}
case 1:
{
uint64_t v___x_143_; 
v___x_143_ = 1ULL;
return v___x_143_;
}
case 2:
{
uint64_t v___x_144_; 
v___x_144_ = 2ULL;
return v___x_144_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instHashableLocalDeclKind_hash___boxed(lean_object* v_t_145_){
_start:
{
uint8_t v_t_boxed_146_; uint64_t v_res_147_; lean_object* v_r_148_; 
v_t_boxed_146_ = lean_unbox(v_t_145_);
v_res_147_ = l_Lean_instHashableLocalDeclKind_hash(v_t_boxed_146_);
v_r_148_ = lean_box_uint64(v_res_147_);
return v_r_148_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDeclKind_ofBinderName(lean_object* v_binderName_151_){
_start:
{
uint8_t v___x_152_; 
v___x_152_ = l_Lean_Name_isImplementationDetail(v_binderName_151_);
if (v___x_152_ == 0)
{
uint8_t v___x_153_; 
v___x_153_ = 0;
return v___x_153_;
}
else
{
uint8_t v___x_154_; 
v___x_154_ = 1;
return v___x_154_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDeclKind_ofBinderName___boxed(lean_object* v_binderName_155_){
_start:
{
uint8_t v_res_156_; lean_object* v_r_157_; 
v_res_156_ = l_Lean_LocalDeclKind_ofBinderName(v_binderName_155_);
lean_dec(v_binderName_155_);
v_r_157_ = lean_box(v_res_156_);
return v_r_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ctorIdx___impl(lean_object* v_x_158_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = lean_obj_tag_nat(v_x_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ctorIdx___impl___boxed(lean_object* v_x_160_){
_start:
{
lean_object* v_res_161_; 
v_res_161_ = l_Lean_LocalDecl_ctorIdx___impl(v_x_160_);
lean_dec_ref(v_x_160_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ctorElim___redArg(lean_object* v_t_162_, lean_object* v_k_163_){
_start:
{
if (lean_ptr_tag(v_t_162_) == 0)
{
lean_object* v_index_164_; lean_object* v_fvarId_165_; lean_object* v_userName_166_; lean_object* v_type_167_; uint8_t v_bi_168_; uint8_t v_kind_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v_index_164_ = lean_ctor_get(v_t_162_, 0);
lean_inc(v_index_164_);
v_fvarId_165_ = lean_ctor_get(v_t_162_, 1);
lean_inc(v_fvarId_165_);
v_userName_166_ = lean_ctor_get(v_t_162_, 2);
lean_inc(v_userName_166_);
v_type_167_ = lean_ctor_get(v_t_162_, 3);
lean_inc_ref(v_type_167_);
v_bi_168_ = lean_ctor_get_uint8(v_t_162_, sizeof(void*)*4);
v_kind_169_ = lean_ctor_get_uint8(v_t_162_, sizeof(void*)*4 + 1);
lean_dec_ref_known(v_t_162_, 4);
v___x_170_ = lean_box(v_bi_168_);
v___x_171_ = lean_box(v_kind_169_);
v___x_172_ = lean_apply_6(v_k_163_, v_index_164_, v_fvarId_165_, v_userName_166_, v_type_167_, v___x_170_, v___x_171_);
return v___x_172_;
}
else
{
lean_object* v_index_173_; lean_object* v_fvarId_174_; lean_object* v_userName_175_; lean_object* v_type_176_; lean_object* v_value_177_; uint8_t v_nondep_178_; uint8_t v_kind_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v_index_173_ = lean_ctor_get(v_t_162_, 0);
lean_inc(v_index_173_);
v_fvarId_174_ = lean_ctor_get(v_t_162_, 1);
lean_inc(v_fvarId_174_);
v_userName_175_ = lean_ctor_get(v_t_162_, 2);
lean_inc(v_userName_175_);
v_type_176_ = lean_ctor_get(v_t_162_, 3);
lean_inc_ref(v_type_176_);
v_value_177_ = lean_ctor_get(v_t_162_, 4);
lean_inc_ref(v_value_177_);
v_nondep_178_ = lean_ctor_get_uint8(v_t_162_, sizeof(void*)*5);
v_kind_179_ = lean_ctor_get_uint8(v_t_162_, sizeof(void*)*5 + 1);
lean_dec_ref_known(v_t_162_, 5);
v___x_180_ = lean_box(v_nondep_178_);
v___x_181_ = lean_box(v_kind_179_);
v___x_182_ = lean_apply_7(v_k_163_, v_index_173_, v_fvarId_174_, v_userName_175_, v_type_176_, v_value_177_, v___x_180_, v___x_181_);
return v___x_182_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ctorElim(lean_object* v_motive_183_, lean_object* v_ctorIdx_184_, lean_object* v_t_185_, lean_object* v_h_186_, lean_object* v_k_187_){
_start:
{
lean_object* v___x_188_; 
v___x_188_ = l_Lean_LocalDecl_ctorElim___redArg(v_t_185_, v_k_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ctorElim___boxed(lean_object* v_motive_189_, lean_object* v_ctorIdx_190_, lean_object* v_t_191_, lean_object* v_h_192_, lean_object* v_k_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l_Lean_LocalDecl_ctorElim(v_motive_189_, v_ctorIdx_190_, v_t_191_, v_h_192_, v_k_193_);
lean_dec(v_ctorIdx_190_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_cdecl_elim___redArg(lean_object* v_t_195_, lean_object* v_cdecl_196_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l_Lean_LocalDecl_ctorElim___redArg(v_t_195_, v_cdecl_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_cdecl_elim(lean_object* v_motive_198_, lean_object* v_t_199_, lean_object* v_h_200_, lean_object* v_cdecl_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = l_Lean_LocalDecl_ctorElim___redArg(v_t_199_, v_cdecl_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ldecl_elim___redArg(lean_object* v_t_203_, lean_object* v_ldecl_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = l_Lean_LocalDecl_ctorElim___redArg(v_t_203_, v_ldecl_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_ldecl_elim(lean_object* v_motive_206_, lean_object* v_t_207_, lean_object* v_h_208_, lean_object* v_ldecl_209_){
_start:
{
lean_object* v___x_210_; 
v___x_210_ = l_Lean_LocalDecl_ctorElim___redArg(v_t_207_, v_ldecl_209_);
return v___x_210_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalDecl_default___closed__2(void){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_214_ = lean_box(0);
v___x_215_ = ((lean_object*)(l_Lean_instInhabitedLocalDecl_default___closed__1));
v___x_216_ = l_Lean_Expr_const___override(v___x_215_, v___x_214_);
return v___x_216_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalDecl_default___closed__3(void){
_start:
{
uint8_t v___x_217_; uint8_t v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_217_ = 0;
v___x_218_ = 0;
v___x_219_ = lean_obj_once(&l_Lean_instInhabitedLocalDecl_default___closed__2, &l_Lean_instInhabitedLocalDecl_default___closed__2_once, _init_l_Lean_instInhabitedLocalDecl_default___closed__2);
v___x_220_ = lean_box(0);
v___x_221_ = lean_unsigned_to_nat(0u);
v___x_222_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_222_, 0, v___x_221_);
lean_ctor_set(v___x_222_, 1, v___x_220_);
lean_ctor_set(v___x_222_, 2, v___x_220_);
lean_ctor_set(v___x_222_, 3, v___x_219_);
lean_ctor_set_uint8(v___x_222_, sizeof(void*)*4, v___x_218_);
lean_ctor_set_uint8(v___x_222_, sizeof(void*)*4 + 1, v___x_217_);
return v___x_222_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalDecl_default(void){
_start:
{
lean_object* v___x_223_; 
v___x_223_ = lean_obj_once(&l_Lean_instInhabitedLocalDecl_default___closed__3, &l_Lean_instInhabitedLocalDecl_default___closed__3_once, _init_l_Lean_instInhabitedLocalDecl_default___closed__3);
return v___x_223_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalDecl(void){
_start:
{
lean_object* v___x_224_; 
v___x_224_ = l_Lean_instInhabitedLocalDecl_default;
return v___x_224_;
}
}
LEAN_EXPORT lean_object* lean_mk_local_decl(lean_object* v_index_225_, lean_object* v_fvarId_226_, lean_object* v_userName_227_, lean_object* v_type_228_, uint8_t v_bi_229_){
_start:
{
uint8_t v___x_230_; lean_object* v___x_231_; 
v___x_230_ = 0;
v___x_231_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_231_, 0, v_index_225_);
lean_ctor_set(v___x_231_, 1, v_fvarId_226_);
lean_ctor_set(v___x_231_, 2, v_userName_227_);
lean_ctor_set(v___x_231_, 3, v_type_228_);
lean_ctor_set_uint8(v___x_231_, sizeof(void*)*4, v_bi_229_);
lean_ctor_set_uint8(v___x_231_, sizeof(void*)*4 + 1, v___x_230_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLocalDeclEx___boxed(lean_object* v_index_232_, lean_object* v_fvarId_233_, lean_object* v_userName_234_, lean_object* v_type_235_, lean_object* v_bi_236_){
_start:
{
uint8_t v_bi_boxed_237_; lean_object* v_res_238_; 
v_bi_boxed_237_ = lean_unbox(v_bi_236_);
v_res_238_ = lean_mk_local_decl(v_index_232_, v_fvarId_233_, v_userName_234_, v_type_235_, v_bi_boxed_237_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* lean_mk_let_decl(lean_object* v_index_239_, lean_object* v_fvarId_240_, lean_object* v_userName_241_, lean_object* v_type_242_, lean_object* v_val_243_, uint8_t v_nondep_244_){
_start:
{
uint8_t v___x_245_; lean_object* v___x_246_; 
v___x_245_ = 0;
v___x_246_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v___x_246_, 0, v_index_239_);
lean_ctor_set(v___x_246_, 1, v_fvarId_240_);
lean_ctor_set(v___x_246_, 2, v_userName_241_);
lean_ctor_set(v___x_246_, 3, v_type_242_);
lean_ctor_set(v___x_246_, 4, v_val_243_);
lean_ctor_set_uint8(v___x_246_, sizeof(void*)*5, v_nondep_244_);
lean_ctor_set_uint8(v___x_246_, sizeof(void*)*5 + 1, v___x_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkLetDeclEx___boxed(lean_object* v_index_247_, lean_object* v_fvarId_248_, lean_object* v_userName_249_, lean_object* v_type_250_, lean_object* v_val_251_, lean_object* v_nondep_252_){
_start:
{
uint8_t v_nondep_boxed_253_; lean_object* v_res_254_; 
v_nondep_boxed_253_ = lean_unbox(v_nondep_252_);
v_res_254_ = lean_mk_let_decl(v_index_247_, v_fvarId_248_, v_userName_249_, v_type_250_, v_val_251_, v_nondep_boxed_253_);
return v_res_254_;
}
}
LEAN_EXPORT uint8_t lean_local_decl_nondep(lean_object* v_x_255_){
_start:
{
if (lean_ptr_tag(v_x_255_) == 1)
{
uint8_t v_nondep_256_; 
v_nondep_256_ = lean_ctor_get_uint8(v_x_255_, sizeof(void*)*5);
return v_nondep_256_;
}
else
{
uint8_t v___x_257_; 
v___x_257_ = 0;
return v___x_257_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_nondepEx___boxed(lean_object* v_x_258_){
_start:
{
uint8_t v_res_259_; lean_object* v_r_260_; 
v_res_259_ = lean_local_decl_nondep(v_x_258_);
lean_dec_ref(v_x_258_);
v_r_260_ = lean_box(v_res_259_);
return v_r_260_;
}
}
LEAN_EXPORT uint8_t lean_local_decl_binder_info(lean_object* v_x_261_){
_start:
{
if (lean_ptr_tag(v_x_261_) == 0)
{
uint8_t v_bi_262_; 
v_bi_262_ = lean_ctor_get_uint8(v_x_261_, sizeof(void*)*4);
return v_bi_262_;
}
else
{
uint8_t v___x_263_; 
v___x_263_ = 0;
return v___x_263_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_binderInfoEx___boxed(lean_object* v_x_264_){
_start:
{
uint8_t v_res_265_; lean_object* v_r_266_; 
v_res_265_ = lean_local_decl_binder_info(v_x_264_);
lean_dec_ref(v_x_264_);
v_r_266_ = lean_box(v_res_265_);
return v_r_266_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isLet(lean_object* v_x_267_, uint8_t v_x_268_){
_start:
{
if (lean_ptr_tag(v_x_267_) == 0)
{
uint8_t v___x_269_; 
v___x_269_ = 0;
return v___x_269_;
}
else
{
uint8_t v_nondep_270_; 
v_nondep_270_ = lean_ctor_get_uint8(v_x_267_, sizeof(void*)*5);
if (v_nondep_270_ == 0)
{
uint8_t v___x_271_; 
v___x_271_ = 1;
return v___x_271_;
}
else
{
return v_x_268_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isLet___boxed(lean_object* v_x_272_, lean_object* v_x_273_){
_start:
{
uint8_t v_x_53__boxed_274_; uint8_t v_res_275_; lean_object* v_r_276_; 
v_x_53__boxed_274_ = lean_unbox(v_x_273_);
v_res_275_ = l_Lean_LocalDecl_isLet(v_x_272_, v_x_53__boxed_274_);
lean_dec_ref(v_x_272_);
v_r_276_ = lean_box(v_res_275_);
return v_r_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_index(lean_object* v_x_277_){
_start:
{
lean_object* v_index_278_; 
v_index_278_ = lean_ctor_get(v_x_277_, 0);
lean_inc(v_index_278_);
return v_index_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_index___boxed(lean_object* v_x_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l_Lean_LocalDecl_index(v_x_279_);
lean_dec_ref(v_x_279_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setIndex(lean_object* v_x_281_, lean_object* v_x_282_){
_start:
{
if (lean_ptr_tag(v_x_281_) == 0)
{
lean_object* v_fvarId_283_; lean_object* v_userName_284_; lean_object* v_type_285_; uint8_t v_bi_286_; uint8_t v_kind_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_294_; 
v_fvarId_283_ = lean_ctor_get(v_x_281_, 1);
v_userName_284_ = lean_ctor_get(v_x_281_, 2);
v_type_285_ = lean_ctor_get(v_x_281_, 3);
v_bi_286_ = lean_ctor_get_uint8(v_x_281_, sizeof(void*)*4);
v_kind_287_ = lean_ctor_get_uint8(v_x_281_, sizeof(void*)*4 + 1);
v_isSharedCheck_294_ = !lean_is_exclusive(v_x_281_);
if (v_isSharedCheck_294_ == 0)
{
lean_object* v_unused_295_; 
v_unused_295_ = lean_ctor_get(v_x_281_, 0);
lean_dec(v_unused_295_);
v___x_289_ = v_x_281_;
v_isShared_290_ = v_isSharedCheck_294_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_type_285_);
lean_inc(v_userName_284_);
lean_inc(v_fvarId_283_);
lean_dec(v_x_281_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_294_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_292_; 
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 0, v_x_282_);
v___x_292_ = v___x_289_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v_x_282_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_fvarId_283_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v_userName_284_);
lean_ctor_set(v_reuseFailAlloc_293_, 3, v_type_285_);
lean_ctor_set_uint8(v_reuseFailAlloc_293_, sizeof(void*)*4, v_bi_286_);
lean_ctor_set_uint8(v_reuseFailAlloc_293_, sizeof(void*)*4 + 1, v_kind_287_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
return v___x_292_;
}
}
}
else
{
lean_object* v_fvarId_296_; lean_object* v_userName_297_; lean_object* v_type_298_; lean_object* v_value_299_; uint8_t v_nondep_300_; uint8_t v_kind_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_308_; 
v_fvarId_296_ = lean_ctor_get(v_x_281_, 1);
v_userName_297_ = lean_ctor_get(v_x_281_, 2);
v_type_298_ = lean_ctor_get(v_x_281_, 3);
v_value_299_ = lean_ctor_get(v_x_281_, 4);
v_nondep_300_ = lean_ctor_get_uint8(v_x_281_, sizeof(void*)*5);
v_kind_301_ = lean_ctor_get_uint8(v_x_281_, sizeof(void*)*5 + 1);
v_isSharedCheck_308_ = !lean_is_exclusive(v_x_281_);
if (v_isSharedCheck_308_ == 0)
{
lean_object* v_unused_309_; 
v_unused_309_ = lean_ctor_get(v_x_281_, 0);
lean_dec(v_unused_309_);
v___x_303_ = v_x_281_;
v_isShared_304_ = v_isSharedCheck_308_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_value_299_);
lean_inc(v_type_298_);
lean_inc(v_userName_297_);
lean_inc(v_fvarId_296_);
lean_dec(v_x_281_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_308_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
lean_object* v___x_306_; 
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 0, v_x_282_);
v___x_306_ = v___x_303_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v_x_282_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v_fvarId_296_);
lean_ctor_set(v_reuseFailAlloc_307_, 2, v_userName_297_);
lean_ctor_set(v_reuseFailAlloc_307_, 3, v_type_298_);
lean_ctor_set(v_reuseFailAlloc_307_, 4, v_value_299_);
lean_ctor_set_uint8(v_reuseFailAlloc_307_, sizeof(void*)*5, v_nondep_300_);
lean_ctor_set_uint8(v_reuseFailAlloc_307_, sizeof(void*)*5 + 1, v_kind_301_);
v___x_306_ = v_reuseFailAlloc_307_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
return v___x_306_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_fvarId(lean_object* v_x_310_){
_start:
{
lean_object* v_fvarId_311_; 
v_fvarId_311_ = lean_ctor_get(v_x_310_, 1);
lean_inc(v_fvarId_311_);
return v_fvarId_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_fvarId___boxed(lean_object* v_x_312_){
_start:
{
lean_object* v_res_313_; 
v_res_313_ = l_Lean_LocalDecl_fvarId(v_x_312_);
lean_dec_ref(v_x_312_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_userName(lean_object* v_x_314_){
_start:
{
lean_object* v_userName_315_; 
v_userName_315_ = lean_ctor_get(v_x_314_, 2);
lean_inc(v_userName_315_);
return v_userName_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_userName___boxed(lean_object* v_x_316_){
_start:
{
lean_object* v_res_317_; 
v_res_317_ = l_Lean_LocalDecl_userName(v_x_316_);
lean_dec_ref(v_x_316_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_type(lean_object* v_x_318_){
_start:
{
lean_object* v_type_319_; 
v_type_319_ = lean_ctor_get(v_x_318_, 3);
lean_inc_ref(v_type_319_);
return v_type_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_type___boxed(lean_object* v_x_320_){
_start:
{
lean_object* v_res_321_; 
v_res_321_ = l_Lean_LocalDecl_type(v_x_320_);
lean_dec_ref(v_x_320_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setType(lean_object* v_x_322_, lean_object* v_x_323_){
_start:
{
if (lean_ptr_tag(v_x_322_) == 0)
{
lean_object* v_index_324_; lean_object* v_fvarId_325_; lean_object* v_userName_326_; uint8_t v_bi_327_; uint8_t v_kind_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_335_; 
v_index_324_ = lean_ctor_get(v_x_322_, 0);
v_fvarId_325_ = lean_ctor_get(v_x_322_, 1);
v_userName_326_ = lean_ctor_get(v_x_322_, 2);
v_bi_327_ = lean_ctor_get_uint8(v_x_322_, sizeof(void*)*4);
v_kind_328_ = lean_ctor_get_uint8(v_x_322_, sizeof(void*)*4 + 1);
v_isSharedCheck_335_ = !lean_is_exclusive(v_x_322_);
if (v_isSharedCheck_335_ == 0)
{
lean_object* v_unused_336_; 
v_unused_336_ = lean_ctor_get(v_x_322_, 3);
lean_dec(v_unused_336_);
v___x_330_ = v_x_322_;
v_isShared_331_ = v_isSharedCheck_335_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_userName_326_);
lean_inc(v_fvarId_325_);
lean_inc(v_index_324_);
lean_dec(v_x_322_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_335_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_333_; 
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 3, v_x_323_);
v___x_333_ = v___x_330_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_index_324_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_fvarId_325_);
lean_ctor_set(v_reuseFailAlloc_334_, 2, v_userName_326_);
lean_ctor_set(v_reuseFailAlloc_334_, 3, v_x_323_);
lean_ctor_set_uint8(v_reuseFailAlloc_334_, sizeof(void*)*4, v_bi_327_);
lean_ctor_set_uint8(v_reuseFailAlloc_334_, sizeof(void*)*4 + 1, v_kind_328_);
v___x_333_ = v_reuseFailAlloc_334_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
return v___x_333_;
}
}
}
else
{
lean_object* v_index_337_; lean_object* v_fvarId_338_; lean_object* v_userName_339_; lean_object* v_value_340_; uint8_t v_nondep_341_; uint8_t v_kind_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_349_; 
v_index_337_ = lean_ctor_get(v_x_322_, 0);
v_fvarId_338_ = lean_ctor_get(v_x_322_, 1);
v_userName_339_ = lean_ctor_get(v_x_322_, 2);
v_value_340_ = lean_ctor_get(v_x_322_, 4);
v_nondep_341_ = lean_ctor_get_uint8(v_x_322_, sizeof(void*)*5);
v_kind_342_ = lean_ctor_get_uint8(v_x_322_, sizeof(void*)*5 + 1);
v_isSharedCheck_349_ = !lean_is_exclusive(v_x_322_);
if (v_isSharedCheck_349_ == 0)
{
lean_object* v_unused_350_; 
v_unused_350_ = lean_ctor_get(v_x_322_, 3);
lean_dec(v_unused_350_);
v___x_344_ = v_x_322_;
v_isShared_345_ = v_isSharedCheck_349_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_value_340_);
lean_inc(v_userName_339_);
lean_inc(v_fvarId_338_);
lean_inc(v_index_337_);
lean_dec(v_x_322_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_349_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_347_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 3, v_x_323_);
v___x_347_ = v___x_344_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_index_337_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_fvarId_338_);
lean_ctor_set(v_reuseFailAlloc_348_, 2, v_userName_339_);
lean_ctor_set(v_reuseFailAlloc_348_, 3, v_x_323_);
lean_ctor_set(v_reuseFailAlloc_348_, 4, v_value_340_);
lean_ctor_set_uint8(v_reuseFailAlloc_348_, sizeof(void*)*5, v_nondep_341_);
lean_ctor_set_uint8(v_reuseFailAlloc_348_, sizeof(void*)*5 + 1, v_kind_342_);
v___x_347_ = v_reuseFailAlloc_348_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
return v___x_347_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_binderInfo(lean_object* v_x_351_){
_start:
{
if (lean_ptr_tag(v_x_351_) == 0)
{
uint8_t v_bi_352_; 
v_bi_352_ = lean_ctor_get_uint8(v_x_351_, sizeof(void*)*4);
return v_bi_352_;
}
else
{
uint8_t v___x_353_; 
v___x_353_ = 0;
return v___x_353_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_binderInfo___boxed(lean_object* v_x_354_){
_start:
{
uint8_t v_res_355_; lean_object* v_r_356_; 
v_res_355_ = l_Lean_LocalDecl_binderInfo(v_x_354_);
lean_dec_ref(v_x_354_);
v_r_356_ = lean_box(v_res_355_);
return v_r_356_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_kind(lean_object* v_x_357_){
_start:
{
if (lean_ptr_tag(v_x_357_) == 0)
{
uint8_t v_kind_358_; 
v_kind_358_ = lean_ctor_get_uint8(v_x_357_, sizeof(void*)*4 + 1);
return v_kind_358_;
}
else
{
uint8_t v_kind_359_; 
v_kind_359_ = lean_ctor_get_uint8(v_x_357_, sizeof(void*)*5 + 1);
return v_kind_359_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_kind___boxed(lean_object* v_x_360_){
_start:
{
uint8_t v_res_361_; lean_object* v_r_362_; 
v_res_361_ = l_Lean_LocalDecl_kind(v_x_360_);
lean_dec_ref(v_x_360_);
v_r_362_ = lean_box(v_res_361_);
return v_r_362_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object* v_d_363_){
_start:
{
uint8_t v___y_365_; 
if (lean_ptr_tag(v_d_363_) == 0)
{
uint8_t v_kind_370_; 
v_kind_370_ = lean_ctor_get_uint8(v_d_363_, sizeof(void*)*4 + 1);
v___y_365_ = v_kind_370_;
goto v___jp_364_;
}
else
{
uint8_t v_kind_371_; 
v_kind_371_ = lean_ctor_get_uint8(v_d_363_, sizeof(void*)*5 + 1);
v___y_365_ = v_kind_371_;
goto v___jp_364_;
}
v___jp_364_:
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; uint8_t v___x_369_; 
v___x_366_ = lean_box(v___y_365_);
v___x_367_ = lean_obj_tag_nat(v___x_366_);
lean_dec(v___x_366_);
v___x_368_ = lean_unsigned_to_nat(2u);
v___x_369_ = lean_nat_dec_eq(v___x_367_, v___x_368_);
return v___x_369_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isAuxDecl___boxed(lean_object* v_d_372_){
_start:
{
uint8_t v_res_373_; lean_object* v_r_374_; 
v_res_373_ = l_Lean_LocalDecl_isAuxDecl(v_d_372_);
lean_dec_ref(v_d_372_);
v_r_374_ = lean_box(v_res_373_);
return v_r_374_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object* v_d_375_){
_start:
{
uint8_t v___y_377_; 
if (lean_ptr_tag(v_d_375_) == 0)
{
uint8_t v_kind_384_; 
v_kind_384_ = lean_ctor_get_uint8(v_d_375_, sizeof(void*)*4 + 1);
v___y_377_ = v_kind_384_;
goto v___jp_376_;
}
else
{
uint8_t v_kind_385_; 
v_kind_385_ = lean_ctor_get_uint8(v_d_375_, sizeof(void*)*5 + 1);
v___y_377_ = v_kind_385_;
goto v___jp_376_;
}
v___jp_376_:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_378_ = lean_box(v___y_377_);
v___x_379_ = lean_obj_tag_nat(v___x_378_);
lean_dec(v___x_378_);
v___x_380_ = lean_unsigned_to_nat(0u);
v___x_381_ = lean_nat_dec_eq(v___x_379_, v___x_380_);
if (v___x_381_ == 0)
{
uint8_t v___x_382_; 
v___x_382_ = 1;
return v___x_382_;
}
else
{
uint8_t v___x_383_; 
v___x_383_ = 0;
return v___x_383_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isImplementationDetail___boxed(lean_object* v_d_386_){
_start:
{
uint8_t v_res_387_; lean_object* v_r_388_; 
v_res_387_ = l_Lean_LocalDecl_isImplementationDetail(v_d_386_);
lean_dec_ref(v_d_386_);
v_r_388_ = lean_box(v_res_387_);
return v_r_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value_x3f(lean_object* v_x_389_, uint8_t v_x_390_){
_start:
{
if (lean_ptr_tag(v_x_389_) == 1)
{
uint8_t v_nondep_391_; 
v_nondep_391_ = lean_ctor_get_uint8(v_x_389_, sizeof(void*)*5);
if (v_nondep_391_ == 0)
{
lean_object* v_value_392_; lean_object* v___x_393_; 
v_value_392_ = lean_ctor_get(v_x_389_, 4);
lean_inc_ref(v_value_392_);
v___x_393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_393_, 0, v_value_392_);
return v___x_393_;
}
else
{
if (v_x_390_ == 1)
{
lean_object* v_value_394_; lean_object* v___x_395_; 
v_value_394_ = lean_ctor_get(v_x_389_, 4);
lean_inc_ref(v_value_394_);
v___x_395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_395_, 0, v_value_394_);
return v___x_395_;
}
else
{
lean_object* v___x_396_; 
v___x_396_ = lean_box(0);
return v___x_396_;
}
}
}
else
{
lean_object* v___x_397_; 
v___x_397_ = lean_box(0);
return v___x_397_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value_x3f___boxed(lean_object* v_x_398_, lean_object* v_x_399_){
_start:
{
uint8_t v_x_47__boxed_400_; lean_object* v_res_401_; 
v_x_47__boxed_400_ = lean_unbox(v_x_399_);
v_res_401_ = l_Lean_LocalDecl_value_x3f(v_x_398_, v_x_47__boxed_400_);
lean_dec_ref(v_x_398_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_LocalDecl_value_spec__0(lean_object* v_msg_402_){
_start:
{
lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_403_ = l_Lean_instInhabitedExpr;
v___x_404_ = lean_panic_fn_borrowed(v___x_403_, v_msg_402_);
return v___x_404_;
}
}
static lean_object* _init_l_Lean_LocalDecl_value___closed__3(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_408_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__2));
v___x_409_ = lean_unsigned_to_nat(54u);
v___x_410_ = lean_unsigned_to_nat(189u);
v___x_411_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__1));
v___x_412_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_413_ = l_mkPanicMessageWithDecl(v___x_412_, v___x_411_, v___x_410_, v___x_409_, v___x_408_);
return v___x_413_;
}
}
static lean_object* _init_l_Lean_LocalDecl_value___closed__5(void){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_415_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__4));
v___x_416_ = lean_unsigned_to_nat(54u);
v___x_417_ = lean_unsigned_to_nat(192u);
v___x_418_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__1));
v___x_419_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_420_ = l_mkPanicMessageWithDecl(v___x_419_, v___x_418_, v___x_417_, v___x_416_, v___x_415_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value(lean_object* v_x_421_, uint8_t v_x_422_){
_start:
{
if (lean_ptr_tag(v_x_421_) == 0)
{
lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_423_ = lean_obj_once(&l_Lean_LocalDecl_value___closed__3, &l_Lean_LocalDecl_value___closed__3_once, _init_l_Lean_LocalDecl_value___closed__3);
v___x_424_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_423_);
return v___x_424_;
}
else
{
uint8_t v_nondep_425_; 
v_nondep_425_ = lean_ctor_get_uint8(v_x_421_, sizeof(void*)*5);
if (v_nondep_425_ == 0)
{
lean_object* v_value_426_; 
v_value_426_ = lean_ctor_get(v_x_421_, 4);
lean_inc_ref(v_value_426_);
return v_value_426_;
}
else
{
if (v_x_422_ == 0)
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = lean_obj_once(&l_Lean_LocalDecl_value___closed__5, &l_Lean_LocalDecl_value___closed__5_once, _init_l_Lean_LocalDecl_value___closed__5);
v___x_428_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_427_);
return v___x_428_;
}
else
{
lean_object* v_value_429_; 
v_value_429_ = lean_ctor_get(v_x_421_, 4);
lean_inc_ref(v_value_429_);
return v_value_429_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value___boxed(lean_object* v_x_430_, lean_object* v_x_431_){
_start:
{
uint8_t v_x_143__boxed_432_; lean_object* v_res_433_; 
v_x_143__boxed_432_ = lean_unbox(v_x_431_);
v_res_433_ = l_Lean_LocalDecl_value(v_x_430_, v_x_143__boxed_432_);
lean_dec_ref(v_x_430_);
return v_res_433_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_hasValue(lean_object* v_x_434_, uint8_t v_x_435_){
_start:
{
if (lean_ptr_tag(v_x_434_) == 0)
{
uint8_t v___x_436_; 
v___x_436_ = 0;
return v___x_436_;
}
else
{
uint8_t v_nondep_437_; 
v_nondep_437_ = lean_ctor_get_uint8(v_x_434_, sizeof(void*)*5);
if (v_nondep_437_ == 0)
{
uint8_t v___x_438_; 
v___x_438_ = 1;
return v___x_438_;
}
else
{
return v_x_435_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_hasValue___boxed(lean_object* v_x_439_, lean_object* v_x_440_){
_start:
{
uint8_t v_x_72__boxed_441_; uint8_t v_res_442_; lean_object* v_r_443_; 
v_x_72__boxed_441_ = lean_unbox(v_x_440_);
v_res_442_ = l_Lean_LocalDecl_hasValue(v_x_439_, v_x_72__boxed_441_);
lean_dec_ref(v_x_439_);
v_r_443_ = lean_box(v_res_442_);
return v_r_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setValue(lean_object* v_x_444_, lean_object* v_x_445_){
_start:
{
if (lean_ptr_tag(v_x_444_) == 1)
{
lean_object* v_index_446_; lean_object* v_fvarId_447_; lean_object* v_userName_448_; lean_object* v_type_449_; uint8_t v_nondep_450_; uint8_t v_kind_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_458_; 
v_index_446_ = lean_ctor_get(v_x_444_, 0);
v_fvarId_447_ = lean_ctor_get(v_x_444_, 1);
v_userName_448_ = lean_ctor_get(v_x_444_, 2);
v_type_449_ = lean_ctor_get(v_x_444_, 3);
v_nondep_450_ = lean_ctor_get_uint8(v_x_444_, sizeof(void*)*5);
v_kind_451_ = lean_ctor_get_uint8(v_x_444_, sizeof(void*)*5 + 1);
v_isSharedCheck_458_ = !lean_is_exclusive(v_x_444_);
if (v_isSharedCheck_458_ == 0)
{
lean_object* v_unused_459_; 
v_unused_459_ = lean_ctor_get(v_x_444_, 4);
lean_dec(v_unused_459_);
v___x_453_ = v_x_444_;
v_isShared_454_ = v_isSharedCheck_458_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_type_449_);
lean_inc(v_userName_448_);
lean_inc(v_fvarId_447_);
lean_inc(v_index_446_);
lean_dec(v_x_444_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_458_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_456_; 
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 4, v_x_445_);
v___x_456_ = v___x_453_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v_index_446_);
lean_ctor_set(v_reuseFailAlloc_457_, 1, v_fvarId_447_);
lean_ctor_set(v_reuseFailAlloc_457_, 2, v_userName_448_);
lean_ctor_set(v_reuseFailAlloc_457_, 3, v_type_449_);
lean_ctor_set(v_reuseFailAlloc_457_, 4, v_x_445_);
lean_ctor_set_uint8(v_reuseFailAlloc_457_, sizeof(void*)*5, v_nondep_450_);
lean_ctor_set_uint8(v_reuseFailAlloc_457_, sizeof(void*)*5 + 1, v_kind_451_);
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
lean_dec_ref(v_x_445_);
return v_x_444_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setNondep(lean_object* v_x_460_, uint8_t v_x_461_){
_start:
{
if (lean_ptr_tag(v_x_460_) == 1)
{
lean_object* v_index_462_; lean_object* v_fvarId_463_; lean_object* v_userName_464_; lean_object* v_type_465_; lean_object* v_value_466_; uint8_t v_kind_467_; lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_474_; 
v_index_462_ = lean_ctor_get(v_x_460_, 0);
v_fvarId_463_ = lean_ctor_get(v_x_460_, 1);
v_userName_464_ = lean_ctor_get(v_x_460_, 2);
v_type_465_ = lean_ctor_get(v_x_460_, 3);
v_value_466_ = lean_ctor_get(v_x_460_, 4);
v_kind_467_ = lean_ctor_get_uint8(v_x_460_, sizeof(void*)*5 + 1);
v_isSharedCheck_474_ = !lean_is_exclusive(v_x_460_);
if (v_isSharedCheck_474_ == 0)
{
v___x_469_ = v_x_460_;
v_isShared_470_ = v_isSharedCheck_474_;
goto v_resetjp_468_;
}
else
{
lean_inc(v_value_466_);
lean_inc(v_type_465_);
lean_inc(v_userName_464_);
lean_inc(v_fvarId_463_);
lean_inc(v_index_462_);
lean_dec(v_x_460_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_474_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v___x_472_; 
if (v_isShared_470_ == 0)
{
v___x_472_ = v___x_469_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v_index_462_);
lean_ctor_set(v_reuseFailAlloc_473_, 1, v_fvarId_463_);
lean_ctor_set(v_reuseFailAlloc_473_, 2, v_userName_464_);
lean_ctor_set(v_reuseFailAlloc_473_, 3, v_type_465_);
lean_ctor_set(v_reuseFailAlloc_473_, 4, v_value_466_);
lean_ctor_set_uint8(v_reuseFailAlloc_473_, sizeof(void*)*5 + 1, v_kind_467_);
v___x_472_ = v_reuseFailAlloc_473_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
lean_ctor_set_uint8(v___x_472_, sizeof(void*)*5, v_x_461_);
return v___x_472_;
}
}
}
else
{
return v_x_460_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setNondep___boxed(lean_object* v_x_475_, lean_object* v_x_476_){
_start:
{
uint8_t v_x_23__boxed_477_; lean_object* v_res_478_; 
v_x_23__boxed_477_ = lean_unbox(v_x_476_);
v_res_478_ = l_Lean_LocalDecl_setNondep(v_x_475_, v_x_23__boxed_477_);
return v_res_478_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isNondep(lean_object* v_x_479_){
_start:
{
if (lean_ptr_tag(v_x_479_) == 1)
{
uint8_t v_nondep_480_; 
v_nondep_480_ = lean_ctor_get_uint8(v_x_479_, sizeof(void*)*5);
return v_nondep_480_;
}
else
{
uint8_t v___x_481_; 
v___x_481_ = 0;
return v___x_481_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isNondep___boxed(lean_object* v_x_482_){
_start:
{
uint8_t v_res_483_; lean_object* v_r_484_; 
v_res_483_ = l_Lean_LocalDecl_isNondep(v_x_482_);
lean_dec_ref(v_x_482_);
v_r_484_ = lean_box(v_res_483_);
return v_r_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setUserName(lean_object* v_x_485_, lean_object* v_x_486_){
_start:
{
if (lean_ptr_tag(v_x_485_) == 0)
{
lean_object* v_index_487_; lean_object* v_fvarId_488_; lean_object* v_type_489_; uint8_t v_bi_490_; uint8_t v_kind_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_498_; 
v_index_487_ = lean_ctor_get(v_x_485_, 0);
v_fvarId_488_ = lean_ctor_get(v_x_485_, 1);
v_type_489_ = lean_ctor_get(v_x_485_, 3);
v_bi_490_ = lean_ctor_get_uint8(v_x_485_, sizeof(void*)*4);
v_kind_491_ = lean_ctor_get_uint8(v_x_485_, sizeof(void*)*4 + 1);
v_isSharedCheck_498_ = !lean_is_exclusive(v_x_485_);
if (v_isSharedCheck_498_ == 0)
{
lean_object* v_unused_499_; 
v_unused_499_ = lean_ctor_get(v_x_485_, 2);
lean_dec(v_unused_499_);
v___x_493_ = v_x_485_;
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_type_489_);
lean_inc(v_fvarId_488_);
lean_inc(v_index_487_);
lean_dec(v_x_485_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_496_; 
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 2, v_x_486_);
v___x_496_ = v___x_493_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_index_487_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_fvarId_488_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_x_486_);
lean_ctor_set(v_reuseFailAlloc_497_, 3, v_type_489_);
lean_ctor_set_uint8(v_reuseFailAlloc_497_, sizeof(void*)*4, v_bi_490_);
lean_ctor_set_uint8(v_reuseFailAlloc_497_, sizeof(void*)*4 + 1, v_kind_491_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
return v___x_496_;
}
}
}
else
{
lean_object* v_index_500_; lean_object* v_fvarId_501_; lean_object* v_type_502_; lean_object* v_value_503_; uint8_t v_nondep_504_; uint8_t v_kind_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_512_; 
v_index_500_ = lean_ctor_get(v_x_485_, 0);
v_fvarId_501_ = lean_ctor_get(v_x_485_, 1);
v_type_502_ = lean_ctor_get(v_x_485_, 3);
v_value_503_ = lean_ctor_get(v_x_485_, 4);
v_nondep_504_ = lean_ctor_get_uint8(v_x_485_, sizeof(void*)*5);
v_kind_505_ = lean_ctor_get_uint8(v_x_485_, sizeof(void*)*5 + 1);
v_isSharedCheck_512_ = !lean_is_exclusive(v_x_485_);
if (v_isSharedCheck_512_ == 0)
{
lean_object* v_unused_513_; 
v_unused_513_ = lean_ctor_get(v_x_485_, 2);
lean_dec(v_unused_513_);
v___x_507_ = v_x_485_;
v_isShared_508_ = v_isSharedCheck_512_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_value_503_);
lean_inc(v_type_502_);
lean_inc(v_fvarId_501_);
lean_inc(v_index_500_);
lean_dec(v_x_485_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_512_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v___x_510_; 
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 2, v_x_486_);
v___x_510_ = v___x_507_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v_index_500_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_fvarId_501_);
lean_ctor_set(v_reuseFailAlloc_511_, 2, v_x_486_);
lean_ctor_set(v_reuseFailAlloc_511_, 3, v_type_502_);
lean_ctor_set(v_reuseFailAlloc_511_, 4, v_value_503_);
lean_ctor_set_uint8(v_reuseFailAlloc_511_, sizeof(void*)*5, v_nondep_504_);
lean_ctor_set_uint8(v_reuseFailAlloc_511_, sizeof(void*)*5 + 1, v_kind_505_);
v___x_510_ = v_reuseFailAlloc_511_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
return v___x_510_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(lean_object* v_msg_514_){
_start:
{
lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_515_ = l_Lean_instInhabitedLocalDecl_default;
v___x_516_ = lean_panic_fn_borrowed(v___x_515_, v_msg_514_);
return v___x_516_;
}
}
static lean_object* _init_l_Lean_LocalDecl_setBinderInfo___closed__2(void){
_start:
{
lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_519_ = ((lean_object*)(l_Lean_LocalDecl_setBinderInfo___closed__1));
v___x_520_ = lean_unsigned_to_nat(38u);
v___x_521_ = lean_unsigned_to_nat(254u);
v___x_522_ = ((lean_object*)(l_Lean_LocalDecl_setBinderInfo___closed__0));
v___x_523_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_524_ = l_mkPanicMessageWithDecl(v___x_523_, v___x_522_, v___x_521_, v___x_520_, v___x_519_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setBinderInfo(lean_object* v_x_525_, uint8_t v_x_526_){
_start:
{
if (lean_ptr_tag(v_x_525_) == 0)
{
lean_object* v_index_527_; lean_object* v_fvarId_528_; lean_object* v_userName_529_; lean_object* v_type_530_; uint8_t v_kind_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_538_; 
v_index_527_ = lean_ctor_get(v_x_525_, 0);
v_fvarId_528_ = lean_ctor_get(v_x_525_, 1);
v_userName_529_ = lean_ctor_get(v_x_525_, 2);
v_type_530_ = lean_ctor_get(v_x_525_, 3);
v_kind_531_ = lean_ctor_get_uint8(v_x_525_, sizeof(void*)*4 + 1);
v_isSharedCheck_538_ = !lean_is_exclusive(v_x_525_);
if (v_isSharedCheck_538_ == 0)
{
v___x_533_ = v_x_525_;
v_isShared_534_ = v_isSharedCheck_538_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_type_530_);
lean_inc(v_userName_529_);
lean_inc(v_fvarId_528_);
lean_inc(v_index_527_);
lean_dec(v_x_525_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_538_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v___x_536_; 
if (v_isShared_534_ == 0)
{
v___x_536_ = v___x_533_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_537_; 
v_reuseFailAlloc_537_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_537_, 0, v_index_527_);
lean_ctor_set(v_reuseFailAlloc_537_, 1, v_fvarId_528_);
lean_ctor_set(v_reuseFailAlloc_537_, 2, v_userName_529_);
lean_ctor_set(v_reuseFailAlloc_537_, 3, v_type_530_);
lean_ctor_set_uint8(v_reuseFailAlloc_537_, sizeof(void*)*4 + 1, v_kind_531_);
v___x_536_ = v_reuseFailAlloc_537_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*4, v_x_526_);
return v___x_536_;
}
}
}
else
{
lean_object* v___x_539_; lean_object* v___x_540_; 
lean_dec_ref_known(v_x_525_, 5);
v___x_539_ = lean_obj_once(&l_Lean_LocalDecl_setBinderInfo___closed__2, &l_Lean_LocalDecl_setBinderInfo___closed__2_once, _init_l_Lean_LocalDecl_setBinderInfo___closed__2);
v___x_540_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_539_);
return v___x_540_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setBinderInfo___boxed(lean_object* v_x_541_, lean_object* v_x_542_){
_start:
{
uint8_t v_x_84__boxed_543_; lean_object* v_res_544_; 
v_x_84__boxed_543_ = lean_unbox(v_x_542_);
v_res_544_ = l_Lean_LocalDecl_setBinderInfo(v_x_541_, v_x_84__boxed_543_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_toExpr(lean_object* v_decl_545_){
_start:
{
lean_object* v_fvarId_546_; lean_object* v___x_547_; 
v_fvarId_546_ = lean_ctor_get(v_decl_545_, 1);
lean_inc(v_fvarId_546_);
lean_dec_ref(v_decl_545_);
v___x_547_ = l_Lean_mkFVar(v_fvarId_546_);
return v___x_547_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_hasExprMVar(lean_object* v_x_548_){
_start:
{
if (lean_ptr_tag(v_x_548_) == 0)
{
lean_object* v_type_549_; uint8_t v___x_550_; 
v_type_549_ = lean_ctor_get(v_x_548_, 3);
v___x_550_ = l_Lean_Expr_hasExprMVar(v_type_549_);
return v___x_550_;
}
else
{
lean_object* v_type_551_; lean_object* v_value_552_; uint8_t v___x_553_; 
v_type_551_ = lean_ctor_get(v_x_548_, 3);
v_value_552_ = lean_ctor_get(v_x_548_, 4);
v___x_553_ = l_Lean_Expr_hasExprMVar(v_type_551_);
if (v___x_553_ == 0)
{
uint8_t v___x_554_; 
v___x_554_ = l_Lean_Expr_hasExprMVar(v_value_552_);
return v___x_554_;
}
else
{
return v___x_553_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_hasExprMVar___boxed(lean_object* v_x_555_){
_start:
{
uint8_t v_res_556_; lean_object* v_r_557_; 
v_res_556_ = l_Lean_LocalDecl_hasExprMVar(v_x_555_);
lean_dec_ref(v_x_555_);
v_r_557_ = lean_box(v_res_556_);
return v_r_557_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setKind(lean_object* v_x_558_, uint8_t v_x_559_){
_start:
{
if (lean_ptr_tag(v_x_558_) == 0)
{
lean_object* v_index_560_; lean_object* v_fvarId_561_; lean_object* v_userName_562_; lean_object* v_type_563_; uint8_t v_bi_564_; lean_object* v___x_566_; uint8_t v_isShared_567_; uint8_t v_isSharedCheck_571_; 
v_index_560_ = lean_ctor_get(v_x_558_, 0);
v_fvarId_561_ = lean_ctor_get(v_x_558_, 1);
v_userName_562_ = lean_ctor_get(v_x_558_, 2);
v_type_563_ = lean_ctor_get(v_x_558_, 3);
v_bi_564_ = lean_ctor_get_uint8(v_x_558_, sizeof(void*)*4);
v_isSharedCheck_571_ = !lean_is_exclusive(v_x_558_);
if (v_isSharedCheck_571_ == 0)
{
v___x_566_ = v_x_558_;
v_isShared_567_ = v_isSharedCheck_571_;
goto v_resetjp_565_;
}
else
{
lean_inc(v_type_563_);
lean_inc(v_userName_562_);
lean_inc(v_fvarId_561_);
lean_inc(v_index_560_);
lean_dec(v_x_558_);
v___x_566_ = lean_box(0);
v_isShared_567_ = v_isSharedCheck_571_;
goto v_resetjp_565_;
}
v_resetjp_565_:
{
lean_object* v___x_569_; 
if (v_isShared_567_ == 0)
{
v___x_569_ = v___x_566_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_index_560_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_fvarId_561_);
lean_ctor_set(v_reuseFailAlloc_570_, 2, v_userName_562_);
lean_ctor_set(v_reuseFailAlloc_570_, 3, v_type_563_);
lean_ctor_set_uint8(v_reuseFailAlloc_570_, sizeof(void*)*4, v_bi_564_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
lean_ctor_set_uint8(v___x_569_, sizeof(void*)*4 + 1, v_x_559_);
return v___x_569_;
}
}
}
else
{
lean_object* v_index_572_; lean_object* v_fvarId_573_; lean_object* v_userName_574_; lean_object* v_type_575_; lean_object* v_value_576_; uint8_t v_nondep_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_584_; 
v_index_572_ = lean_ctor_get(v_x_558_, 0);
v_fvarId_573_ = lean_ctor_get(v_x_558_, 1);
v_userName_574_ = lean_ctor_get(v_x_558_, 2);
v_type_575_ = lean_ctor_get(v_x_558_, 3);
v_value_576_ = lean_ctor_get(v_x_558_, 4);
v_nondep_577_ = lean_ctor_get_uint8(v_x_558_, sizeof(void*)*5);
v_isSharedCheck_584_ = !lean_is_exclusive(v_x_558_);
if (v_isSharedCheck_584_ == 0)
{
v___x_579_ = v_x_558_;
v_isShared_580_ = v_isSharedCheck_584_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_value_576_);
lean_inc(v_type_575_);
lean_inc(v_userName_574_);
lean_inc(v_fvarId_573_);
lean_inc(v_index_572_);
lean_dec(v_x_558_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_584_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_582_; 
if (v_isShared_580_ == 0)
{
v___x_582_ = v___x_579_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_index_572_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_fvarId_573_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v_userName_574_);
lean_ctor_set(v_reuseFailAlloc_583_, 3, v_type_575_);
lean_ctor_set(v_reuseFailAlloc_583_, 4, v_value_576_);
lean_ctor_set_uint8(v_reuseFailAlloc_583_, sizeof(void*)*5, v_nondep_577_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
lean_ctor_set_uint8(v___x_582_, sizeof(void*)*5 + 1, v_x_559_);
return v___x_582_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setKind___boxed(lean_object* v_x_585_, lean_object* v_x_586_){
_start:
{
uint8_t v_x_31__boxed_587_; lean_object* v_res_588_; 
v_x_31__boxed_587_ = lean_unbox(v_x_586_);
v_res_588_ = l_Lean_LocalDecl_setKind(v_x_585_, v_x_31__boxed_587_);
return v_res_588_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default___closed__0(void){
_start:
{
lean_object* v___x_589_; 
v___x_589_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_589_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default___closed__1(void){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__0, &l_Lean_instInhabitedLocalContext_default___closed__0_once, _init_l_Lean_instInhabitedLocalContext_default___closed__0);
v___x_591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
return v___x_591_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default___closed__2(void){
_start:
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_592_ = lean_unsigned_to_nat(32u);
v___x_593_ = lean_mk_empty_array_with_capacity(v___x_592_);
v___x_594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_594_, 0, v___x_593_);
return v___x_594_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default___closed__3(void){
_start:
{
size_t v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_595_ = ((size_t)5ULL);
v___x_596_ = lean_unsigned_to_nat(0u);
v___x_597_ = lean_unsigned_to_nat(32u);
v___x_598_ = lean_mk_empty_array_with_capacity(v___x_597_);
v___x_599_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__2, &l_Lean_instInhabitedLocalContext_default___closed__2_once, _init_l_Lean_instInhabitedLocalContext_default___closed__2);
v___x_600_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_600_, 0, v___x_599_);
lean_ctor_set(v___x_600_, 1, v___x_598_);
lean_ctor_set(v___x_600_, 2, v___x_596_);
lean_ctor_set(v___x_600_, 3, v___x_596_);
lean_ctor_set_usize(v___x_600_, 4, v___x_595_);
return v___x_600_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default___closed__4(void){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
v___x_601_ = lean_box(1);
v___x_602_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__3, &l_Lean_instInhabitedLocalContext_default___closed__3_once, _init_l_Lean_instInhabitedLocalContext_default___closed__3);
v___x_603_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__1, &l_Lean_instInhabitedLocalContext_default___closed__1_once, _init_l_Lean_instInhabitedLocalContext_default___closed__1);
v___x_604_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_604_, 0, v___x_603_);
lean_ctor_set(v___x_604_, 1, v___x_602_);
lean_ctor_set(v___x_604_, 2, v___x_601_);
return v___x_604_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default(void){
_start:
{
lean_object* v___x_605_; 
v___x_605_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__4, &l_Lean_instInhabitedLocalContext_default___closed__4_once, _init_l_Lean_instInhabitedLocalContext_default___closed__4);
return v___x_605_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext(void){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = l_Lean_instInhabitedLocalContext_default;
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkEmpty___redArg(){
_start:
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; 
v___x_608_ = lean_unsigned_to_nat(32u);
v___x_609_ = lean_mk_empty_array_with_capacity(v___x_608_);
lean_dec_ref(v___x_609_);
v___x_610_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__4, &l_Lean_instInhabitedLocalContext_default___closed__4_once, _init_l_Lean_instInhabitedLocalContext_default___closed__4);
return v___x_610_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkEmpty___redArg___boxed(lean_object* v___dummy_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_Lean_LocalContext_mkEmpty___redArg();
return v_res_612_;
}
}
static lean_object* _init_l_Lean_LocalContext_mkEmpty___closed__0(void){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = l_Lean_LocalContext_mkEmpty___redArg();
return v___x_613_;
}
}
LEAN_EXPORT lean_object* lean_mk_empty_local_ctx(lean_object* v_x_614_){
_start:
{
lean_object* v___x_615_; 
v___x_615_ = lean_obj_once(&l_Lean_LocalContext_mkEmpty___closed__0, &l_Lean_LocalContext_mkEmpty___closed__0_once, _init_l_Lean_LocalContext_mkEmpty___closed__0);
return v___x_615_;
}
}
static lean_object* _init_l_Lean_LocalContext_empty(void){
_start:
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_616_ = lean_unsigned_to_nat(32u);
v___x_617_ = lean_mk_empty_array_with_capacity(v___x_616_);
lean_dec_ref(v___x_617_);
v___x_618_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__4, &l_Lean_instInhabitedLocalContext_default___closed__4_once, _init_l_Lean_instInhabitedLocalContext_default___closed__4);
return v___x_618_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___redArg(lean_object* v_x_619_){
_start:
{
uint8_t v___x_620_; 
v___x_620_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___redArg___boxed(lean_object* v_x_621_){
_start:
{
uint8_t v_res_622_; lean_object* v_r_623_; 
v_res_622_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___redArg(v_x_621_);
lean_dec_ref(v_x_621_);
v_r_623_ = lean_box(v_res_622_);
return v_r_623_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0(lean_object* v_00_u03b2_624_, lean_object* v_x_625_){
_start:
{
uint8_t v___x_626_; 
v___x_626_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_625_);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___boxed(lean_object* v_00_u03b2_627_, lean_object* v_x_628_){
_start:
{
uint8_t v_res_629_; lean_object* v_r_630_; 
v_res_629_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0(v_00_u03b2_627_, v_x_628_);
lean_dec_ref(v_x_628_);
v_r_630_ = lean_box(v_res_629_);
return v_r_630_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isEmpty(lean_object* v_lctx_631_){
_start:
{
lean_object* v_fvarIdToDecl_632_; uint8_t v___x_633_; 
v_fvarIdToDecl_632_ = lean_ctor_get(v_lctx_631_, 0);
v___x_633_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_fvarIdToDecl_632_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isEmpty___boxed(lean_object* v_lctx_634_){
_start:
{
uint8_t v_res_635_; lean_object* v_r_636_; 
v_res_635_ = l_Lean_LocalContext_isEmpty(v_lctx_634_);
lean_dec_ref(v_lctx_634_);
v_r_636_ = lean_box(v_res_635_);
return v_r_636_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_637_, lean_object* v_x_638_, lean_object* v_x_639_, lean_object* v_x_640_){
_start:
{
lean_object* v_ks_641_; lean_object* v_vs_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_666_; 
v_ks_641_ = lean_ctor_get(v_x_637_, 0);
v_vs_642_ = lean_ctor_get(v_x_637_, 1);
v_isSharedCheck_666_ = !lean_is_exclusive(v_x_637_);
if (v_isSharedCheck_666_ == 0)
{
v___x_644_ = v_x_637_;
v_isShared_645_ = v_isSharedCheck_666_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_vs_642_);
lean_inc(v_ks_641_);
lean_dec(v_x_637_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_666_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_646_; uint8_t v___x_647_; 
v___x_646_ = lean_array_get_size(v_ks_641_);
v___x_647_ = lean_nat_dec_lt(v_x_638_, v___x_646_);
if (v___x_647_ == 0)
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_651_; 
lean_dec(v_x_638_);
v___x_648_ = lean_array_push(v_ks_641_, v_x_639_);
v___x_649_ = lean_array_push(v_vs_642_, v_x_640_);
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 1, v___x_649_);
lean_ctor_set(v___x_644_, 0, v___x_648_);
v___x_651_ = v___x_644_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v___x_648_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v___x_649_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
else
{
lean_object* v_k_x27_653_; uint8_t v___x_654_; 
v_k_x27_653_ = lean_array_fget_borrowed(v_ks_641_, v_x_638_);
v___x_654_ = l_Lean_instBEqFVarId_beq(v_x_639_, v_k_x27_653_);
if (v___x_654_ == 0)
{
lean_object* v___x_656_; 
if (v_isShared_645_ == 0)
{
v___x_656_ = v___x_644_;
goto v_reusejp_655_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v_ks_641_);
lean_ctor_set(v_reuseFailAlloc_660_, 1, v_vs_642_);
v___x_656_ = v_reuseFailAlloc_660_;
goto v_reusejp_655_;
}
v_reusejp_655_:
{
lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_657_ = lean_unsigned_to_nat(1u);
v___x_658_ = lean_nat_add(v_x_638_, v___x_657_);
lean_dec(v_x_638_);
v_x_637_ = v___x_656_;
v_x_638_ = v___x_658_;
goto _start;
}
}
else
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_664_; 
v___x_661_ = lean_array_fset(v_ks_641_, v_x_638_, v_x_639_);
v___x_662_ = lean_array_fset(v_vs_642_, v_x_638_, v_x_640_);
lean_dec(v_x_638_);
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 1, v___x_662_);
lean_ctor_set(v___x_644_, 0, v___x_661_);
v___x_664_ = v___x_644_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v___x_661_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v___x_662_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
return v___x_664_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1___redArg(lean_object* v_n_667_, lean_object* v_k_668_, lean_object* v_v_669_){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_670_ = lean_unsigned_to_nat(0u);
v___x_671_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2___redArg(v_n_667_, v___x_670_, v_k_668_, v_v_669_);
return v___x_671_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_672_; 
v___x_672_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(lean_object* v_x_673_, size_t v_x_674_, size_t v_x_675_, lean_object* v_x_676_, lean_object* v_x_677_){
_start:
{
if (lean_ptr_tag(v_x_673_) == 0)
{
lean_object* v_es_678_; size_t v___x_679_; size_t v___x_680_; lean_object* v_j_681_; lean_object* v___x_682_; uint8_t v___x_683_; 
v_es_678_ = lean_ctor_get(v_x_673_, 0);
v___x_679_ = ((size_t)31ULL);
v___x_680_ = lean_usize_land(v_x_674_, v___x_679_);
v_j_681_ = lean_usize_to_nat(v___x_680_);
v___x_682_ = lean_array_get_size(v_es_678_);
v___x_683_ = lean_nat_dec_lt(v_j_681_, v___x_682_);
if (v___x_683_ == 0)
{
lean_dec(v_j_681_);
lean_dec(v_x_677_);
lean_dec(v_x_676_);
return v_x_673_;
}
else
{
lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_723_; 
lean_inc_ref(v_es_678_);
v_isSharedCheck_723_ = !lean_is_exclusive(v_x_673_);
if (v_isSharedCheck_723_ == 0)
{
lean_object* v_unused_724_; 
v_unused_724_ = lean_ctor_get(v_x_673_, 0);
lean_dec(v_unused_724_);
v___x_685_ = v_x_673_;
v_isShared_686_ = v_isSharedCheck_723_;
goto v_resetjp_684_;
}
else
{
lean_dec(v_x_673_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_723_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v_xs_687_; lean_object* v_v_688_; lean_object* v___x_689_; lean_object* v_xs_x27_690_; lean_object* v___y_692_; 
v_xs_687_ = lean_ensure_exclusive_array(v_es_678_);
v_v_688_ = lean_array_fget_borrowed(v_xs_687_, v_j_681_);
v___x_689_ = lean_box(0);
v_xs_x27_690_ = lean_array_fset_exclusive_no_dec(v_xs_687_, v_j_681_, v___x_689_);
switch(lean_obj_tag(v_v_688_))
{
case 0:
{
lean_object* v_key_697_; lean_object* v_val_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_708_; 
v_key_697_ = lean_ctor_get(v_v_688_, 0);
v_val_698_ = lean_ctor_get(v_v_688_, 1);
v_isSharedCheck_708_ = !lean_is_exclusive(v_v_688_);
if (v_isSharedCheck_708_ == 0)
{
v___x_700_ = v_v_688_;
v_isShared_701_ = v_isSharedCheck_708_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_val_698_);
lean_inc(v_key_697_);
lean_dec(v_v_688_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_708_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
uint8_t v___x_702_; 
v___x_702_ = l_Lean_instBEqFVarId_beq(v_x_676_, v_key_697_);
if (v___x_702_ == 0)
{
lean_object* v___x_703_; lean_object* v___x_704_; 
lean_del_object(v___x_700_);
v___x_703_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_697_, v_val_698_, v_x_676_, v_x_677_);
v___x_704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_704_, 0, v___x_703_);
v___y_692_ = v___x_704_;
goto v___jp_691_;
}
else
{
lean_object* v___x_706_; 
lean_dec(v_val_698_);
lean_dec(v_key_697_);
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 1, v_x_677_);
lean_ctor_set(v___x_700_, 0, v_x_676_);
v___x_706_ = v___x_700_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v_x_676_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_x_677_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
v___y_692_ = v___x_706_;
goto v___jp_691_;
}
}
}
}
case 1:
{
lean_object* v_node_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_721_; 
v_node_709_ = lean_ctor_get(v_v_688_, 0);
v_isSharedCheck_721_ = !lean_is_exclusive(v_v_688_);
if (v_isSharedCheck_721_ == 0)
{
v___x_711_ = v_v_688_;
v_isShared_712_ = v_isSharedCheck_721_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_node_709_);
lean_dec(v_v_688_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_721_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
size_t v___x_713_; size_t v___x_714_; size_t v___x_715_; size_t v___x_716_; lean_object* v___x_717_; lean_object* v___x_719_; 
v___x_713_ = ((size_t)5ULL);
v___x_714_ = lean_usize_shift_right(v_x_674_, v___x_713_);
v___x_715_ = ((size_t)1ULL);
v___x_716_ = lean_usize_add(v_x_675_, v___x_715_);
v___x_717_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_node_709_, v___x_714_, v___x_716_, v_x_676_, v_x_677_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_717_);
v___x_719_ = v___x_711_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v___x_717_);
v___x_719_ = v_reuseFailAlloc_720_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
v___y_692_ = v___x_719_;
goto v___jp_691_;
}
}
}
case 2:
{
lean_object* v___x_722_; 
v___x_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_722_, 0, v_x_676_);
lean_ctor_set(v___x_722_, 1, v_x_677_);
v___y_692_ = v___x_722_;
goto v___jp_691_;
}
default: LEAN_UNREACHABLE();
}
v___jp_691_:
{
lean_object* v___x_693_; lean_object* v___x_695_; 
v___x_693_ = lean_array_fset(v_xs_x27_690_, v_j_681_, v___y_692_);
lean_dec(v_j_681_);
if (v_isShared_686_ == 0)
{
lean_ctor_set(v___x_685_, 0, v___x_693_);
v___x_695_ = v___x_685_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v___x_693_);
v___x_695_ = v_reuseFailAlloc_696_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
return v___x_695_;
}
}
}
}
}
else
{
lean_object* v_ks_725_; lean_object* v_vs_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_744_; 
v_ks_725_ = lean_ctor_get(v_x_673_, 0);
v_vs_726_ = lean_ctor_get(v_x_673_, 1);
v_isSharedCheck_744_ = !lean_is_exclusive(v_x_673_);
if (v_isSharedCheck_744_ == 0)
{
v___x_728_ = v_x_673_;
v_isShared_729_ = v_isSharedCheck_744_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_vs_726_);
lean_inc(v_ks_725_);
lean_dec(v_x_673_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_744_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_731_; 
if (v_isShared_729_ == 0)
{
v___x_731_ = v___x_728_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v_ks_725_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v_vs_726_);
v___x_731_ = v_reuseFailAlloc_743_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
lean_object* v_newNode_732_; size_t v___x_733_; uint8_t v___x_734_; 
v_newNode_732_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1___redArg(v___x_731_, v_x_676_, v_x_677_);
v___x_733_ = ((size_t)7ULL);
v___x_734_ = lean_usize_dec_le(v___x_733_, v_x_675_);
if (v___x_734_ == 0)
{
lean_object* v___x_735_; lean_object* v___x_736_; uint8_t v___x_737_; 
v___x_735_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_732_);
v___x_736_ = lean_unsigned_to_nat(4u);
v___x_737_ = lean_nat_dec_lt(v___x_735_, v___x_736_);
lean_dec(v___x_735_);
if (v___x_737_ == 0)
{
lean_object* v_ks_738_; lean_object* v_vs_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v_ks_738_ = lean_ctor_get(v_newNode_732_, 0);
lean_inc_ref(v_ks_738_);
v_vs_739_ = lean_ctor_get(v_newNode_732_, 1);
lean_inc_ref(v_vs_739_);
lean_dec_ref(v_newNode_732_);
v___x_740_ = lean_unsigned_to_nat(0u);
v___x_741_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0);
v___x_742_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(v_x_675_, v_ks_738_, v_vs_739_, v___x_740_, v___x_741_);
lean_dec_ref(v_vs_739_);
lean_dec_ref(v_ks_738_);
return v___x_742_;
}
else
{
return v_newNode_732_;
}
}
else
{
return v_newNode_732_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(size_t v_depth_745_, lean_object* v_keys_746_, lean_object* v_vals_747_, lean_object* v_i_748_, lean_object* v_entries_749_){
_start:
{
lean_object* v___x_750_; uint8_t v___x_751_; 
v___x_750_ = lean_array_get_size(v_keys_746_);
v___x_751_ = lean_nat_dec_lt(v_i_748_, v___x_750_);
if (v___x_751_ == 0)
{
lean_dec(v_i_748_);
return v_entries_749_;
}
else
{
lean_object* v_k_752_; lean_object* v_v_753_; uint64_t v___x_754_; size_t v_h_755_; size_t v___x_756_; lean_object* v___x_757_; size_t v___x_758_; size_t v___x_759_; size_t v___x_760_; size_t v_h_761_; lean_object* v___x_762_; lean_object* v___x_763_; 
v_k_752_ = lean_array_fget_borrowed(v_keys_746_, v_i_748_);
v_v_753_ = lean_array_fget_borrowed(v_vals_747_, v_i_748_);
v___x_754_ = l_Lean_instHashableFVarId_hash(v_k_752_);
v_h_755_ = lean_uint64_to_usize(v___x_754_);
v___x_756_ = ((size_t)5ULL);
v___x_757_ = lean_unsigned_to_nat(1u);
v___x_758_ = ((size_t)1ULL);
v___x_759_ = lean_usize_sub(v_depth_745_, v___x_758_);
v___x_760_ = lean_usize_mul(v___x_756_, v___x_759_);
v_h_761_ = lean_usize_shift_right(v_h_755_, v___x_760_);
v___x_762_ = lean_nat_add(v_i_748_, v___x_757_);
lean_dec(v_i_748_);
lean_inc(v_v_753_);
lean_inc(v_k_752_);
v___x_763_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_entries_749_, v_h_761_, v_depth_745_, v_k_752_, v_v_753_);
v_i_748_ = v___x_762_;
v_entries_749_ = v___x_763_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_765_, lean_object* v_keys_766_, lean_object* v_vals_767_, lean_object* v_i_768_, lean_object* v_entries_769_){
_start:
{
size_t v_depth_boxed_770_; lean_object* v_res_771_; 
v_depth_boxed_770_ = lean_unbox_usize(v_depth_765_);
lean_dec(v_depth_765_);
v_res_771_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(v_depth_boxed_770_, v_keys_766_, v_vals_767_, v_i_768_, v_entries_769_);
lean_dec_ref(v_vals_767_);
lean_dec_ref(v_keys_766_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___boxed(lean_object* v_x_772_, lean_object* v_x_773_, lean_object* v_x_774_, lean_object* v_x_775_, lean_object* v_x_776_){
_start:
{
size_t v_x_365__boxed_777_; size_t v_x_366__boxed_778_; lean_object* v_res_779_; 
v_x_365__boxed_777_ = lean_unbox_usize(v_x_773_);
lean_dec(v_x_773_);
v_x_366__boxed_778_ = lean_unbox_usize(v_x_774_);
lean_dec(v_x_774_);
v_res_779_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_x_772_, v_x_365__boxed_777_, v_x_366__boxed_778_, v_x_775_, v_x_776_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(lean_object* v_x_780_, lean_object* v_x_781_, lean_object* v_x_782_){
_start:
{
uint64_t v___x_783_; size_t v___x_784_; size_t v___x_785_; lean_object* v___x_786_; 
v___x_783_ = l_Lean_instHashableFVarId_hash(v_x_781_);
v___x_784_ = lean_uint64_to_usize(v___x_783_);
v___x_785_ = ((size_t)1ULL);
v___x_786_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_x_780_, v___x_784_, v___x_785_, v_x_781_, v_x_782_);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object* v_lctx_787_, lean_object* v_fvarId_788_, lean_object* v_userName_789_, lean_object* v_type_790_, uint8_t v_bi_791_, uint8_t v_kind_792_){
_start:
{
lean_object* v_decls_793_; lean_object* v_fvarIdToDecl_794_; lean_object* v_auxDeclToFullName_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_807_; 
v_decls_793_ = lean_ctor_get(v_lctx_787_, 1);
v_fvarIdToDecl_794_ = lean_ctor_get(v_lctx_787_, 0);
v_auxDeclToFullName_795_ = lean_ctor_get(v_lctx_787_, 2);
v_isSharedCheck_807_ = !lean_is_exclusive(v_lctx_787_);
if (v_isSharedCheck_807_ == 0)
{
v___x_797_ = v_lctx_787_;
v_isShared_798_ = v_isSharedCheck_807_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_auxDeclToFullName_795_);
lean_inc(v_decls_793_);
lean_inc(v_fvarIdToDecl_794_);
lean_dec(v_lctx_787_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_807_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v_size_799_; lean_object* v_decl_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_805_; 
v_size_799_ = lean_ctor_get(v_decls_793_, 2);
lean_inc(v_fvarId_788_);
lean_inc(v_size_799_);
v_decl_800_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_decl_800_, 0, v_size_799_);
lean_ctor_set(v_decl_800_, 1, v_fvarId_788_);
lean_ctor_set(v_decl_800_, 2, v_userName_789_);
lean_ctor_set(v_decl_800_, 3, v_type_790_);
lean_ctor_set_uint8(v_decl_800_, sizeof(void*)*4, v_bi_791_);
lean_ctor_set_uint8(v_decl_800_, sizeof(void*)*4 + 1, v_kind_792_);
lean_inc_ref(v_decl_800_);
v___x_801_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_794_, v_fvarId_788_, v_decl_800_);
v___x_802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_802_, 0, v_decl_800_);
v___x_803_ = l_Lean_PersistentArray_push___redArg(v_decls_793_, v___x_802_);
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 1, v___x_803_);
lean_ctor_set(v___x_797_, 0, v___x_801_);
v___x_805_ = v___x_797_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v___x_801_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v___x_803_);
lean_ctor_set(v_reuseFailAlloc_806_, 2, v_auxDeclToFullName_795_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLocalDecl___boxed(lean_object* v_lctx_808_, lean_object* v_fvarId_809_, lean_object* v_userName_810_, lean_object* v_type_811_, lean_object* v_bi_812_, lean_object* v_kind_813_){
_start:
{
uint8_t v_bi_boxed_814_; uint8_t v_kind_boxed_815_; lean_object* v_res_816_; 
v_bi_boxed_814_ = lean_unbox(v_bi_812_);
v_kind_boxed_815_ = lean_unbox(v_kind_813_);
v_res_816_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_808_, v_fvarId_809_, v_userName_810_, v_type_811_, v_bi_boxed_814_, v_kind_boxed_815_);
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0(lean_object* v_00_u03b2_817_, lean_object* v_x_818_, lean_object* v_x_819_, lean_object* v_x_820_){
_start:
{
lean_object* v___x_821_; 
v___x_821_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_x_818_, v_x_819_, v_x_820_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0(lean_object* v_00_u03b2_822_, lean_object* v_x_823_, size_t v_x_824_, size_t v_x_825_, lean_object* v_x_826_, lean_object* v_x_827_){
_start:
{
lean_object* v___x_828_; 
v___x_828_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_x_823_, v_x_824_, v_x_825_, v_x_826_, v_x_827_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_829_, lean_object* v_x_830_, lean_object* v_x_831_, lean_object* v_x_832_, lean_object* v_x_833_, lean_object* v_x_834_){
_start:
{
size_t v_x_567__boxed_835_; size_t v_x_568__boxed_836_; lean_object* v_res_837_; 
v_x_567__boxed_835_ = lean_unbox_usize(v_x_831_);
lean_dec(v_x_831_);
v_x_568__boxed_836_ = lean_unbox_usize(v_x_832_);
lean_dec(v_x_832_);
v_res_837_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0(v_00_u03b2_829_, v_x_830_, v_x_567__boxed_835_, v_x_568__boxed_836_, v_x_833_, v_x_834_);
return v_res_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_838_, lean_object* v_n_839_, lean_object* v_k_840_, lean_object* v_v_841_){
_start:
{
lean_object* v___x_842_; 
v___x_842_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1___redArg(v_n_839_, v_k_840_, v_v_841_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_843_, size_t v_depth_844_, lean_object* v_keys_845_, lean_object* v_vals_846_, lean_object* v_heq_847_, lean_object* v_i_848_, lean_object* v_entries_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(v_depth_844_, v_keys_845_, v_vals_846_, v_i_848_, v_entries_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_851_, lean_object* v_depth_852_, lean_object* v_keys_853_, lean_object* v_vals_854_, lean_object* v_heq_855_, lean_object* v_i_856_, lean_object* v_entries_857_){
_start:
{
size_t v_depth_boxed_858_; lean_object* v_res_859_; 
v_depth_boxed_858_ = lean_unbox_usize(v_depth_852_);
lean_dec(v_depth_852_);
v_res_859_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2(v_00_u03b2_851_, v_depth_boxed_858_, v_keys_853_, v_vals_854_, v_heq_855_, v_i_856_, v_entries_857_);
lean_dec_ref(v_vals_854_);
lean_dec_ref(v_keys_853_);
return v_res_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_860_, lean_object* v_x_861_, lean_object* v_x_862_, lean_object* v_x_863_, lean_object* v_x_864_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2___redArg(v_x_861_, v_x_862_, v_x_863_, v_x_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_mk_local_decl(lean_object* v_lctx_866_, lean_object* v_fvarId_867_, lean_object* v_userName_868_, lean_object* v_type_869_, uint8_t v_bi_870_){
_start:
{
uint8_t v___x_871_; lean_object* v___x_872_; 
v___x_871_ = 0;
v___x_872_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_866_, v_fvarId_867_, v_userName_868_, v_type_869_, v_bi_870_, v___x_871_);
return v___x_872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_mkLocalDeclExported___boxed(lean_object* v_lctx_873_, lean_object* v_fvarId_874_, lean_object* v_userName_875_, lean_object* v_type_876_, lean_object* v_bi_877_){
_start:
{
uint8_t v_bi_boxed_878_; lean_object* v_res_879_; 
v_bi_boxed_878_ = lean_unbox(v_bi_877_);
v_res_879_ = lean_local_ctx_mk_local_decl(v_lctx_873_, v_fvarId_874_, v_userName_875_, v_type_876_, v_bi_boxed_878_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLetDecl(lean_object* v_lctx_880_, lean_object* v_fvarId_881_, lean_object* v_userName_882_, lean_object* v_type_883_, lean_object* v_value_884_, uint8_t v_nondep_885_, uint8_t v_kind_886_){
_start:
{
lean_object* v_decls_887_; lean_object* v_fvarIdToDecl_888_; lean_object* v_auxDeclToFullName_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_901_; 
v_decls_887_ = lean_ctor_get(v_lctx_880_, 1);
v_fvarIdToDecl_888_ = lean_ctor_get(v_lctx_880_, 0);
v_auxDeclToFullName_889_ = lean_ctor_get(v_lctx_880_, 2);
v_isSharedCheck_901_ = !lean_is_exclusive(v_lctx_880_);
if (v_isSharedCheck_901_ == 0)
{
v___x_891_ = v_lctx_880_;
v_isShared_892_ = v_isSharedCheck_901_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_auxDeclToFullName_889_);
lean_inc(v_decls_887_);
lean_inc(v_fvarIdToDecl_888_);
lean_dec(v_lctx_880_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_901_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v_size_893_; lean_object* v_decl_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_899_; 
v_size_893_ = lean_ctor_get(v_decls_887_, 2);
lean_inc(v_fvarId_881_);
lean_inc(v_size_893_);
v_decl_894_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_decl_894_, 0, v_size_893_);
lean_ctor_set(v_decl_894_, 1, v_fvarId_881_);
lean_ctor_set(v_decl_894_, 2, v_userName_882_);
lean_ctor_set(v_decl_894_, 3, v_type_883_);
lean_ctor_set(v_decl_894_, 4, v_value_884_);
lean_ctor_set_uint8(v_decl_894_, sizeof(void*)*5, v_nondep_885_);
lean_ctor_set_uint8(v_decl_894_, sizeof(void*)*5 + 1, v_kind_886_);
lean_inc_ref(v_decl_894_);
v___x_895_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_888_, v_fvarId_881_, v_decl_894_);
v___x_896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_896_, 0, v_decl_894_);
v___x_897_ = l_Lean_PersistentArray_push___redArg(v_decls_887_, v___x_896_);
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 1, v___x_897_);
lean_ctor_set(v___x_891_, 0, v___x_895_);
v___x_899_ = v___x_891_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v___x_895_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v___x_897_);
lean_ctor_set(v_reuseFailAlloc_900_, 2, v_auxDeclToFullName_889_);
v___x_899_ = v_reuseFailAlloc_900_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
return v___x_899_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLetDecl___boxed(lean_object* v_lctx_902_, lean_object* v_fvarId_903_, lean_object* v_userName_904_, lean_object* v_type_905_, lean_object* v_value_906_, lean_object* v_nondep_907_, lean_object* v_kind_908_){
_start:
{
uint8_t v_nondep_boxed_909_; uint8_t v_kind_boxed_910_; lean_object* v_res_911_; 
v_nondep_boxed_909_ = lean_unbox(v_nondep_907_);
v_kind_boxed_910_ = lean_unbox(v_kind_908_);
v_res_911_ = l_Lean_LocalContext_mkLetDecl(v_lctx_902_, v_fvarId_903_, v_userName_904_, v_type_905_, v_value_906_, v_nondep_boxed_909_, v_kind_boxed_910_);
return v_res_911_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_mk_let_decl(lean_object* v_lctx_912_, lean_object* v_fvarId_913_, lean_object* v_userName_914_, lean_object* v_type_915_, lean_object* v_value_916_, uint8_t v_nondep_917_){
_start:
{
uint8_t v___x_918_; lean_object* v___x_919_; 
v___x_918_ = 0;
v___x_919_ = l_Lean_LocalContext_mkLetDecl(v_lctx_912_, v_fvarId_913_, v_userName_914_, v_type_915_, v_value_916_, v_nondep_917_, v___x_918_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_mkLetDeclExported___boxed(lean_object* v_lctx_920_, lean_object* v_fvarId_921_, lean_object* v_userName_922_, lean_object* v_type_923_, lean_object* v_value_924_, lean_object* v_nondep_925_){
_start:
{
uint8_t v_nondep_boxed_926_; lean_object* v_res_927_; 
v_nondep_boxed_926_ = lean_unbox(v_nondep_925_);
v_res_927_ = lean_local_ctx_mk_let_decl(v_lctx_920_, v_fvarId_921_, v_userName_922_, v_type_923_, v_value_924_, v_nondep_boxed_926_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkAuxDecl(lean_object* v_lctx_928_, lean_object* v_fvarId_929_, lean_object* v_userName_930_, lean_object* v_type_931_, lean_object* v_fullName_932_){
_start:
{
lean_object* v_decls_933_; lean_object* v_fvarIdToDecl_934_; lean_object* v_auxDeclToFullName_935_; lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_950_; 
v_decls_933_ = lean_ctor_get(v_lctx_928_, 1);
v_fvarIdToDecl_934_ = lean_ctor_get(v_lctx_928_, 0);
v_auxDeclToFullName_935_ = lean_ctor_get(v_lctx_928_, 2);
v_isSharedCheck_950_ = !lean_is_exclusive(v_lctx_928_);
if (v_isSharedCheck_950_ == 0)
{
v___x_937_ = v_lctx_928_;
v_isShared_938_ = v_isSharedCheck_950_;
goto v_resetjp_936_;
}
else
{
lean_inc(v_auxDeclToFullName_935_);
lean_inc(v_decls_933_);
lean_inc(v_fvarIdToDecl_934_);
lean_dec(v_lctx_928_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_950_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v_size_939_; uint8_t v___x_940_; uint8_t v___x_941_; lean_object* v_decl_942_; lean_object* v_auxDeclToFullName_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_948_; 
v_size_939_ = lean_ctor_get(v_decls_933_, 2);
v___x_940_ = 0;
v___x_941_ = 2;
lean_inc_n(v_fvarId_929_, 2);
lean_inc(v_size_939_);
v_decl_942_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_decl_942_, 0, v_size_939_);
lean_ctor_set(v_decl_942_, 1, v_fvarId_929_);
lean_ctor_set(v_decl_942_, 2, v_userName_930_);
lean_ctor_set(v_decl_942_, 3, v_type_931_);
lean_ctor_set_uint8(v_decl_942_, sizeof(void*)*4, v___x_940_);
lean_ctor_set_uint8(v_decl_942_, sizeof(void*)*4 + 1, v___x_941_);
v_auxDeclToFullName_943_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_929_, v_fullName_932_, v_auxDeclToFullName_935_);
lean_inc_ref(v_decl_942_);
v___x_944_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_934_, v_fvarId_929_, v_decl_942_);
v___x_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_945_, 0, v_decl_942_);
v___x_946_ = l_Lean_PersistentArray_push___redArg(v_decls_933_, v___x_945_);
if (v_isShared_938_ == 0)
{
lean_ctor_set(v___x_937_, 2, v_auxDeclToFullName_943_);
lean_ctor_set(v___x_937_, 1, v___x_946_);
lean_ctor_set(v___x_937_, 0, v___x_944_);
v___x_948_ = v___x_937_;
goto v_reusejp_947_;
}
else
{
lean_object* v_reuseFailAlloc_949_; 
v_reuseFailAlloc_949_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_949_, 0, v___x_944_);
lean_ctor_set(v_reuseFailAlloc_949_, 1, v___x_946_);
lean_ctor_set(v_reuseFailAlloc_949_, 2, v_auxDeclToFullName_943_);
v___x_948_ = v_reuseFailAlloc_949_;
goto v_reusejp_947_;
}
v_reusejp_947_:
{
return v___x_948_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_addDecl(lean_object* v_lctx_951_, lean_object* v_newDecl_952_){
_start:
{
lean_object* v_decls_953_; lean_object* v_fvarIdToDecl_954_; lean_object* v_auxDeclToFullName_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_970_; 
v_decls_953_ = lean_ctor_get(v_lctx_951_, 1);
v_fvarIdToDecl_954_ = lean_ctor_get(v_lctx_951_, 0);
v_auxDeclToFullName_955_ = lean_ctor_get(v_lctx_951_, 2);
v_isSharedCheck_970_ = !lean_is_exclusive(v_lctx_951_);
if (v_isSharedCheck_970_ == 0)
{
v___x_957_ = v_lctx_951_;
v_isShared_958_ = v_isSharedCheck_970_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_auxDeclToFullName_955_);
lean_inc(v_decls_953_);
lean_inc(v_fvarIdToDecl_954_);
lean_dec(v_lctx_951_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_970_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v_size_959_; lean_object* v_newDecl_960_; lean_object* v___y_962_; lean_object* v_fvarId_969_; 
v_size_959_ = lean_ctor_get(v_decls_953_, 2);
lean_inc(v_size_959_);
v_newDecl_960_ = l_Lean_LocalDecl_setIndex(v_newDecl_952_, v_size_959_);
v_fvarId_969_ = lean_ctor_get(v_newDecl_960_, 1);
lean_inc(v_fvarId_969_);
v___y_962_ = v_fvarId_969_;
goto v___jp_961_;
v___jp_961_:
{
lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_967_; 
lean_inc_ref(v_newDecl_960_);
v___x_963_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_954_, v___y_962_, v_newDecl_960_);
v___x_964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_964_, 0, v_newDecl_960_);
v___x_965_ = l_Lean_PersistentArray_push___redArg(v_decls_953_, v___x_964_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 1, v___x_965_);
lean_ctor_set(v___x_957_, 0, v___x_963_);
v___x_967_ = v___x_957_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v___x_963_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_968_, 2, v_auxDeclToFullName_955_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
return v___x_967_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_971_, lean_object* v_vals_972_, lean_object* v_k_973_, lean_object* v_miss_974_, size_t v_i_975_){
_start:
{
size_t v___x_976_; uint8_t v___x_977_; 
v___x_976_ = lean_array_size(v_keys_971_);
v___x_977_ = lean_usize_dec_lt(v_i_975_, v___x_976_);
if (v___x_977_ == 0)
{
lean_inc(v_miss_974_);
return v_miss_974_;
}
else
{
lean_object* v_key_978_; uint8_t v___x_979_; 
v_key_978_ = lean_array_uget_borrowed(v_keys_971_, v_i_975_);
v___x_979_ = l_Lean_instBEqFVarId_beq(v_k_973_, v_key_978_);
if (v___x_979_ == 0)
{
size_t v___x_980_; size_t v___x_981_; 
v___x_980_ = ((size_t)1ULL);
v___x_981_ = lean_usize_add(v_i_975_, v___x_980_);
v_i_975_ = v___x_981_;
goto _start;
}
else
{
lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_983_ = lean_array_uget_borrowed(v_vals_972_, v_i_975_);
lean_inc(v___x_983_);
v___x_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_984_, 0, v___x_983_);
return v___x_984_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_985_, lean_object* v_vals_986_, lean_object* v_k_987_, lean_object* v_miss_988_, lean_object* v_i_989_){
_start:
{
size_t v_i_boxed_990_; lean_object* v_res_991_; 
v_i_boxed_990_ = lean_unbox_usize(v_i_989_);
lean_dec(v_i_989_);
v_res_991_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_985_, v_vals_986_, v_k_987_, v_miss_988_, v_i_boxed_990_);
lean_dec(v_miss_988_);
lean_dec(v_k_987_);
lean_dec_ref(v_vals_986_);
lean_dec_ref(v_keys_985_);
return v_res_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_992_, size_t v_x_993_, lean_object* v_x_994_){
_start:
{
if (lean_ptr_tag(v_x_992_) == 0)
{
lean_object* v_es_995_; lean_object* v___x_996_; size_t v___x_997_; size_t v___x_998_; lean_object* v_j_999_; lean_object* v___x_1000_; 
v_es_995_ = lean_ctor_get(v_x_992_, 0);
v___x_996_ = lean_box(2);
v___x_997_ = ((size_t)31ULL);
v___x_998_ = lean_usize_land(v_x_993_, v___x_997_);
v_j_999_ = lean_usize_to_nat(v___x_998_);
v___x_1000_ = lean_array_get_borrowed(v___x_996_, v_es_995_, v_j_999_);
lean_dec(v_j_999_);
switch(lean_obj_tag(v___x_1000_))
{
case 0:
{
lean_object* v_key_1001_; lean_object* v_val_1002_; uint8_t v___x_1003_; 
v_key_1001_ = lean_ctor_get(v___x_1000_, 0);
v_val_1002_ = lean_ctor_get(v___x_1000_, 1);
v___x_1003_ = l_Lean_instBEqFVarId_beq(v_x_994_, v_key_1001_);
if (v___x_1003_ == 0)
{
lean_object* v___x_1004_; 
v___x_1004_ = lean_box(0);
return v___x_1004_;
}
else
{
lean_object* v___x_1005_; 
lean_inc(v_val_1002_);
v___x_1005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1005_, 0, v_val_1002_);
return v___x_1005_;
}
}
case 1:
{
lean_object* v_node_1006_; size_t v___x_1007_; size_t v___x_1008_; 
v_node_1006_ = lean_ctor_get(v___x_1000_, 0);
v___x_1007_ = ((size_t)5ULL);
v___x_1008_ = lean_usize_shift_right(v_x_993_, v___x_1007_);
v_x_992_ = v_node_1006_;
v_x_993_ = v___x_1008_;
goto _start;
}
case 2:
{
lean_object* v___x_1010_; 
v___x_1010_ = lean_box(0);
return v___x_1010_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1011_; lean_object* v_vs_1012_; lean_object* v___x_1013_; size_t v_i_1014_; lean_object* v___x_1015_; 
v_ks_1011_ = lean_ctor_get(v_x_992_, 0);
v_vs_1012_ = lean_ctor_get(v_x_992_, 1);
v___x_1013_ = lean_box(0);
v_i_1014_ = ((size_t)0ULL);
v___x_1015_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1011_, v_vs_1012_, v_x_994_, v___x_1013_, v_i_1014_);
return v___x_1015_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1016_, lean_object* v_x_1017_, lean_object* v_x_1018_){
_start:
{
size_t v_x_154__boxed_1019_; lean_object* v_res_1020_; 
v_x_154__boxed_1019_ = lean_unbox_usize(v_x_1017_);
lean_dec(v_x_1017_);
v_res_1020_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1016_, v_x_154__boxed_1019_, v_x_1018_);
lean_dec(v_x_1018_);
lean_dec_ref(v_x_1016_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(lean_object* v_x_1021_, lean_object* v_x_1022_){
_start:
{
uint64_t v___x_1023_; size_t v___x_1024_; lean_object* v___x_1025_; 
v___x_1023_ = l_Lean_instHashableFVarId_hash(v_x_1022_);
v___x_1024_ = lean_uint64_to_usize(v___x_1023_);
v___x_1025_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1021_, v___x_1024_, v_x_1022_);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg___boxed(lean_object* v_x_1026_, lean_object* v_x_1027_){
_start:
{
lean_object* v_res_1028_; 
v_res_1028_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_x_1026_, v_x_1027_);
lean_dec(v_x_1027_);
lean_dec_ref(v_x_1026_);
return v_res_1028_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_find(lean_object* v_lctx_1029_, lean_object* v_fvarId_1030_){
_start:
{
lean_object* v_fvarIdToDecl_1031_; lean_object* v___x_1032_; 
v_fvarIdToDecl_1031_ = lean_ctor_get(v_lctx_1029_, 0);
v___x_1032_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_1031_, v_fvarId_1030_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_find_x3f___boxed(lean_object* v_lctx_1033_, lean_object* v_fvarId_1034_){
_start:
{
lean_object* v_res_1035_; 
v_res_1035_ = lean_local_ctx_find(v_lctx_1033_, v_fvarId_1034_);
lean_dec(v_fvarId_1034_);
lean_dec_ref(v_lctx_1033_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0(lean_object* v_00_u03b2_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_){
_start:
{
lean_object* v___x_1039_; 
v___x_1039_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_x_1037_, v_x_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_1040_, lean_object* v_x_1041_, lean_object* v_x_1042_){
_start:
{
lean_object* v_res_1043_; 
v_res_1043_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0(v_00_u03b2_1040_, v_x_1041_, v_x_1042_);
lean_dec(v_x_1042_);
lean_dec_ref(v_x_1041_);
return v_res_1043_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1044_, lean_object* v_x_1045_, size_t v_x_1046_, lean_object* v_x_1047_){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1045_, v_x_1046_, v_x_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1049_, lean_object* v_x_1050_, lean_object* v_x_1051_, lean_object* v_x_1052_){
_start:
{
size_t v_x_223__boxed_1053_; lean_object* v_res_1054_; 
v_x_223__boxed_1053_ = lean_unbox_usize(v_x_1051_);
lean_dec(v_x_1051_);
v_res_1054_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0(v_00_u03b2_1049_, v_x_1050_, v_x_223__boxed_1053_, v_x_1052_);
lean_dec(v_x_1052_);
lean_dec_ref(v_x_1050_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1055_, lean_object* v_keys_1056_, lean_object* v_vals_1057_, lean_object* v_heq_1058_, lean_object* v_k_1059_, lean_object* v_miss_1060_, size_t v_i_1061_){
_start:
{
lean_object* v___x_1062_; 
v___x_1062_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1056_, v_vals_1057_, v_k_1059_, v_miss_1060_, v_i_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1063_, lean_object* v_keys_1064_, lean_object* v_vals_1065_, lean_object* v_heq_1066_, lean_object* v_k_1067_, lean_object* v_miss_1068_, lean_object* v_i_1069_){
_start:
{
size_t v_i_boxed_1070_; lean_object* v_res_1071_; 
v_i_boxed_1070_ = lean_unbox_usize(v_i_1069_);
lean_dec(v_i_1069_);
v_res_1071_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1063_, v_keys_1064_, v_vals_1065_, v_heq_1066_, v_k_1067_, v_miss_1068_, v_i_boxed_1070_);
lean_dec(v_miss_1068_);
lean_dec(v_k_1067_);
lean_dec_ref(v_vals_1065_);
lean_dec_ref(v_keys_1064_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFVar_x3f(lean_object* v_lctx_1072_, lean_object* v_e_1073_){
_start:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; 
v___x_1074_ = l_Lean_Expr_fvarId_x21(v_e_1073_);
v___x_1075_ = lean_local_ctx_find(v_lctx_1072_, v___x_1074_);
lean_dec(v___x_1074_);
return v___x_1075_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFVar_x3f___boxed(lean_object* v_lctx_1076_, lean_object* v_e_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_1076_, v_e_1077_);
lean_dec_ref(v_e_1077_);
lean_dec_ref(v_lctx_1076_);
return v_res_1078_;
}
}
static lean_object* _init_l_Lean_LocalContext_get_x21___closed__2(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1081_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__1));
v___x_1082_ = lean_unsigned_to_nat(14u);
v___x_1083_ = lean_unsigned_to_nat(357u);
v___x_1084_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__0));
v___x_1085_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_1086_ = l_mkPanicMessageWithDecl(v___x_1085_, v___x_1084_, v___x_1083_, v___x_1082_, v___x_1081_);
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_get_x21(lean_object* v_lctx_1087_, lean_object* v_fvarId_1088_){
_start:
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_local_ctx_find(v_lctx_1087_, v_fvarId_1088_);
if (!lean_is_scalar(v___x_1089_))
{
lean_object* v_val_1092_; 
v_val_1092_ = lean_ctor_get(v___x_1089_, 0);
lean_inc(v_val_1092_);
lean_dec_ref_known(v___x_1089_, 1);
return v_val_1092_;
}
else
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1090_ = lean_obj_once(&l_Lean_LocalContext_get_x21___closed__2, &l_Lean_LocalContext_get_x21___closed__2_once, _init_l_Lean_LocalContext_get_x21___closed__2);
v___x_1091_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_1090_);
return v___x_1091_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_get_x21___boxed(lean_object* v_lctx_1093_, lean_object* v_fvarId_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l_Lean_LocalContext_get_x21(v_lctx_1093_, v_fvarId_1094_);
lean_dec(v_fvarId_1094_);
lean_dec_ref(v_lctx_1093_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVar_x21(lean_object* v_lctx_1096_, lean_object* v_e_1097_){
_start:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1098_ = l_Lean_Expr_fvarId_x21(v_e_1097_);
v___x_1099_ = l_Lean_LocalContext_get_x21(v_lctx_1096_, v___x_1098_);
lean_dec(v___x_1098_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVar_x21___boxed(lean_object* v_lctx_1100_, lean_object* v_e_1101_){
_start:
{
lean_object* v_res_1102_; 
v_res_1102_ = l_Lean_LocalContext_getFVar_x21(v_lctx_1100_, v_e_1101_);
lean_dec_ref(v_e_1101_);
lean_dec_ref(v_lctx_1100_);
return v_res_1102_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1103_, lean_object* v_k_1104_, uint8_t v_miss_1105_, size_t v_i_1106_){
_start:
{
size_t v___x_1107_; uint8_t v___x_1108_; 
v___x_1107_ = lean_array_size(v_keys_1103_);
v___x_1108_ = lean_usize_dec_lt(v_i_1106_, v___x_1107_);
if (v___x_1108_ == 0)
{
return v_miss_1105_;
}
else
{
lean_object* v_key_1109_; uint8_t v___x_1110_; 
v_key_1109_ = lean_array_uget_borrowed(v_keys_1103_, v_i_1106_);
v___x_1110_ = l_Lean_instBEqFVarId_beq(v_k_1104_, v_key_1109_);
if (v___x_1110_ == 0)
{
size_t v___x_1111_; size_t v___x_1112_; 
v___x_1111_ = ((size_t)1ULL);
v___x_1112_ = lean_usize_add(v_i_1106_, v___x_1111_);
v_i_1106_ = v___x_1112_;
goto _start;
}
else
{
return v___x_1110_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1114_, lean_object* v_k_1115_, lean_object* v_miss_1116_, lean_object* v_i_1117_){
_start:
{
uint8_t v_miss_boxed_1118_; size_t v_i_boxed_1119_; uint8_t v_res_1120_; lean_object* v_r_1121_; 
v_miss_boxed_1118_ = lean_unbox(v_miss_1116_);
v_i_boxed_1119_ = lean_unbox_usize(v_i_1117_);
lean_dec(v_i_1117_);
v_res_1120_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_keys_1114_, v_k_1115_, v_miss_boxed_1118_, v_i_boxed_1119_);
lean_dec(v_k_1115_);
lean_dec_ref(v_keys_1114_);
v_r_1121_ = lean_box(v_res_1120_);
return v_r_1121_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(lean_object* v_x_1122_, size_t v_x_1123_, lean_object* v_x_1124_){
_start:
{
if (lean_ptr_tag(v_x_1122_) == 0)
{
lean_object* v_es_1125_; lean_object* v___x_1126_; size_t v___x_1127_; size_t v___x_1128_; lean_object* v_j_1129_; lean_object* v___x_1130_; 
v_es_1125_ = lean_ctor_get(v_x_1122_, 0);
v___x_1126_ = lean_box(2);
v___x_1127_ = ((size_t)31ULL);
v___x_1128_ = lean_usize_land(v_x_1123_, v___x_1127_);
v_j_1129_ = lean_usize_to_nat(v___x_1128_);
v___x_1130_ = lean_array_get_borrowed(v___x_1126_, v_es_1125_, v_j_1129_);
lean_dec(v_j_1129_);
switch(lean_obj_tag(v___x_1130_))
{
case 0:
{
lean_object* v_key_1131_; uint8_t v___x_1132_; 
v_key_1131_ = lean_ctor_get(v___x_1130_, 0);
v___x_1132_ = l_Lean_instBEqFVarId_beq(v_x_1124_, v_key_1131_);
return v___x_1132_;
}
case 1:
{
lean_object* v_node_1133_; size_t v___x_1134_; size_t v___x_1135_; 
v_node_1133_ = lean_ctor_get(v___x_1130_, 0);
v___x_1134_ = ((size_t)5ULL);
v___x_1135_ = lean_usize_shift_right(v_x_1123_, v___x_1134_);
v_x_1122_ = v_node_1133_;
v_x_1123_ = v___x_1135_;
goto _start;
}
case 2:
{
uint8_t v___x_1137_; 
v___x_1137_ = 0;
return v___x_1137_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1138_; uint8_t v___x_1139_; size_t v_i_1140_; uint8_t v___x_1141_; 
v_ks_1138_ = lean_ctor_get(v_x_1122_, 0);
v___x_1139_ = 0;
v_i_1140_ = ((size_t)0ULL);
v___x_1141_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_ks_1138_, v_x_1124_, v___x_1139_, v_i_1140_);
return v___x_1141_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg___boxed(lean_object* v_x_1142_, lean_object* v_x_1143_, lean_object* v_x_1144_){
_start:
{
size_t v_x_149__boxed_1145_; uint8_t v_res_1146_; lean_object* v_r_1147_; 
v_x_149__boxed_1145_ = lean_unbox_usize(v_x_1143_);
lean_dec(v_x_1143_);
v_res_1146_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1142_, v_x_149__boxed_1145_, v_x_1144_);
lean_dec(v_x_1144_);
lean_dec_ref(v_x_1142_);
v_r_1147_ = lean_box(v_res_1146_);
return v_r_1147_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(lean_object* v_x_1148_, lean_object* v_x_1149_){
_start:
{
uint64_t v___x_1150_; size_t v___x_1151_; uint8_t v___x_1152_; 
v___x_1150_ = l_Lean_instHashableFVarId_hash(v_x_1149_);
v___x_1151_ = lean_uint64_to_usize(v___x_1150_);
v___x_1152_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1148_, v___x_1151_, v_x_1149_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg___boxed(lean_object* v_x_1153_, lean_object* v_x_1154_){
_start:
{
uint8_t v_res_1155_; lean_object* v_r_1156_; 
v_res_1155_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_x_1153_, v_x_1154_);
lean_dec(v_x_1154_);
lean_dec_ref(v_x_1153_);
v_r_1156_ = lean_box(v_res_1155_);
return v_r_1156_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_contains(lean_object* v_lctx_1157_, lean_object* v_fvarId_1158_){
_start:
{
lean_object* v_fvarIdToDecl_1159_; uint8_t v___x_1160_; 
v_fvarIdToDecl_1159_ = lean_ctor_get(v_lctx_1157_, 0);
v___x_1160_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_fvarIdToDecl_1159_, v_fvarId_1158_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_contains___boxed(lean_object* v_lctx_1161_, lean_object* v_fvarId_1162_){
_start:
{
uint8_t v_res_1163_; lean_object* v_r_1164_; 
v_res_1163_ = l_Lean_LocalContext_contains(v_lctx_1161_, v_fvarId_1162_);
lean_dec(v_fvarId_1162_);
lean_dec_ref(v_lctx_1161_);
v_r_1164_ = lean_box(v_res_1163_);
return v_r_1164_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0(lean_object* v_00_u03b2_1165_, lean_object* v_x_1166_, lean_object* v_x_1167_){
_start:
{
uint8_t v___x_1168_; 
v___x_1168_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_x_1166_, v_x_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___boxed(lean_object* v_00_u03b2_1169_, lean_object* v_x_1170_, lean_object* v_x_1171_){
_start:
{
uint8_t v_res_1172_; lean_object* v_r_1173_; 
v_res_1172_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0(v_00_u03b2_1169_, v_x_1170_, v_x_1171_);
lean_dec(v_x_1171_);
lean_dec_ref(v_x_1170_);
v_r_1173_ = lean_box(v_res_1172_);
return v_r_1173_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0(lean_object* v_00_u03b2_1174_, lean_object* v_x_1175_, size_t v_x_1176_, lean_object* v_x_1177_){
_start:
{
uint8_t v___x_1178_; 
v___x_1178_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1175_, v_x_1176_, v_x_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1179_, lean_object* v_x_1180_, lean_object* v_x_1181_, lean_object* v_x_1182_){
_start:
{
size_t v_x_212__boxed_1183_; uint8_t v_res_1184_; lean_object* v_r_1185_; 
v_x_212__boxed_1183_ = lean_unbox_usize(v_x_1181_);
lean_dec(v_x_1181_);
v_res_1184_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0(v_00_u03b2_1179_, v_x_1180_, v_x_212__boxed_1183_, v_x_1182_);
lean_dec(v_x_1182_);
lean_dec_ref(v_x_1180_);
v_r_1185_ = lean_box(v_res_1184_);
return v_r_1185_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1186_, lean_object* v_keys_1187_, lean_object* v_vals_1188_, lean_object* v_heq_1189_, lean_object* v_k_1190_, uint8_t v_miss_1191_, size_t v_i_1192_){
_start:
{
uint8_t v___x_1193_; 
v___x_1193_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_keys_1187_, v_k_1190_, v_miss_1191_, v_i_1192_);
return v___x_1193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1194_, lean_object* v_keys_1195_, lean_object* v_vals_1196_, lean_object* v_heq_1197_, lean_object* v_k_1198_, lean_object* v_miss_1199_, lean_object* v_i_1200_){
_start:
{
uint8_t v_miss_boxed_1201_; size_t v_i_boxed_1202_; uint8_t v_res_1203_; lean_object* v_r_1204_; 
v_miss_boxed_1201_ = lean_unbox(v_miss_1199_);
v_i_boxed_1202_ = lean_unbox_usize(v_i_1200_);
lean_dec(v_i_1200_);
v_res_1203_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1(v_00_u03b2_1194_, v_keys_1195_, v_vals_1196_, v_heq_1197_, v_k_1198_, v_miss_boxed_1201_, v_i_boxed_1202_);
lean_dec(v_k_1198_);
lean_dec_ref(v_vals_1196_);
lean_dec_ref(v_keys_1195_);
v_r_1204_ = lean_box(v_res_1203_);
return v_r_1204_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_containsFVar(lean_object* v_lctx_1205_, lean_object* v_e_1206_){
_start:
{
lean_object* v___x_1207_; uint8_t v___x_1208_; 
v___x_1207_ = l_Lean_Expr_fvarId_x21(v_e_1206_);
v___x_1208_ = l_Lean_LocalContext_contains(v_lctx_1205_, v___x_1207_);
lean_dec(v___x_1207_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_containsFVar___boxed(lean_object* v_lctx_1209_, lean_object* v_e_1210_){
_start:
{
uint8_t v_res_1211_; lean_object* v_r_1212_; 
v_res_1211_ = l_Lean_LocalContext_containsFVar(v_lctx_1209_, v_e_1210_);
lean_dec_ref(v_e_1210_);
lean_dec_ref(v_lctx_1209_);
v_r_1212_ = lean_box(v_res_1211_);
return v_r_1212_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(lean_object* v_as_1213_, size_t v_i_1214_, size_t v_stop_1215_, lean_object* v_b_1216_){
_start:
{
lean_object* v___y_1218_; uint8_t v___x_1222_; 
v___x_1222_ = lean_usize_dec_eq(v_i_1214_, v_stop_1215_);
if (v___x_1222_ == 0)
{
lean_object* v___x_1223_; 
v___x_1223_ = lean_array_uget_borrowed(v_as_1213_, v_i_1214_);
if (!lean_is_scalar(v___x_1223_))
{
lean_object* v_val_1224_; lean_object* v_fvarId_1225_; lean_object* v___x_1226_; 
v_val_1224_ = lean_ctor_get(v___x_1223_, 0);
v_fvarId_1225_ = lean_ctor_get(v_val_1224_, 1);
lean_inc(v_fvarId_1225_);
v___x_1226_ = lean_array_push(v_b_1216_, v_fvarId_1225_);
v___y_1218_ = v___x_1226_;
goto v___jp_1217_;
}
else
{
v___y_1218_ = v_b_1216_;
goto v___jp_1217_;
}
}
else
{
return v_b_1216_;
}
v___jp_1217_:
{
size_t v___x_1219_; size_t v___x_1220_; 
v___x_1219_ = ((size_t)1ULL);
v___x_1220_ = lean_usize_add(v_i_1214_, v___x_1219_);
v_i_1214_ = v___x_1220_;
v_b_1216_ = v___y_1218_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1___boxed(lean_object* v_as_1227_, lean_object* v_i_1228_, lean_object* v_stop_1229_, lean_object* v_b_1230_){
_start:
{
size_t v_i_boxed_1231_; size_t v_stop_boxed_1232_; lean_object* v_res_1233_; 
v_i_boxed_1231_ = lean_unbox_usize(v_i_1228_);
lean_dec(v_i_1228_);
v_stop_boxed_1232_ = lean_unbox_usize(v_stop_1229_);
lean_dec(v_stop_1229_);
v_res_1233_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_as_1227_, v_i_boxed_1231_, v_stop_boxed_1232_, v_b_1230_);
lean_dec_ref(v_as_1227_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(lean_object* v_x_1234_, lean_object* v_x_1235_){
_start:
{
if (lean_ptr_tag(v_x_1234_) == 0)
{
lean_object* v_cs_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; uint8_t v___x_1239_; 
v_cs_1236_ = lean_ctor_get(v_x_1234_, 0);
v___x_1237_ = lean_unsigned_to_nat(0u);
v___x_1238_ = lean_array_get_size(v_cs_1236_);
v___x_1239_ = lean_nat_dec_lt(v___x_1237_, v___x_1238_);
if (v___x_1239_ == 0)
{
return v_x_1235_;
}
else
{
size_t v___x_1240_; size_t v___x_1241_; lean_object* v___x_1242_; 
v___x_1240_ = ((size_t)0ULL);
v___x_1241_ = lean_usize_of_nat(v___x_1238_);
v___x_1242_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_cs_1236_, v___x_1240_, v___x_1241_, v_x_1235_);
return v___x_1242_;
}
}
else
{
lean_object* v_vs_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; uint8_t v___x_1246_; 
v_vs_1243_ = lean_ctor_get(v_x_1234_, 0);
v___x_1244_ = lean_unsigned_to_nat(0u);
v___x_1245_ = lean_array_get_size(v_vs_1243_);
v___x_1246_ = lean_nat_dec_lt(v___x_1244_, v___x_1245_);
if (v___x_1246_ == 0)
{
return v_x_1235_;
}
else
{
size_t v___x_1247_; size_t v___x_1248_; lean_object* v___x_1249_; 
v___x_1247_ = ((size_t)0ULL);
v___x_1248_ = lean_usize_of_nat(v___x_1245_);
v___x_1249_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_vs_1243_, v___x_1247_, v___x_1248_, v_x_1235_);
return v___x_1249_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(lean_object* v_as_1250_, size_t v_i_1251_, size_t v_stop_1252_, lean_object* v_b_1253_){
_start:
{
uint8_t v___x_1254_; 
v___x_1254_ = lean_usize_dec_eq(v_i_1251_, v_stop_1252_);
if (v___x_1254_ == 0)
{
lean_object* v___x_1255_; lean_object* v___x_1256_; size_t v___x_1257_; size_t v___x_1258_; 
v___x_1255_ = lean_array_uget_borrowed(v_as_1250_, v_i_1251_);
v___x_1256_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v___x_1255_, v_b_1253_);
v___x_1257_ = ((size_t)1ULL);
v___x_1258_ = lean_usize_add(v_i_1251_, v___x_1257_);
v_i_1251_ = v___x_1258_;
v_b_1253_ = v___x_1256_;
goto _start;
}
else
{
return v_b_1253_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1___boxed(lean_object* v_as_1260_, lean_object* v_i_1261_, lean_object* v_stop_1262_, lean_object* v_b_1263_){
_start:
{
size_t v_i_boxed_1264_; size_t v_stop_boxed_1265_; lean_object* v_res_1266_; 
v_i_boxed_1264_ = lean_unbox_usize(v_i_1261_);
lean_dec(v_i_1261_);
v_stop_boxed_1265_ = lean_unbox_usize(v_stop_1262_);
lean_dec(v_stop_1262_);
v_res_1266_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_as_1260_, v_i_boxed_1264_, v_stop_boxed_1265_, v_b_1263_);
lean_dec_ref(v_as_1260_);
return v_res_1266_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2___boxed(lean_object* v_x_1267_, lean_object* v_x_1268_){
_start:
{
lean_object* v_res_1269_; 
v_res_1269_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v_x_1267_, v_x_1268_);
lean_dec_ref(v_x_1267_);
return v_res_1269_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(lean_object* v_x_1271_, size_t v_x_1272_, size_t v_x_1273_, lean_object* v_x_1274_){
_start:
{
if (lean_ptr_tag(v_x_1271_) == 0)
{
lean_object* v_cs_1275_; lean_object* v___x_1276_; size_t v___x_1277_; lean_object* v_j_1278_; lean_object* v___x_1279_; size_t v___x_1280_; size_t v___x_1281_; size_t v___x_1282_; size_t v___x_1283_; size_t v___x_1284_; size_t v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; uint8_t v___x_1290_; 
v_cs_1275_ = lean_ctor_get(v_x_1271_, 0);
v___x_1276_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_1277_ = lean_usize_shift_right(v_x_1272_, v_x_1273_);
v_j_1278_ = lean_usize_to_nat(v___x_1277_);
v___x_1279_ = lean_array_get_borrowed(v___x_1276_, v_cs_1275_, v_j_1278_);
v___x_1280_ = ((size_t)1ULL);
v___x_1281_ = lean_usize_shift_left(v___x_1280_, v_x_1273_);
v___x_1282_ = lean_usize_sub(v___x_1281_, v___x_1280_);
v___x_1283_ = lean_usize_land(v_x_1272_, v___x_1282_);
v___x_1284_ = ((size_t)5ULL);
v___x_1285_ = lean_usize_sub(v_x_1273_, v___x_1284_);
v___x_1286_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v___x_1279_, v___x_1283_, v___x_1285_, v_x_1274_);
v___x_1287_ = lean_unsigned_to_nat(1u);
v___x_1288_ = lean_nat_add(v_j_1278_, v___x_1287_);
lean_dec(v_j_1278_);
v___x_1289_ = lean_array_get_size(v_cs_1275_);
v___x_1290_ = lean_nat_dec_lt(v___x_1288_, v___x_1289_);
if (v___x_1290_ == 0)
{
lean_dec(v___x_1288_);
return v___x_1286_;
}
else
{
size_t v___x_1291_; size_t v___x_1292_; lean_object* v___x_1293_; 
v___x_1291_ = lean_usize_of_nat(v___x_1288_);
lean_dec(v___x_1288_);
v___x_1292_ = lean_usize_of_nat(v___x_1289_);
v___x_1293_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_cs_1275_, v___x_1291_, v___x_1292_, v___x_1286_);
return v___x_1293_;
}
}
else
{
lean_object* v_vs_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; uint8_t v___x_1297_; 
v_vs_1294_ = lean_ctor_get(v_x_1271_, 0);
v___x_1295_ = lean_usize_to_nat(v_x_1272_);
v___x_1296_ = lean_array_get_size(v_vs_1294_);
v___x_1297_ = lean_nat_dec_lt(v___x_1295_, v___x_1296_);
if (v___x_1297_ == 0)
{
lean_dec(v___x_1295_);
return v_x_1274_;
}
else
{
size_t v___x_1298_; size_t v___x_1299_; lean_object* v___x_1300_; 
v___x_1298_ = lean_usize_of_nat(v___x_1295_);
lean_dec(v___x_1295_);
v___x_1299_ = lean_usize_of_nat(v___x_1296_);
v___x_1300_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_vs_1294_, v___x_1298_, v___x_1299_, v_x_1274_);
return v___x_1300_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___boxed(lean_object* v_x_1301_, lean_object* v_x_1302_, lean_object* v_x_1303_, lean_object* v_x_1304_){
_start:
{
size_t v_x_817__boxed_1305_; size_t v_x_818__boxed_1306_; lean_object* v_res_1307_; 
v_x_817__boxed_1305_ = lean_unbox_usize(v_x_1302_);
lean_dec(v_x_1302_);
v_x_818__boxed_1306_ = lean_unbox_usize(v_x_1303_);
lean_dec(v_x_1303_);
v_res_1307_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v_x_1301_, v_x_817__boxed_1305_, v_x_818__boxed_1306_, v_x_1304_);
lean_dec_ref(v_x_1301_);
return v_res_1307_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(lean_object* v_t_1308_, lean_object* v_init_1309_, lean_object* v_start_1310_){
_start:
{
lean_object* v___x_1311_; uint8_t v___x_1312_; 
v___x_1311_ = lean_unsigned_to_nat(0u);
v___x_1312_ = lean_nat_dec_eq(v_start_1310_, v___x_1311_);
if (v___x_1312_ == 0)
{
lean_object* v_root_1313_; lean_object* v_tail_1314_; size_t v_shift_1315_; lean_object* v_tailOff_1316_; uint8_t v___x_1317_; 
v_root_1313_ = lean_ctor_get(v_t_1308_, 0);
v_tail_1314_ = lean_ctor_get(v_t_1308_, 1);
v_shift_1315_ = lean_ctor_get_usize(v_t_1308_, 4);
v_tailOff_1316_ = lean_ctor_get(v_t_1308_, 3);
v___x_1317_ = lean_nat_dec_le(v_tailOff_1316_, v_start_1310_);
if (v___x_1317_ == 0)
{
size_t v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v___x_1321_; 
v___x_1318_ = lean_usize_of_nat(v_start_1310_);
v___x_1319_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v_root_1313_, v___x_1318_, v_shift_1315_, v_init_1309_);
v___x_1320_ = lean_array_get_size(v_tail_1314_);
v___x_1321_ = lean_nat_dec_lt(v___x_1311_, v___x_1320_);
if (v___x_1321_ == 0)
{
return v___x_1319_;
}
else
{
size_t v___x_1322_; size_t v___x_1323_; lean_object* v___x_1324_; 
v___x_1322_ = ((size_t)0ULL);
v___x_1323_ = lean_usize_of_nat(v___x_1320_);
v___x_1324_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1314_, v___x_1322_, v___x_1323_, v___x_1319_);
return v___x_1324_;
}
}
else
{
lean_object* v___x_1325_; lean_object* v___x_1326_; uint8_t v___x_1327_; 
v___x_1325_ = lean_nat_sub(v_start_1310_, v_tailOff_1316_);
v___x_1326_ = lean_array_get_size(v_tail_1314_);
v___x_1327_ = lean_nat_dec_lt(v___x_1325_, v___x_1326_);
if (v___x_1327_ == 0)
{
lean_dec(v___x_1325_);
return v_init_1309_;
}
else
{
size_t v___x_1328_; size_t v___x_1329_; lean_object* v___x_1330_; 
v___x_1328_ = lean_usize_of_nat(v___x_1325_);
lean_dec(v___x_1325_);
v___x_1329_ = lean_usize_of_nat(v___x_1326_);
v___x_1330_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1314_, v___x_1328_, v___x_1329_, v_init_1309_);
return v___x_1330_;
}
}
}
else
{
lean_object* v_root_1331_; lean_object* v_tail_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; 
v_root_1331_ = lean_ctor_get(v_t_1308_, 0);
v_tail_1332_ = lean_ctor_get(v_t_1308_, 1);
v___x_1333_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v_root_1331_, v_init_1309_);
v___x_1334_ = lean_array_get_size(v_tail_1332_);
v___x_1335_ = lean_nat_dec_lt(v___x_1311_, v___x_1334_);
if (v___x_1335_ == 0)
{
return v___x_1333_;
}
else
{
size_t v___x_1336_; size_t v___x_1337_; lean_object* v___x_1338_; 
v___x_1336_ = ((size_t)0ULL);
v___x_1337_ = lean_usize_of_nat(v___x_1334_);
v___x_1338_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1332_, v___x_1336_, v___x_1337_, v___x_1333_);
return v___x_1338_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0___boxed(lean_object* v_t_1339_, lean_object* v_init_1340_, lean_object* v_start_1341_){
_start:
{
lean_object* v_res_1342_; 
v_res_1342_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(v_t_1339_, v_init_1340_, v_start_1341_);
lean_dec(v_start_1341_);
lean_dec_ref(v_t_1339_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVarIds(lean_object* v_lctx_1345_){
_start:
{
lean_object* v_decls_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; 
v_decls_1346_ = lean_ctor_get(v_lctx_1345_, 1);
v___x_1347_ = lean_unsigned_to_nat(0u);
v___x_1348_ = ((lean_object*)(l_Lean_LocalContext_getFVarIds___closed__0));
v___x_1349_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(v_decls_1346_, v___x_1348_, v___x_1347_);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVarIds___boxed(lean_object* v_lctx_1350_){
_start:
{
lean_object* v_res_1351_; 
v_res_1351_ = l_Lean_LocalContext_getFVarIds(v_lctx_1350_);
lean_dec_ref(v_lctx_1350_);
return v_res_1351_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(size_t v_sz_1352_, size_t v_i_1353_, lean_object* v_bs_1354_){
_start:
{
uint8_t v___x_1355_; 
v___x_1355_ = lean_usize_dec_lt(v_i_1353_, v_sz_1352_);
if (v___x_1355_ == 0)
{
return v_bs_1354_;
}
else
{
lean_object* v_v_1356_; lean_object* v___x_1357_; lean_object* v_bs_x27_1358_; lean_object* v___x_1359_; size_t v___x_1360_; size_t v___x_1361_; lean_object* v___x_1362_; 
v_v_1356_ = lean_array_uget(v_bs_1354_, v_i_1353_);
v___x_1357_ = lean_unsigned_to_nat(0u);
v_bs_x27_1358_ = lean_array_uset(v_bs_1354_, v_i_1353_, v___x_1357_);
v___x_1359_ = l_Lean_mkFVar(v_v_1356_);
v___x_1360_ = ((size_t)1ULL);
v___x_1361_ = lean_usize_add(v_i_1353_, v___x_1360_);
v___x_1362_ = lean_array_uset(v_bs_x27_1358_, v_i_1353_, v___x_1359_);
v_i_1353_ = v___x_1361_;
v_bs_1354_ = v___x_1362_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0___boxed(lean_object* v_sz_1364_, lean_object* v_i_1365_, lean_object* v_bs_1366_){
_start:
{
size_t v_sz_boxed_1367_; size_t v_i_boxed_1368_; lean_object* v_res_1369_; 
v_sz_boxed_1367_ = lean_unbox_usize(v_sz_1364_);
lean_dec(v_sz_1364_);
v_i_boxed_1368_ = lean_unbox_usize(v_i_1365_);
lean_dec(v_i_1365_);
v_res_1369_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(v_sz_boxed_1367_, v_i_boxed_1368_, v_bs_1366_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVars(lean_object* v_lctx_1370_){
_start:
{
lean_object* v___x_1371_; size_t v_sz_1372_; size_t v___x_1373_; lean_object* v___x_1374_; 
v___x_1371_ = l_Lean_LocalContext_getFVarIds(v_lctx_1370_);
v_sz_1372_ = lean_array_size(v___x_1371_);
v___x_1373_ = ((size_t)0ULL);
v___x_1374_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(v_sz_1372_, v___x_1373_, v___x_1371_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVars___boxed(lean_object* v_lctx_1375_){
_start:
{
lean_object* v_res_1376_; 
v_res_1376_ = l_Lean_LocalContext_getFVars(v_lctx_1375_);
lean_dec_ref(v_lctx_1375_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(lean_object* v_a_1377_){
_start:
{
lean_object* v_size_1378_; lean_object* v___x_1379_; uint8_t v___x_1380_; 
v_size_1378_ = lean_ctor_get(v_a_1377_, 2);
v___x_1379_ = lean_unsigned_to_nat(0u);
v___x_1380_ = lean_nat_dec_eq(v_size_1378_, v___x_1379_);
if (v___x_1380_ == 0)
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___x_1381_ = lean_box(0);
v___x_1382_ = lean_unsigned_to_nat(1u);
v___x_1383_ = lean_nat_sub(v_size_1378_, v___x_1382_);
v___x_1384_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1381_, v_a_1377_, v___x_1383_);
lean_dec(v___x_1383_);
if (!lean_is_scalar(v___x_1384_))
{
lean_dec_ref_known(v___x_1384_, 1);
return v_a_1377_;
}
else
{
lean_object* v___x_1385_; 
v___x_1385_ = l_Lean_PersistentArray_pop___redArg(v_a_1377_);
v_a_1377_ = v___x_1385_;
goto _start;
}
}
else
{
return v_a_1377_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(lean_object* v_k_1387_, lean_object* v_t_1388_){
_start:
{
if (!lean_is_scalar(v_t_1388_))
{
lean_object* v_k_1389_; lean_object* v_v_1390_; lean_object* v_l_1391_; lean_object* v_r_1392_; lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_2019_; 
v_k_1389_ = lean_ctor_get(v_t_1388_, 1);
v_v_1390_ = lean_ctor_get(v_t_1388_, 2);
v_l_1391_ = lean_ctor_get(v_t_1388_, 3);
v_r_1392_ = lean_ctor_get(v_t_1388_, 4);
v_isSharedCheck_2019_ = !lean_is_exclusive(v_t_1388_);
if (v_isSharedCheck_2019_ == 0)
{
lean_object* v_unused_2020_; 
v_unused_2020_ = lean_ctor_get(v_t_1388_, 0);
lean_dec(v_unused_2020_);
v___x_1394_ = v_t_1388_;
v_isShared_1395_ = v_isSharedCheck_2019_;
goto v_resetjp_1393_;
}
else
{
lean_inc(v_r_1392_);
lean_inc(v_l_1391_);
lean_inc(v_v_1390_);
lean_inc(v_k_1389_);
lean_dec(v_t_1388_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_2019_;
goto v_resetjp_1393_;
}
v_resetjp_1393_:
{
uint8_t v___x_1396_; 
v___x_1396_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1387_, v_k_1389_);
switch(v___x_1396_)
{
case 0:
{
lean_object* v_impl_1397_; lean_object* v___x_1398_; 
v_impl_1397_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_1387_, v_l_1391_);
v___x_1398_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1397_))
{
if (!lean_is_scalar(v_r_1392_))
{
lean_object* v_size_1399_; lean_object* v_size_1400_; lean_object* v_k_1401_; lean_object* v_v_1402_; lean_object* v_l_1403_; lean_object* v_r_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; uint8_t v___x_1407_; 
v_size_1399_ = lean_ctor_get(v_impl_1397_, 0);
v_size_1400_ = lean_ctor_get(v_r_1392_, 0);
v_k_1401_ = lean_ctor_get(v_r_1392_, 1);
v_v_1402_ = lean_ctor_get(v_r_1392_, 2);
v_l_1403_ = lean_ctor_get(v_r_1392_, 3);
lean_inc(v_l_1403_);
v_r_1404_ = lean_ctor_get(v_r_1392_, 4);
v___x_1405_ = lean_unsigned_to_nat(3u);
v___x_1406_ = lean_nat_mul(v___x_1405_, v_size_1399_);
v___x_1407_ = lean_nat_dec_lt(v___x_1406_, v_size_1400_);
lean_dec(v___x_1406_);
if (v___x_1407_ == 0)
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1411_; 
lean_dec(v_l_1403_);
v___x_1408_ = lean_nat_add(v___x_1398_, v_size_1399_);
v___x_1409_ = lean_nat_add(v___x_1408_, v_size_1400_);
lean_dec(v___x_1408_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 3, v_impl_1397_);
lean_ctor_set(v___x_1394_, 0, v___x_1409_);
v___x_1411_ = v___x_1394_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1412_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1412_, 3, v_impl_1397_);
lean_ctor_set(v_reuseFailAlloc_1412_, 4, v_r_1392_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
return v___x_1411_;
}
}
else
{
lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1467_; 
lean_inc(v_r_1404_);
lean_inc(v_v_1402_);
lean_inc(v_k_1401_);
lean_inc(v_size_1400_);
v_isSharedCheck_1467_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1467_ == 0)
{
lean_object* v_unused_1468_; lean_object* v_unused_1469_; lean_object* v_unused_1470_; lean_object* v_unused_1471_; lean_object* v_unused_1472_; 
v_unused_1468_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1468_);
v_unused_1469_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1469_);
v_unused_1470_ = lean_ctor_get(v_r_1392_, 2);
lean_dec(v_unused_1470_);
v_unused_1471_ = lean_ctor_get(v_r_1392_, 1);
lean_dec(v_unused_1471_);
v_unused_1472_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1472_);
v___x_1414_ = v_r_1392_;
v_isShared_1415_ = v_isSharedCheck_1467_;
goto v_resetjp_1413_;
}
else
{
lean_dec(v_r_1392_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1467_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v_size_1416_; lean_object* v_k_1417_; lean_object* v_v_1418_; lean_object* v_l_1419_; lean_object* v_r_1420_; lean_object* v_size_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; uint8_t v___x_1424_; 
v_size_1416_ = lean_ctor_get(v_l_1403_, 0);
v_k_1417_ = lean_ctor_get(v_l_1403_, 1);
v_v_1418_ = lean_ctor_get(v_l_1403_, 2);
v_l_1419_ = lean_ctor_get(v_l_1403_, 3);
v_r_1420_ = lean_ctor_get(v_l_1403_, 4);
v_size_1421_ = lean_ctor_get(v_r_1404_, 0);
v___x_1422_ = lean_unsigned_to_nat(2u);
v___x_1423_ = lean_nat_mul(v___x_1422_, v_size_1421_);
v___x_1424_ = lean_nat_dec_lt(v_size_1416_, v___x_1423_);
lean_dec(v___x_1423_);
if (v___x_1424_ == 0)
{
lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1452_; 
lean_inc(v_r_1420_);
lean_inc(v_l_1419_);
lean_inc(v_v_1418_);
lean_inc(v_k_1417_);
v_isSharedCheck_1452_ = !lean_is_exclusive(v_l_1403_);
if (v_isSharedCheck_1452_ == 0)
{
lean_object* v_unused_1453_; lean_object* v_unused_1454_; lean_object* v_unused_1455_; lean_object* v_unused_1456_; lean_object* v_unused_1457_; 
v_unused_1453_ = lean_ctor_get(v_l_1403_, 4);
lean_dec(v_unused_1453_);
v_unused_1454_ = lean_ctor_get(v_l_1403_, 3);
lean_dec(v_unused_1454_);
v_unused_1455_ = lean_ctor_get(v_l_1403_, 2);
lean_dec(v_unused_1455_);
v_unused_1456_ = lean_ctor_get(v_l_1403_, 1);
lean_dec(v_unused_1456_);
v_unused_1457_ = lean_ctor_get(v_l_1403_, 0);
lean_dec(v_unused_1457_);
v___x_1426_ = v_l_1403_;
v_isShared_1427_ = v_isSharedCheck_1452_;
goto v_resetjp_1425_;
}
else
{
lean_dec(v_l_1403_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1452_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v___y_1442_; 
v___x_1428_ = lean_nat_add(v___x_1398_, v_size_1399_);
v___x_1429_ = lean_nat_add(v___x_1428_, v_size_1400_);
lean_dec(v_size_1400_);
if (!lean_is_scalar(v_l_1419_))
{
lean_object* v_size_1450_; 
v_size_1450_ = lean_ctor_get(v_l_1419_, 0);
lean_inc(v_size_1450_);
v___y_1442_ = v_size_1450_;
goto v___jp_1441_;
}
else
{
lean_object* v___x_1451_; 
v___x_1451_ = lean_unsigned_to_nat(0u);
v___y_1442_ = v___x_1451_;
goto v___jp_1441_;
}
v___jp_1430_:
{
lean_object* v___x_1434_; lean_object* v___x_1436_; 
v___x_1434_ = lean_nat_add(v___y_1431_, v___y_1433_);
lean_dec(v___y_1433_);
lean_dec(v___y_1431_);
if (v_isShared_1427_ == 0)
{
lean_ctor_set(v___x_1426_, 4, v_r_1404_);
lean_ctor_set(v___x_1426_, 3, v_r_1420_);
lean_ctor_set(v___x_1426_, 2, v_v_1402_);
lean_ctor_set(v___x_1426_, 1, v_k_1401_);
lean_ctor_set(v___x_1426_, 0, v___x_1434_);
v___x_1436_ = v___x_1426_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1440_; 
v_reuseFailAlloc_1440_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1440_, 0, v___x_1434_);
lean_ctor_set(v_reuseFailAlloc_1440_, 1, v_k_1401_);
lean_ctor_set(v_reuseFailAlloc_1440_, 2, v_v_1402_);
lean_ctor_set(v_reuseFailAlloc_1440_, 3, v_r_1420_);
lean_ctor_set(v_reuseFailAlloc_1440_, 4, v_r_1404_);
v___x_1436_ = v_reuseFailAlloc_1440_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
lean_object* v___x_1438_; 
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 4, v___x_1436_);
lean_ctor_set(v___x_1414_, 3, v___y_1432_);
lean_ctor_set(v___x_1414_, 2, v_v_1418_);
lean_ctor_set(v___x_1414_, 1, v_k_1417_);
lean_ctor_set(v___x_1414_, 0, v___x_1429_);
v___x_1438_ = v___x_1414_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v___x_1429_);
lean_ctor_set(v_reuseFailAlloc_1439_, 1, v_k_1417_);
lean_ctor_set(v_reuseFailAlloc_1439_, 2, v_v_1418_);
lean_ctor_set(v_reuseFailAlloc_1439_, 3, v___y_1432_);
lean_ctor_set(v_reuseFailAlloc_1439_, 4, v___x_1436_);
v___x_1438_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
return v___x_1438_;
}
}
}
v___jp_1441_:
{
lean_object* v___x_1443_; lean_object* v___x_1445_; 
v___x_1443_ = lean_nat_add(v___x_1428_, v___y_1442_);
lean_dec(v___y_1442_);
lean_dec(v___x_1428_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_l_1419_);
lean_ctor_set(v___x_1394_, 3, v_impl_1397_);
lean_ctor_set(v___x_1394_, 0, v___x_1443_);
v___x_1445_ = v___x_1394_;
goto v_reusejp_1444_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v___x_1443_);
lean_ctor_set(v_reuseFailAlloc_1449_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1449_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1449_, 3, v_impl_1397_);
lean_ctor_set(v_reuseFailAlloc_1449_, 4, v_l_1419_);
v___x_1445_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1444_;
}
v_reusejp_1444_:
{
lean_object* v___x_1446_; 
v___x_1446_ = lean_nat_add(v___x_1398_, v_size_1421_);
if (!lean_is_scalar(v_r_1420_))
{
lean_object* v_size_1447_; 
v_size_1447_ = lean_ctor_get(v_r_1420_, 0);
lean_inc(v_size_1447_);
v___y_1431_ = v___x_1446_;
v___y_1432_ = v___x_1445_;
v___y_1433_ = v_size_1447_;
goto v___jp_1430_;
}
else
{
lean_object* v___x_1448_; 
v___x_1448_ = lean_unsigned_to_nat(0u);
v___y_1431_ = v___x_1446_;
v___y_1432_ = v___x_1445_;
v___y_1433_ = v___x_1448_;
goto v___jp_1430_;
}
}
}
}
}
else
{
lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1462_; 
v___x_1458_ = lean_nat_add(v___x_1398_, v_size_1399_);
v___x_1459_ = lean_nat_add(v___x_1458_, v_size_1400_);
lean_dec(v_size_1400_);
v___x_1460_ = lean_nat_add(v___x_1458_, v_size_1416_);
lean_dec(v___x_1458_);
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 4, v_l_1403_);
lean_ctor_set(v___x_1414_, 3, v_impl_1397_);
lean_ctor_set(v___x_1414_, 2, v_v_1390_);
lean_ctor_set(v___x_1414_, 1, v_k_1389_);
lean_ctor_set(v___x_1414_, 0, v___x_1460_);
v___x_1462_ = v___x_1414_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v___x_1460_);
lean_ctor_set(v_reuseFailAlloc_1466_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1466_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1466_, 3, v_impl_1397_);
lean_ctor_set(v_reuseFailAlloc_1466_, 4, v_l_1403_);
v___x_1462_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
lean_object* v___x_1464_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_r_1404_);
lean_ctor_set(v___x_1394_, 3, v___x_1462_);
lean_ctor_set(v___x_1394_, 2, v_v_1402_);
lean_ctor_set(v___x_1394_, 1, v_k_1401_);
lean_ctor_set(v___x_1394_, 0, v___x_1459_);
v___x_1464_ = v___x_1394_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v___x_1459_);
lean_ctor_set(v_reuseFailAlloc_1465_, 1, v_k_1401_);
lean_ctor_set(v_reuseFailAlloc_1465_, 2, v_v_1402_);
lean_ctor_set(v_reuseFailAlloc_1465_, 3, v___x_1462_);
lean_ctor_set(v_reuseFailAlloc_1465_, 4, v_r_1404_);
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
else
{
lean_object* v_size_1473_; lean_object* v___x_1474_; lean_object* v___x_1476_; 
v_size_1473_ = lean_ctor_get(v_impl_1397_, 0);
v___x_1474_ = lean_nat_add(v___x_1398_, v_size_1473_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 3, v_impl_1397_);
lean_ctor_set(v___x_1394_, 0, v___x_1474_);
v___x_1476_ = v___x_1394_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v___x_1474_);
lean_ctor_set(v_reuseFailAlloc_1477_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1477_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1477_, 3, v_impl_1397_);
lean_ctor_set(v_reuseFailAlloc_1477_, 4, v_r_1392_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
}
else
{
if (!lean_is_scalar(v_r_1392_))
{
lean_object* v_l_1478_; 
v_l_1478_ = lean_ctor_get(v_r_1392_, 3);
lean_inc(v_l_1478_);
if (!lean_is_scalar(v_l_1478_))
{
lean_object* v_r_1479_; 
v_r_1479_ = lean_ctor_get(v_r_1392_, 4);
lean_inc(v_r_1479_);
if (!lean_is_scalar(v_r_1479_))
{
lean_object* v_size_1480_; lean_object* v_k_1481_; lean_object* v_v_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1495_; 
v_size_1480_ = lean_ctor_get(v_r_1392_, 0);
v_k_1481_ = lean_ctor_get(v_r_1392_, 1);
v_v_1482_ = lean_ctor_get(v_r_1392_, 2);
v_isSharedCheck_1495_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1495_ == 0)
{
lean_object* v_unused_1496_; lean_object* v_unused_1497_; 
v_unused_1496_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1496_);
v_unused_1497_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1497_);
v___x_1484_ = v_r_1392_;
v_isShared_1485_ = v_isSharedCheck_1495_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_v_1482_);
lean_inc(v_k_1481_);
lean_inc(v_size_1480_);
lean_dec(v_r_1392_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1495_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v_size_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1490_; 
v_size_1486_ = lean_ctor_get(v_l_1478_, 0);
v___x_1487_ = lean_nat_add(v___x_1398_, v_size_1480_);
lean_dec(v_size_1480_);
v___x_1488_ = lean_nat_add(v___x_1398_, v_size_1486_);
if (v_isShared_1485_ == 0)
{
lean_ctor_set(v___x_1484_, 4, v_l_1478_);
lean_ctor_set(v___x_1484_, 3, v_impl_1397_);
lean_ctor_set(v___x_1484_, 2, v_v_1390_);
lean_ctor_set(v___x_1484_, 1, v_k_1389_);
lean_ctor_set(v___x_1484_, 0, v___x_1488_);
v___x_1490_ = v___x_1484_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v___x_1488_);
lean_ctor_set(v_reuseFailAlloc_1494_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1494_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1494_, 3, v_impl_1397_);
lean_ctor_set(v_reuseFailAlloc_1494_, 4, v_l_1478_);
v___x_1490_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
lean_object* v___x_1492_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_r_1479_);
lean_ctor_set(v___x_1394_, 3, v___x_1490_);
lean_ctor_set(v___x_1394_, 2, v_v_1482_);
lean_ctor_set(v___x_1394_, 1, v_k_1481_);
lean_ctor_set(v___x_1394_, 0, v___x_1487_);
v___x_1492_ = v___x_1394_;
goto v_reusejp_1491_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v___x_1487_);
lean_ctor_set(v_reuseFailAlloc_1493_, 1, v_k_1481_);
lean_ctor_set(v_reuseFailAlloc_1493_, 2, v_v_1482_);
lean_ctor_set(v_reuseFailAlloc_1493_, 3, v___x_1490_);
lean_ctor_set(v_reuseFailAlloc_1493_, 4, v_r_1479_);
v___x_1492_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1491_;
}
v_reusejp_1491_:
{
return v___x_1492_;
}
}
}
}
else
{
lean_object* v_k_1498_; lean_object* v_v_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1522_; 
v_k_1498_ = lean_ctor_get(v_r_1392_, 1);
v_v_1499_ = lean_ctor_get(v_r_1392_, 2);
v_isSharedCheck_1522_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1522_ == 0)
{
lean_object* v_unused_1523_; lean_object* v_unused_1524_; lean_object* v_unused_1525_; 
v_unused_1523_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1523_);
v_unused_1524_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1524_);
v_unused_1525_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1525_);
v___x_1501_ = v_r_1392_;
v_isShared_1502_ = v_isSharedCheck_1522_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_v_1499_);
lean_inc(v_k_1498_);
lean_dec(v_r_1392_);
v___x_1501_ = lean_box(0);
v_isShared_1502_ = v_isSharedCheck_1522_;
goto v_resetjp_1500_;
}
v_resetjp_1500_:
{
lean_object* v_k_1503_; lean_object* v_v_1504_; lean_object* v___x_1506_; uint8_t v_isShared_1507_; uint8_t v_isSharedCheck_1518_; 
v_k_1503_ = lean_ctor_get(v_l_1478_, 1);
v_v_1504_ = lean_ctor_get(v_l_1478_, 2);
v_isSharedCheck_1518_ = !lean_is_exclusive(v_l_1478_);
if (v_isSharedCheck_1518_ == 0)
{
lean_object* v_unused_1519_; lean_object* v_unused_1520_; lean_object* v_unused_1521_; 
v_unused_1519_ = lean_ctor_get(v_l_1478_, 4);
lean_dec(v_unused_1519_);
v_unused_1520_ = lean_ctor_get(v_l_1478_, 3);
lean_dec(v_unused_1520_);
v_unused_1521_ = lean_ctor_get(v_l_1478_, 0);
lean_dec(v_unused_1521_);
v___x_1506_ = v_l_1478_;
v_isShared_1507_ = v_isSharedCheck_1518_;
goto v_resetjp_1505_;
}
else
{
lean_inc(v_v_1504_);
lean_inc(v_k_1503_);
lean_dec(v_l_1478_);
v___x_1506_ = lean_box(0);
v_isShared_1507_ = v_isSharedCheck_1518_;
goto v_resetjp_1505_;
}
v_resetjp_1505_:
{
lean_object* v___x_1508_; lean_object* v___x_1510_; 
v___x_1508_ = lean_unsigned_to_nat(3u);
if (v_isShared_1507_ == 0)
{
lean_ctor_set(v___x_1506_, 4, v_r_1479_);
lean_ctor_set(v___x_1506_, 3, v_r_1479_);
lean_ctor_set(v___x_1506_, 2, v_v_1390_);
lean_ctor_set(v___x_1506_, 1, v_k_1389_);
lean_ctor_set(v___x_1506_, 0, v___x_1398_);
v___x_1510_ = v___x_1506_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1517_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1517_, 3, v_r_1479_);
lean_ctor_set(v_reuseFailAlloc_1517_, 4, v_r_1479_);
v___x_1510_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
lean_object* v___x_1512_; 
if (v_isShared_1502_ == 0)
{
lean_ctor_set(v___x_1501_, 3, v_r_1479_);
lean_ctor_set(v___x_1501_, 0, v___x_1398_);
v___x_1512_ = v___x_1501_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v_k_1498_);
lean_ctor_set(v_reuseFailAlloc_1516_, 2, v_v_1499_);
lean_ctor_set(v_reuseFailAlloc_1516_, 3, v_r_1479_);
lean_ctor_set(v_reuseFailAlloc_1516_, 4, v_r_1479_);
v___x_1512_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
lean_object* v___x_1514_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1512_);
lean_ctor_set(v___x_1394_, 3, v___x_1510_);
lean_ctor_set(v___x_1394_, 2, v_v_1504_);
lean_ctor_set(v___x_1394_, 1, v_k_1503_);
lean_ctor_set(v___x_1394_, 0, v___x_1508_);
v___x_1514_ = v___x_1394_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___x_1508_);
lean_ctor_set(v_reuseFailAlloc_1515_, 1, v_k_1503_);
lean_ctor_set(v_reuseFailAlloc_1515_, 2, v_v_1504_);
lean_ctor_set(v_reuseFailAlloc_1515_, 3, v___x_1510_);
lean_ctor_set(v_reuseFailAlloc_1515_, 4, v___x_1512_);
v___x_1514_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
return v___x_1514_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1526_; 
v_r_1526_ = lean_ctor_get(v_r_1392_, 4);
lean_inc(v_r_1526_);
if (!lean_is_scalar(v_r_1526_))
{
lean_object* v_k_1527_; lean_object* v_v_1528_; lean_object* v___x_1530_; uint8_t v_isShared_1531_; uint8_t v_isSharedCheck_1539_; 
v_k_1527_ = lean_ctor_get(v_r_1392_, 1);
v_v_1528_ = lean_ctor_get(v_r_1392_, 2);
v_isSharedCheck_1539_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1539_ == 0)
{
lean_object* v_unused_1540_; lean_object* v_unused_1541_; lean_object* v_unused_1542_; 
v_unused_1540_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1540_);
v_unused_1541_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1541_);
v_unused_1542_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1542_);
v___x_1530_ = v_r_1392_;
v_isShared_1531_ = v_isSharedCheck_1539_;
goto v_resetjp_1529_;
}
else
{
lean_inc(v_v_1528_);
lean_inc(v_k_1527_);
lean_dec(v_r_1392_);
v___x_1530_ = lean_box(0);
v_isShared_1531_ = v_isSharedCheck_1539_;
goto v_resetjp_1529_;
}
v_resetjp_1529_:
{
lean_object* v___x_1532_; lean_object* v___x_1534_; 
v___x_1532_ = lean_unsigned_to_nat(3u);
if (v_isShared_1531_ == 0)
{
lean_ctor_set(v___x_1530_, 4, v_l_1478_);
lean_ctor_set(v___x_1530_, 2, v_v_1390_);
lean_ctor_set(v___x_1530_, 1, v_k_1389_);
lean_ctor_set(v___x_1530_, 0, v___x_1398_);
v___x_1534_ = v___x_1530_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1538_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1538_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1538_, 3, v_l_1478_);
lean_ctor_set(v_reuseFailAlloc_1538_, 4, v_l_1478_);
v___x_1534_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
lean_object* v___x_1536_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_r_1526_);
lean_ctor_set(v___x_1394_, 3, v___x_1534_);
lean_ctor_set(v___x_1394_, 2, v_v_1528_);
lean_ctor_set(v___x_1394_, 1, v_k_1527_);
lean_ctor_set(v___x_1394_, 0, v___x_1532_);
v___x_1536_ = v___x_1394_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v___x_1532_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_k_1527_);
lean_ctor_set(v_reuseFailAlloc_1537_, 2, v_v_1528_);
lean_ctor_set(v_reuseFailAlloc_1537_, 3, v___x_1534_);
lean_ctor_set(v_reuseFailAlloc_1537_, 4, v_r_1526_);
v___x_1536_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
return v___x_1536_;
}
}
}
}
else
{
lean_object* v_size_1543_; lean_object* v_k_1544_; lean_object* v_v_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1556_; 
v_size_1543_ = lean_ctor_get(v_r_1392_, 0);
v_k_1544_ = lean_ctor_get(v_r_1392_, 1);
v_v_1545_ = lean_ctor_get(v_r_1392_, 2);
v_isSharedCheck_1556_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1556_ == 0)
{
lean_object* v_unused_1557_; lean_object* v_unused_1558_; 
v_unused_1557_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1557_);
v_unused_1558_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1558_);
v___x_1547_ = v_r_1392_;
v_isShared_1548_ = v_isSharedCheck_1556_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_v_1545_);
lean_inc(v_k_1544_);
lean_inc(v_size_1543_);
lean_dec(v_r_1392_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1556_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1550_; 
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 3, v_r_1526_);
v___x_1550_ = v___x_1547_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v_size_1543_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_k_1544_);
lean_ctor_set(v_reuseFailAlloc_1555_, 2, v_v_1545_);
lean_ctor_set(v_reuseFailAlloc_1555_, 3, v_r_1526_);
lean_ctor_set(v_reuseFailAlloc_1555_, 4, v_r_1526_);
v___x_1550_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
lean_object* v___x_1551_; lean_object* v___x_1553_; 
v___x_1551_ = lean_unsigned_to_nat(2u);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1550_);
lean_ctor_set(v___x_1394_, 3, v_r_1526_);
lean_ctor_set(v___x_1394_, 0, v___x_1551_);
v___x_1553_ = v___x_1394_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v___x_1551_);
lean_ctor_set(v_reuseFailAlloc_1554_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1554_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1554_, 3, v_r_1526_);
lean_ctor_set(v_reuseFailAlloc_1554_, 4, v___x_1550_);
v___x_1553_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
return v___x_1553_;
}
}
}
}
}
}
else
{
lean_object* v___x_1560_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 3, v_r_1392_);
lean_ctor_set(v___x_1394_, 0, v___x_1398_);
v___x_1560_ = v___x_1394_;
goto v_reusejp_1559_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1561_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1561_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1561_, 3, v_r_1392_);
lean_ctor_set(v_reuseFailAlloc_1561_, 4, v_r_1392_);
v___x_1560_ = v_reuseFailAlloc_1561_;
goto v_reusejp_1559_;
}
v_reusejp_1559_:
{
return v___x_1560_;
}
}
}
}
case 1:
{
lean_del_object(v___x_1394_);
lean_dec(v_v_1390_);
lean_dec(v_k_1389_);
if (!lean_is_scalar(v_l_1391_))
{
if (!lean_is_scalar(v_r_1392_))
{
lean_object* v_size_1562_; lean_object* v_k_1563_; lean_object* v_v_1564_; lean_object* v_l_1565_; lean_object* v_r_1566_; lean_object* v_size_1567_; lean_object* v_k_1568_; lean_object* v_v_1569_; lean_object* v_l_1570_; lean_object* v_r_1571_; lean_object* v___x_1572_; uint8_t v___x_1573_; 
v_size_1562_ = lean_ctor_get(v_l_1391_, 0);
v_k_1563_ = lean_ctor_get(v_l_1391_, 1);
v_v_1564_ = lean_ctor_get(v_l_1391_, 2);
v_l_1565_ = lean_ctor_get(v_l_1391_, 3);
v_r_1566_ = lean_ctor_get(v_l_1391_, 4);
lean_inc(v_r_1566_);
v_size_1567_ = lean_ctor_get(v_r_1392_, 0);
v_k_1568_ = lean_ctor_get(v_r_1392_, 1);
v_v_1569_ = lean_ctor_get(v_r_1392_, 2);
v_l_1570_ = lean_ctor_get(v_r_1392_, 3);
lean_inc(v_l_1570_);
v_r_1571_ = lean_ctor_get(v_r_1392_, 4);
v___x_1572_ = lean_unsigned_to_nat(1u);
v___x_1573_ = lean_nat_dec_lt(v_size_1562_, v_size_1567_);
if (v___x_1573_ == 0)
{
lean_object* v___x_1575_; uint8_t v_isShared_1576_; uint8_t v_isSharedCheck_1709_; 
lean_inc(v_l_1565_);
lean_inc(v_v_1564_);
lean_inc(v_k_1563_);
v_isSharedCheck_1709_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1709_ == 0)
{
lean_object* v_unused_1710_; lean_object* v_unused_1711_; lean_object* v_unused_1712_; lean_object* v_unused_1713_; lean_object* v_unused_1714_; 
v_unused_1710_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1710_);
v_unused_1711_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1711_);
v_unused_1712_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1712_);
v_unused_1713_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1713_);
v_unused_1714_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1714_);
v___x_1575_ = v_l_1391_;
v_isShared_1576_ = v_isSharedCheck_1709_;
goto v_resetjp_1574_;
}
else
{
lean_dec(v_l_1391_);
v___x_1575_ = lean_box(0);
v_isShared_1576_ = v_isSharedCheck_1709_;
goto v_resetjp_1574_;
}
v_resetjp_1574_:
{
lean_object* v___x_1577_; lean_object* v_tree_1578_; 
v___x_1577_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1563_, v_v_1564_, v_l_1565_, v_r_1566_);
v_tree_1578_ = lean_ctor_get(v___x_1577_, 2);
if (!lean_is_scalar(v_tree_1578_))
{
lean_object* v_k_1579_; lean_object* v_v_1580_; lean_object* v_size_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; uint8_t v___x_1584_; 
lean_inc_ref(v_tree_1578_);
v_k_1579_ = lean_ctor_get(v___x_1577_, 0);
lean_inc(v_k_1579_);
v_v_1580_ = lean_ctor_get(v___x_1577_, 1);
lean_inc(v_v_1580_);
lean_dec_ref(v___x_1577_);
v_size_1581_ = lean_ctor_get(v_tree_1578_, 0);
v___x_1582_ = lean_unsigned_to_nat(3u);
v___x_1583_ = lean_nat_mul(v___x_1582_, v_size_1581_);
v___x_1584_ = lean_nat_dec_lt(v___x_1583_, v_size_1567_);
lean_dec(v___x_1583_);
if (v___x_1584_ == 0)
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1588_; 
lean_dec(v_l_1570_);
v___x_1585_ = lean_nat_add(v___x_1572_, v_size_1581_);
v___x_1586_ = lean_nat_add(v___x_1585_, v_size_1567_);
lean_dec(v___x_1585_);
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 4, v_r_1392_);
lean_ctor_set(v___x_1575_, 3, v_tree_1578_);
lean_ctor_set(v___x_1575_, 2, v_v_1580_);
lean_ctor_set(v___x_1575_, 1, v_k_1579_);
lean_ctor_set(v___x_1575_, 0, v___x_1586_);
v___x_1588_ = v___x_1575_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v___x_1586_);
lean_ctor_set(v_reuseFailAlloc_1589_, 1, v_k_1579_);
lean_ctor_set(v_reuseFailAlloc_1589_, 2, v_v_1580_);
lean_ctor_set(v_reuseFailAlloc_1589_, 3, v_tree_1578_);
lean_ctor_set(v_reuseFailAlloc_1589_, 4, v_r_1392_);
v___x_1588_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
return v___x_1588_;
}
}
else
{
lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1644_; 
lean_inc(v_r_1571_);
lean_inc(v_v_1569_);
lean_inc(v_k_1568_);
lean_inc(v_size_1567_);
v_isSharedCheck_1644_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1644_ == 0)
{
lean_object* v_unused_1645_; lean_object* v_unused_1646_; lean_object* v_unused_1647_; lean_object* v_unused_1648_; lean_object* v_unused_1649_; 
v_unused_1645_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1645_);
v_unused_1646_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1646_);
v_unused_1647_ = lean_ctor_get(v_r_1392_, 2);
lean_dec(v_unused_1647_);
v_unused_1648_ = lean_ctor_get(v_r_1392_, 1);
lean_dec(v_unused_1648_);
v_unused_1649_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1649_);
v___x_1591_ = v_r_1392_;
v_isShared_1592_ = v_isSharedCheck_1644_;
goto v_resetjp_1590_;
}
else
{
lean_dec(v_r_1392_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1644_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v_size_1593_; lean_object* v_k_1594_; lean_object* v_v_1595_; lean_object* v_l_1596_; lean_object* v_r_1597_; lean_object* v_size_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; uint8_t v___x_1601_; 
v_size_1593_ = lean_ctor_get(v_l_1570_, 0);
v_k_1594_ = lean_ctor_get(v_l_1570_, 1);
v_v_1595_ = lean_ctor_get(v_l_1570_, 2);
v_l_1596_ = lean_ctor_get(v_l_1570_, 3);
v_r_1597_ = lean_ctor_get(v_l_1570_, 4);
v_size_1598_ = lean_ctor_get(v_r_1571_, 0);
v___x_1599_ = lean_unsigned_to_nat(2u);
v___x_1600_ = lean_nat_mul(v___x_1599_, v_size_1598_);
v___x_1601_ = lean_nat_dec_lt(v_size_1593_, v___x_1600_);
lean_dec(v___x_1600_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1603_; uint8_t v_isShared_1604_; uint8_t v_isSharedCheck_1629_; 
lean_inc(v_r_1597_);
lean_inc(v_l_1596_);
lean_inc(v_v_1595_);
lean_inc(v_k_1594_);
v_isSharedCheck_1629_ = !lean_is_exclusive(v_l_1570_);
if (v_isSharedCheck_1629_ == 0)
{
lean_object* v_unused_1630_; lean_object* v_unused_1631_; lean_object* v_unused_1632_; lean_object* v_unused_1633_; lean_object* v_unused_1634_; 
v_unused_1630_ = lean_ctor_get(v_l_1570_, 4);
lean_dec(v_unused_1630_);
v_unused_1631_ = lean_ctor_get(v_l_1570_, 3);
lean_dec(v_unused_1631_);
v_unused_1632_ = lean_ctor_get(v_l_1570_, 2);
lean_dec(v_unused_1632_);
v_unused_1633_ = lean_ctor_get(v_l_1570_, 1);
lean_dec(v_unused_1633_);
v_unused_1634_ = lean_ctor_get(v_l_1570_, 0);
lean_dec(v_unused_1634_);
v___x_1603_ = v_l_1570_;
v_isShared_1604_ = v_isSharedCheck_1629_;
goto v_resetjp_1602_;
}
else
{
lean_dec(v_l_1570_);
v___x_1603_ = lean_box(0);
v_isShared_1604_ = v_isSharedCheck_1629_;
goto v_resetjp_1602_;
}
v_resetjp_1602_:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___y_1608_; lean_object* v___y_1609_; lean_object* v___y_1610_; lean_object* v___y_1619_; 
v___x_1605_ = lean_nat_add(v___x_1572_, v_size_1581_);
v___x_1606_ = lean_nat_add(v___x_1605_, v_size_1567_);
lean_dec(v_size_1567_);
if (!lean_is_scalar(v_l_1596_))
{
lean_object* v_size_1627_; 
v_size_1627_ = lean_ctor_get(v_l_1596_, 0);
lean_inc(v_size_1627_);
v___y_1619_ = v_size_1627_;
goto v___jp_1618_;
}
else
{
lean_object* v___x_1628_; 
v___x_1628_ = lean_unsigned_to_nat(0u);
v___y_1619_ = v___x_1628_;
goto v___jp_1618_;
}
v___jp_1607_:
{
lean_object* v___x_1611_; lean_object* v___x_1613_; 
v___x_1611_ = lean_nat_add(v___y_1609_, v___y_1610_);
lean_dec(v___y_1610_);
lean_dec(v___y_1609_);
if (v_isShared_1604_ == 0)
{
lean_ctor_set(v___x_1603_, 4, v_r_1571_);
lean_ctor_set(v___x_1603_, 3, v_r_1597_);
lean_ctor_set(v___x_1603_, 2, v_v_1569_);
lean_ctor_set(v___x_1603_, 1, v_k_1568_);
lean_ctor_set(v___x_1603_, 0, v___x_1611_);
v___x_1613_ = v___x_1603_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v___x_1611_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_k_1568_);
lean_ctor_set(v_reuseFailAlloc_1617_, 2, v_v_1569_);
lean_ctor_set(v_reuseFailAlloc_1617_, 3, v_r_1597_);
lean_ctor_set(v_reuseFailAlloc_1617_, 4, v_r_1571_);
v___x_1613_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
lean_object* v___x_1615_; 
if (v_isShared_1592_ == 0)
{
lean_ctor_set(v___x_1591_, 4, v___x_1613_);
lean_ctor_set(v___x_1591_, 3, v___y_1608_);
lean_ctor_set(v___x_1591_, 2, v_v_1595_);
lean_ctor_set(v___x_1591_, 1, v_k_1594_);
lean_ctor_set(v___x_1591_, 0, v___x_1606_);
v___x_1615_ = v___x_1591_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1606_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v_k_1594_);
lean_ctor_set(v_reuseFailAlloc_1616_, 2, v_v_1595_);
lean_ctor_set(v_reuseFailAlloc_1616_, 3, v___y_1608_);
lean_ctor_set(v_reuseFailAlloc_1616_, 4, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
v___jp_1618_:
{
lean_object* v___x_1620_; lean_object* v___x_1622_; 
v___x_1620_ = lean_nat_add(v___x_1605_, v___y_1619_);
lean_dec(v___y_1619_);
lean_dec(v___x_1605_);
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 4, v_l_1596_);
lean_ctor_set(v___x_1575_, 3, v_tree_1578_);
lean_ctor_set(v___x_1575_, 2, v_v_1580_);
lean_ctor_set(v___x_1575_, 1, v_k_1579_);
lean_ctor_set(v___x_1575_, 0, v___x_1620_);
v___x_1622_ = v___x_1575_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v___x_1620_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v_k_1579_);
lean_ctor_set(v_reuseFailAlloc_1626_, 2, v_v_1580_);
lean_ctor_set(v_reuseFailAlloc_1626_, 3, v_tree_1578_);
lean_ctor_set(v_reuseFailAlloc_1626_, 4, v_l_1596_);
v___x_1622_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
lean_object* v___x_1623_; 
v___x_1623_ = lean_nat_add(v___x_1572_, v_size_1598_);
if (!lean_is_scalar(v_r_1597_))
{
lean_object* v_size_1624_; 
v_size_1624_ = lean_ctor_get(v_r_1597_, 0);
lean_inc(v_size_1624_);
v___y_1608_ = v___x_1622_;
v___y_1609_ = v___x_1623_;
v___y_1610_ = v_size_1624_;
goto v___jp_1607_;
}
else
{
lean_object* v___x_1625_; 
v___x_1625_ = lean_unsigned_to_nat(0u);
v___y_1608_ = v___x_1622_;
v___y_1609_ = v___x_1623_;
v___y_1610_ = v___x_1625_;
goto v___jp_1607_;
}
}
}
}
}
else
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1639_; 
v___x_1635_ = lean_nat_add(v___x_1572_, v_size_1581_);
v___x_1636_ = lean_nat_add(v___x_1635_, v_size_1567_);
lean_dec(v_size_1567_);
v___x_1637_ = lean_nat_add(v___x_1635_, v_size_1593_);
lean_dec(v___x_1635_);
if (v_isShared_1592_ == 0)
{
lean_ctor_set(v___x_1591_, 4, v_l_1570_);
lean_ctor_set(v___x_1591_, 3, v_tree_1578_);
lean_ctor_set(v___x_1591_, 2, v_v_1580_);
lean_ctor_set(v___x_1591_, 1, v_k_1579_);
lean_ctor_set(v___x_1591_, 0, v___x_1637_);
v___x_1639_ = v___x_1591_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1643_; 
v_reuseFailAlloc_1643_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1643_, 0, v___x_1637_);
lean_ctor_set(v_reuseFailAlloc_1643_, 1, v_k_1579_);
lean_ctor_set(v_reuseFailAlloc_1643_, 2, v_v_1580_);
lean_ctor_set(v_reuseFailAlloc_1643_, 3, v_tree_1578_);
lean_ctor_set(v_reuseFailAlloc_1643_, 4, v_l_1570_);
v___x_1639_ = v_reuseFailAlloc_1643_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
lean_object* v___x_1641_; 
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 4, v_r_1571_);
lean_ctor_set(v___x_1575_, 3, v___x_1639_);
lean_ctor_set(v___x_1575_, 2, v_v_1569_);
lean_ctor_set(v___x_1575_, 1, v_k_1568_);
lean_ctor_set(v___x_1575_, 0, v___x_1636_);
v___x_1641_ = v___x_1575_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v___x_1636_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v_k_1568_);
lean_ctor_set(v_reuseFailAlloc_1642_, 2, v_v_1569_);
lean_ctor_set(v_reuseFailAlloc_1642_, 3, v___x_1639_);
lean_ctor_set(v_reuseFailAlloc_1642_, 4, v_r_1571_);
v___x_1641_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
return v___x_1641_;
}
}
}
}
}
}
else
{
lean_object* v___x_1651_; uint8_t v_isShared_1652_; uint8_t v_isSharedCheck_1703_; 
lean_inc(v_r_1571_);
lean_inc(v_v_1569_);
lean_inc(v_k_1568_);
lean_inc(v_size_1567_);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1703_ == 0)
{
lean_object* v_unused_1704_; lean_object* v_unused_1705_; lean_object* v_unused_1706_; lean_object* v_unused_1707_; lean_object* v_unused_1708_; 
v_unused_1704_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1704_);
v_unused_1705_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1705_);
v_unused_1706_ = lean_ctor_get(v_r_1392_, 2);
lean_dec(v_unused_1706_);
v_unused_1707_ = lean_ctor_get(v_r_1392_, 1);
lean_dec(v_unused_1707_);
v_unused_1708_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1708_);
v___x_1651_ = v_r_1392_;
v_isShared_1652_ = v_isSharedCheck_1703_;
goto v_resetjp_1650_;
}
else
{
lean_dec(v_r_1392_);
v___x_1651_ = lean_box(0);
v_isShared_1652_ = v_isSharedCheck_1703_;
goto v_resetjp_1650_;
}
v_resetjp_1650_:
{
if (!lean_is_scalar(v_l_1570_))
{
if (!lean_is_scalar(v_r_1571_))
{
lean_object* v_k_1653_; lean_object* v_v_1654_; lean_object* v_size_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1659_; 
lean_inc(v_tree_1578_);
v_k_1653_ = lean_ctor_get(v___x_1577_, 0);
lean_inc(v_k_1653_);
v_v_1654_ = lean_ctor_get(v___x_1577_, 1);
lean_inc(v_v_1654_);
lean_dec_ref(v___x_1577_);
v_size_1655_ = lean_ctor_get(v_l_1570_, 0);
v___x_1656_ = lean_nat_add(v___x_1572_, v_size_1567_);
lean_dec(v_size_1567_);
v___x_1657_ = lean_nat_add(v___x_1572_, v_size_1655_);
if (v_isShared_1652_ == 0)
{
lean_ctor_set(v___x_1651_, 4, v_l_1570_);
lean_ctor_set(v___x_1651_, 3, v_tree_1578_);
lean_ctor_set(v___x_1651_, 2, v_v_1654_);
lean_ctor_set(v___x_1651_, 1, v_k_1653_);
lean_ctor_set(v___x_1651_, 0, v___x_1657_);
v___x_1659_ = v___x_1651_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1657_);
lean_ctor_set(v_reuseFailAlloc_1663_, 1, v_k_1653_);
lean_ctor_set(v_reuseFailAlloc_1663_, 2, v_v_1654_);
lean_ctor_set(v_reuseFailAlloc_1663_, 3, v_tree_1578_);
lean_ctor_set(v_reuseFailAlloc_1663_, 4, v_l_1570_);
v___x_1659_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
lean_object* v___x_1661_; 
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 4, v_r_1571_);
lean_ctor_set(v___x_1575_, 3, v___x_1659_);
lean_ctor_set(v___x_1575_, 2, v_v_1569_);
lean_ctor_set(v___x_1575_, 1, v_k_1568_);
lean_ctor_set(v___x_1575_, 0, v___x_1656_);
v___x_1661_ = v___x_1575_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v___x_1656_);
lean_ctor_set(v_reuseFailAlloc_1662_, 1, v_k_1568_);
lean_ctor_set(v_reuseFailAlloc_1662_, 2, v_v_1569_);
lean_ctor_set(v_reuseFailAlloc_1662_, 3, v___x_1659_);
lean_ctor_set(v_reuseFailAlloc_1662_, 4, v_r_1571_);
v___x_1661_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
return v___x_1661_;
}
}
}
else
{
lean_object* v_k_1664_; lean_object* v_v_1665_; lean_object* v_k_1666_; lean_object* v_v_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1681_; 
lean_dec(v_size_1567_);
v_k_1664_ = lean_ctor_get(v___x_1577_, 0);
lean_inc(v_k_1664_);
v_v_1665_ = lean_ctor_get(v___x_1577_, 1);
lean_inc(v_v_1665_);
lean_dec_ref(v___x_1577_);
v_k_1666_ = lean_ctor_get(v_l_1570_, 1);
v_v_1667_ = lean_ctor_get(v_l_1570_, 2);
v_isSharedCheck_1681_ = !lean_is_exclusive(v_l_1570_);
if (v_isSharedCheck_1681_ == 0)
{
lean_object* v_unused_1682_; lean_object* v_unused_1683_; lean_object* v_unused_1684_; 
v_unused_1682_ = lean_ctor_get(v_l_1570_, 4);
lean_dec(v_unused_1682_);
v_unused_1683_ = lean_ctor_get(v_l_1570_, 3);
lean_dec(v_unused_1683_);
v_unused_1684_ = lean_ctor_get(v_l_1570_, 0);
lean_dec(v_unused_1684_);
v___x_1669_ = v_l_1570_;
v_isShared_1670_ = v_isSharedCheck_1681_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_v_1667_);
lean_inc(v_k_1666_);
lean_dec(v_l_1570_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1681_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1671_; lean_object* v___x_1673_; 
v___x_1671_ = lean_unsigned_to_nat(3u);
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 4, v_r_1571_);
lean_ctor_set(v___x_1669_, 3, v_r_1571_);
lean_ctor_set(v___x_1669_, 2, v_v_1665_);
lean_ctor_set(v___x_1669_, 1, v_k_1664_);
lean_ctor_set(v___x_1669_, 0, v___x_1572_);
v___x_1673_ = v___x_1669_;
goto v_reusejp_1672_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1680_, 1, v_k_1664_);
lean_ctor_set(v_reuseFailAlloc_1680_, 2, v_v_1665_);
lean_ctor_set(v_reuseFailAlloc_1680_, 3, v_r_1571_);
lean_ctor_set(v_reuseFailAlloc_1680_, 4, v_r_1571_);
v___x_1673_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1672_;
}
v_reusejp_1672_:
{
lean_object* v___x_1675_; 
if (v_isShared_1652_ == 0)
{
lean_ctor_set(v___x_1651_, 3, v_r_1571_);
lean_ctor_set(v___x_1651_, 0, v___x_1572_);
v___x_1675_ = v___x_1651_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1679_, 1, v_k_1568_);
lean_ctor_set(v_reuseFailAlloc_1679_, 2, v_v_1569_);
lean_ctor_set(v_reuseFailAlloc_1679_, 3, v_r_1571_);
lean_ctor_set(v_reuseFailAlloc_1679_, 4, v_r_1571_);
v___x_1675_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
lean_object* v___x_1677_; 
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 4, v___x_1675_);
lean_ctor_set(v___x_1575_, 3, v___x_1673_);
lean_ctor_set(v___x_1575_, 2, v_v_1667_);
lean_ctor_set(v___x_1575_, 1, v_k_1666_);
lean_ctor_set(v___x_1575_, 0, v___x_1671_);
v___x_1677_ = v___x_1575_;
goto v_reusejp_1676_;
}
else
{
lean_object* v_reuseFailAlloc_1678_; 
v_reuseFailAlloc_1678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1678_, 0, v___x_1671_);
lean_ctor_set(v_reuseFailAlloc_1678_, 1, v_k_1666_);
lean_ctor_set(v_reuseFailAlloc_1678_, 2, v_v_1667_);
lean_ctor_set(v_reuseFailAlloc_1678_, 3, v___x_1673_);
lean_ctor_set(v_reuseFailAlloc_1678_, 4, v___x_1675_);
v___x_1677_ = v_reuseFailAlloc_1678_;
goto v_reusejp_1676_;
}
v_reusejp_1676_:
{
return v___x_1677_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1571_))
{
lean_object* v_k_1685_; lean_object* v_v_1686_; lean_object* v___x_1687_; lean_object* v___x_1689_; 
lean_dec(v_size_1567_);
v_k_1685_ = lean_ctor_get(v___x_1577_, 0);
lean_inc(v_k_1685_);
v_v_1686_ = lean_ctor_get(v___x_1577_, 1);
lean_inc(v_v_1686_);
lean_dec_ref(v___x_1577_);
v___x_1687_ = lean_unsigned_to_nat(3u);
if (v_isShared_1652_ == 0)
{
lean_ctor_set(v___x_1651_, 4, v_l_1570_);
lean_ctor_set(v___x_1651_, 2, v_v_1686_);
lean_ctor_set(v___x_1651_, 1, v_k_1685_);
lean_ctor_set(v___x_1651_, 0, v___x_1572_);
v___x_1689_ = v___x_1651_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1693_, 1, v_k_1685_);
lean_ctor_set(v_reuseFailAlloc_1693_, 2, v_v_1686_);
lean_ctor_set(v_reuseFailAlloc_1693_, 3, v_l_1570_);
lean_ctor_set(v_reuseFailAlloc_1693_, 4, v_l_1570_);
v___x_1689_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_object* v___x_1691_; 
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 4, v_r_1571_);
lean_ctor_set(v___x_1575_, 3, v___x_1689_);
lean_ctor_set(v___x_1575_, 2, v_v_1569_);
lean_ctor_set(v___x_1575_, 1, v_k_1568_);
lean_ctor_set(v___x_1575_, 0, v___x_1687_);
v___x_1691_ = v___x_1575_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v___x_1687_);
lean_ctor_set(v_reuseFailAlloc_1692_, 1, v_k_1568_);
lean_ctor_set(v_reuseFailAlloc_1692_, 2, v_v_1569_);
lean_ctor_set(v_reuseFailAlloc_1692_, 3, v___x_1689_);
lean_ctor_set(v_reuseFailAlloc_1692_, 4, v_r_1571_);
v___x_1691_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
return v___x_1691_;
}
}
}
else
{
lean_object* v_k_1694_; lean_object* v_v_1695_; lean_object* v___x_1697_; 
v_k_1694_ = lean_ctor_get(v___x_1577_, 0);
lean_inc(v_k_1694_);
v_v_1695_ = lean_ctor_get(v___x_1577_, 1);
lean_inc(v_v_1695_);
lean_dec_ref(v___x_1577_);
if (v_isShared_1652_ == 0)
{
lean_ctor_set(v___x_1651_, 3, v_r_1571_);
v___x_1697_ = v___x_1651_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_size_1567_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_k_1568_);
lean_ctor_set(v_reuseFailAlloc_1702_, 2, v_v_1569_);
lean_ctor_set(v_reuseFailAlloc_1702_, 3, v_r_1571_);
lean_ctor_set(v_reuseFailAlloc_1702_, 4, v_r_1571_);
v___x_1697_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
lean_object* v___x_1698_; lean_object* v___x_1700_; 
v___x_1698_ = lean_unsigned_to_nat(2u);
if (v_isShared_1576_ == 0)
{
lean_ctor_set(v___x_1575_, 4, v___x_1697_);
lean_ctor_set(v___x_1575_, 3, v_r_1571_);
lean_ctor_set(v___x_1575_, 2, v_v_1695_);
lean_ctor_set(v___x_1575_, 1, v_k_1694_);
lean_ctor_set(v___x_1575_, 0, v___x_1698_);
v___x_1700_ = v___x_1575_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___x_1698_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_k_1694_);
lean_ctor_set(v_reuseFailAlloc_1701_, 2, v_v_1695_);
lean_ctor_set(v_reuseFailAlloc_1701_, 3, v_r_1571_);
lean_ctor_set(v_reuseFailAlloc_1701_, 4, v___x_1697_);
v___x_1700_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
return v___x_1700_;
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
lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1858_; 
lean_inc(v_r_1571_);
lean_inc(v_v_1569_);
lean_inc(v_k_1568_);
v_isSharedCheck_1858_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1858_ == 0)
{
lean_object* v_unused_1859_; lean_object* v_unused_1860_; lean_object* v_unused_1861_; lean_object* v_unused_1862_; lean_object* v_unused_1863_; 
v_unused_1859_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1859_);
v_unused_1860_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1860_);
v_unused_1861_ = lean_ctor_get(v_r_1392_, 2);
lean_dec(v_unused_1861_);
v_unused_1862_ = lean_ctor_get(v_r_1392_, 1);
lean_dec(v_unused_1862_);
v_unused_1863_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1863_);
v___x_1716_ = v_r_1392_;
v_isShared_1717_ = v_isSharedCheck_1858_;
goto v_resetjp_1715_;
}
else
{
lean_dec(v_r_1392_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1858_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v___x_1718_; lean_object* v_tree_1719_; 
v___x_1718_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1568_, v_v_1569_, v_l_1570_, v_r_1571_);
v_tree_1719_ = lean_ctor_get(v___x_1718_, 2);
if (!lean_is_scalar(v_tree_1719_))
{
lean_object* v_k_1720_; lean_object* v_v_1721_; lean_object* v_size_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; uint8_t v___x_1725_; 
lean_inc_ref(v_tree_1719_);
v_k_1720_ = lean_ctor_get(v___x_1718_, 0);
lean_inc(v_k_1720_);
v_v_1721_ = lean_ctor_get(v___x_1718_, 1);
lean_inc(v_v_1721_);
lean_dec_ref(v___x_1718_);
v_size_1722_ = lean_ctor_get(v_tree_1719_, 0);
v___x_1723_ = lean_unsigned_to_nat(3u);
v___x_1724_ = lean_nat_mul(v___x_1723_, v_size_1722_);
v___x_1725_ = lean_nat_dec_lt(v___x_1724_, v_size_1562_);
lean_dec(v___x_1724_);
if (v___x_1725_ == 0)
{
lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1729_; 
lean_dec(v_r_1566_);
v___x_1726_ = lean_nat_add(v___x_1572_, v_size_1562_);
v___x_1727_ = lean_nat_add(v___x_1726_, v_size_1722_);
lean_dec(v___x_1726_);
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 4, v_tree_1719_);
lean_ctor_set(v___x_1716_, 3, v_l_1391_);
lean_ctor_set(v___x_1716_, 2, v_v_1721_);
lean_ctor_set(v___x_1716_, 1, v_k_1720_);
lean_ctor_set(v___x_1716_, 0, v___x_1727_);
v___x_1729_ = v___x_1716_;
goto v_reusejp_1728_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v___x_1727_);
lean_ctor_set(v_reuseFailAlloc_1730_, 1, v_k_1720_);
lean_ctor_set(v_reuseFailAlloc_1730_, 2, v_v_1721_);
lean_ctor_set(v_reuseFailAlloc_1730_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1730_, 4, v_tree_1719_);
v___x_1729_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1728_;
}
v_reusejp_1728_:
{
return v___x_1729_;
}
}
else
{
lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1787_; 
lean_inc(v_l_1565_);
lean_inc(v_v_1564_);
lean_inc(v_k_1563_);
lean_inc(v_size_1562_);
v_isSharedCheck_1787_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1787_ == 0)
{
lean_object* v_unused_1788_; lean_object* v_unused_1789_; lean_object* v_unused_1790_; lean_object* v_unused_1791_; lean_object* v_unused_1792_; 
v_unused_1788_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1788_);
v_unused_1789_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1789_);
v_unused_1790_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1790_);
v_unused_1791_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1791_);
v_unused_1792_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1792_);
v___x_1732_ = v_l_1391_;
v_isShared_1733_ = v_isSharedCheck_1787_;
goto v_resetjp_1731_;
}
else
{
lean_dec(v_l_1391_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1787_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v_size_1734_; lean_object* v_size_1735_; lean_object* v_k_1736_; lean_object* v_v_1737_; lean_object* v_l_1738_; lean_object* v_r_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; uint8_t v___x_1742_; 
v_size_1734_ = lean_ctor_get(v_l_1565_, 0);
v_size_1735_ = lean_ctor_get(v_r_1566_, 0);
v_k_1736_ = lean_ctor_get(v_r_1566_, 1);
v_v_1737_ = lean_ctor_get(v_r_1566_, 2);
v_l_1738_ = lean_ctor_get(v_r_1566_, 3);
v_r_1739_ = lean_ctor_get(v_r_1566_, 4);
v___x_1740_ = lean_unsigned_to_nat(2u);
v___x_1741_ = lean_nat_mul(v___x_1740_, v_size_1734_);
v___x_1742_ = lean_nat_dec_lt(v_size_1735_, v___x_1741_);
lean_dec(v___x_1741_);
if (v___x_1742_ == 0)
{
lean_object* v___x_1744_; uint8_t v_isShared_1745_; uint8_t v_isSharedCheck_1771_; 
lean_inc(v_r_1739_);
lean_inc(v_l_1738_);
lean_inc(v_v_1737_);
lean_inc(v_k_1736_);
v_isSharedCheck_1771_ = !lean_is_exclusive(v_r_1566_);
if (v_isSharedCheck_1771_ == 0)
{
lean_object* v_unused_1772_; lean_object* v_unused_1773_; lean_object* v_unused_1774_; lean_object* v_unused_1775_; lean_object* v_unused_1776_; 
v_unused_1772_ = lean_ctor_get(v_r_1566_, 4);
lean_dec(v_unused_1772_);
v_unused_1773_ = lean_ctor_get(v_r_1566_, 3);
lean_dec(v_unused_1773_);
v_unused_1774_ = lean_ctor_get(v_r_1566_, 2);
lean_dec(v_unused_1774_);
v_unused_1775_ = lean_ctor_get(v_r_1566_, 1);
lean_dec(v_unused_1775_);
v_unused_1776_ = lean_ctor_get(v_r_1566_, 0);
lean_dec(v_unused_1776_);
v___x_1744_ = v_r_1566_;
v_isShared_1745_ = v_isSharedCheck_1771_;
goto v_resetjp_1743_;
}
else
{
lean_dec(v_r_1566_);
v___x_1744_ = lean_box(0);
v_isShared_1745_ = v_isSharedCheck_1771_;
goto v_resetjp_1743_;
}
v_resetjp_1743_:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___y_1749_; lean_object* v___y_1750_; lean_object* v___y_1751_; lean_object* v___x_1759_; lean_object* v___y_1761_; 
v___x_1746_ = lean_nat_add(v___x_1572_, v_size_1562_);
lean_dec(v_size_1562_);
v___x_1747_ = lean_nat_add(v___x_1746_, v_size_1722_);
lean_dec(v___x_1746_);
v___x_1759_ = lean_nat_add(v___x_1572_, v_size_1734_);
if (!lean_is_scalar(v_l_1738_))
{
lean_object* v_size_1769_; 
v_size_1769_ = lean_ctor_get(v_l_1738_, 0);
lean_inc(v_size_1769_);
v___y_1761_ = v_size_1769_;
goto v___jp_1760_;
}
else
{
lean_object* v___x_1770_; 
v___x_1770_ = lean_unsigned_to_nat(0u);
v___y_1761_ = v___x_1770_;
goto v___jp_1760_;
}
v___jp_1748_:
{
lean_object* v___x_1752_; lean_object* v___x_1754_; 
v___x_1752_ = lean_nat_add(v___y_1749_, v___y_1751_);
lean_dec(v___y_1751_);
lean_dec(v___y_1749_);
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 4, v_tree_1719_);
lean_ctor_set(v___x_1744_, 3, v_r_1739_);
lean_ctor_set(v___x_1744_, 2, v_v_1721_);
lean_ctor_set(v___x_1744_, 1, v_k_1720_);
lean_ctor_set(v___x_1744_, 0, v___x_1752_);
v___x_1754_ = v___x_1744_;
goto v_reusejp_1753_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v___x_1752_);
lean_ctor_set(v_reuseFailAlloc_1758_, 1, v_k_1720_);
lean_ctor_set(v_reuseFailAlloc_1758_, 2, v_v_1721_);
lean_ctor_set(v_reuseFailAlloc_1758_, 3, v_r_1739_);
lean_ctor_set(v_reuseFailAlloc_1758_, 4, v_tree_1719_);
v___x_1754_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1753_;
}
v_reusejp_1753_:
{
lean_object* v___x_1756_; 
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 4, v___x_1754_);
lean_ctor_set(v___x_1716_, 3, v___y_1750_);
lean_ctor_set(v___x_1716_, 2, v_v_1737_);
lean_ctor_set(v___x_1716_, 1, v_k_1736_);
lean_ctor_set(v___x_1716_, 0, v___x_1747_);
v___x_1756_ = v___x_1716_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v___x_1747_);
lean_ctor_set(v_reuseFailAlloc_1757_, 1, v_k_1736_);
lean_ctor_set(v_reuseFailAlloc_1757_, 2, v_v_1737_);
lean_ctor_set(v_reuseFailAlloc_1757_, 3, v___y_1750_);
lean_ctor_set(v_reuseFailAlloc_1757_, 4, v___x_1754_);
v___x_1756_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
return v___x_1756_;
}
}
}
v___jp_1760_:
{
lean_object* v___x_1762_; lean_object* v___x_1764_; 
v___x_1762_ = lean_nat_add(v___x_1759_, v___y_1761_);
lean_dec(v___y_1761_);
lean_dec(v___x_1759_);
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 4, v_l_1738_);
lean_ctor_set(v___x_1732_, 0, v___x_1762_);
v___x_1764_ = v___x_1732_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v___x_1762_);
lean_ctor_set(v_reuseFailAlloc_1768_, 1, v_k_1563_);
lean_ctor_set(v_reuseFailAlloc_1768_, 2, v_v_1564_);
lean_ctor_set(v_reuseFailAlloc_1768_, 3, v_l_1565_);
lean_ctor_set(v_reuseFailAlloc_1768_, 4, v_l_1738_);
v___x_1764_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
lean_object* v___x_1765_; 
v___x_1765_ = lean_nat_add(v___x_1572_, v_size_1722_);
if (!lean_is_scalar(v_r_1739_))
{
lean_object* v_size_1766_; 
v_size_1766_ = lean_ctor_get(v_r_1739_, 0);
lean_inc(v_size_1766_);
v___y_1749_ = v___x_1765_;
v___y_1750_ = v___x_1764_;
v___y_1751_ = v_size_1766_;
goto v___jp_1748_;
}
else
{
lean_object* v___x_1767_; 
v___x_1767_ = lean_unsigned_to_nat(0u);
v___y_1749_ = v___x_1765_;
v___y_1750_ = v___x_1764_;
v___y_1751_ = v___x_1767_;
goto v___jp_1748_;
}
}
}
}
}
else
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1782_; 
v___x_1777_ = lean_nat_add(v___x_1572_, v_size_1562_);
lean_dec(v_size_1562_);
v___x_1778_ = lean_nat_add(v___x_1777_, v_size_1722_);
lean_dec(v___x_1777_);
v___x_1779_ = lean_nat_add(v___x_1572_, v_size_1722_);
v___x_1780_ = lean_nat_add(v___x_1779_, v_size_1735_);
lean_dec(v___x_1779_);
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 4, v_tree_1719_);
lean_ctor_set(v___x_1716_, 3, v_r_1566_);
lean_ctor_set(v___x_1716_, 2, v_v_1721_);
lean_ctor_set(v___x_1716_, 1, v_k_1720_);
lean_ctor_set(v___x_1716_, 0, v___x_1780_);
v___x_1782_ = v___x_1716_;
goto v_reusejp_1781_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v___x_1780_);
lean_ctor_set(v_reuseFailAlloc_1786_, 1, v_k_1720_);
lean_ctor_set(v_reuseFailAlloc_1786_, 2, v_v_1721_);
lean_ctor_set(v_reuseFailAlloc_1786_, 3, v_r_1566_);
lean_ctor_set(v_reuseFailAlloc_1786_, 4, v_tree_1719_);
v___x_1782_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1781_;
}
v_reusejp_1781_:
{
lean_object* v___x_1784_; 
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 4, v___x_1782_);
lean_ctor_set(v___x_1732_, 0, v___x_1778_);
v___x_1784_ = v___x_1732_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v___x_1778_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v_k_1563_);
lean_ctor_set(v_reuseFailAlloc_1785_, 2, v_v_1564_);
lean_ctor_set(v_reuseFailAlloc_1785_, 3, v_l_1565_);
lean_ctor_set(v_reuseFailAlloc_1785_, 4, v___x_1782_);
v___x_1784_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
return v___x_1784_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_1565_))
{
lean_object* v___x_1794_; uint8_t v_isShared_1795_; uint8_t v_isSharedCheck_1816_; 
lean_inc_ref(v_l_1565_);
lean_inc(v_v_1564_);
lean_inc(v_k_1563_);
lean_inc(v_size_1562_);
v_isSharedCheck_1816_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1816_ == 0)
{
lean_object* v_unused_1817_; lean_object* v_unused_1818_; lean_object* v_unused_1819_; lean_object* v_unused_1820_; lean_object* v_unused_1821_; 
v_unused_1817_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1817_);
v_unused_1818_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1818_);
v_unused_1819_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1819_);
v_unused_1820_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1820_);
v_unused_1821_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1821_);
v___x_1794_ = v_l_1391_;
v_isShared_1795_ = v_isSharedCheck_1816_;
goto v_resetjp_1793_;
}
else
{
lean_dec(v_l_1391_);
v___x_1794_ = lean_box(0);
v_isShared_1795_ = v_isSharedCheck_1816_;
goto v_resetjp_1793_;
}
v_resetjp_1793_:
{
if (!lean_is_scalar(v_r_1566_))
{
lean_object* v_k_1796_; lean_object* v_v_1797_; lean_object* v_size_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1802_; 
lean_inc(v_tree_1719_);
v_k_1796_ = lean_ctor_get(v___x_1718_, 0);
lean_inc(v_k_1796_);
v_v_1797_ = lean_ctor_get(v___x_1718_, 1);
lean_inc(v_v_1797_);
lean_dec_ref(v___x_1718_);
v_size_1798_ = lean_ctor_get(v_r_1566_, 0);
v___x_1799_ = lean_nat_add(v___x_1572_, v_size_1562_);
lean_dec(v_size_1562_);
v___x_1800_ = lean_nat_add(v___x_1572_, v_size_1798_);
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 4, v_tree_1719_);
lean_ctor_set(v___x_1716_, 3, v_r_1566_);
lean_ctor_set(v___x_1716_, 2, v_v_1797_);
lean_ctor_set(v___x_1716_, 1, v_k_1796_);
lean_ctor_set(v___x_1716_, 0, v___x_1800_);
v___x_1802_ = v___x_1716_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1806_; 
v_reuseFailAlloc_1806_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1806_, 0, v___x_1800_);
lean_ctor_set(v_reuseFailAlloc_1806_, 1, v_k_1796_);
lean_ctor_set(v_reuseFailAlloc_1806_, 2, v_v_1797_);
lean_ctor_set(v_reuseFailAlloc_1806_, 3, v_r_1566_);
lean_ctor_set(v_reuseFailAlloc_1806_, 4, v_tree_1719_);
v___x_1802_ = v_reuseFailAlloc_1806_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
lean_object* v___x_1804_; 
if (v_isShared_1795_ == 0)
{
lean_ctor_set(v___x_1794_, 4, v___x_1802_);
lean_ctor_set(v___x_1794_, 0, v___x_1799_);
v___x_1804_ = v___x_1794_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v___x_1799_);
lean_ctor_set(v_reuseFailAlloc_1805_, 1, v_k_1563_);
lean_ctor_set(v_reuseFailAlloc_1805_, 2, v_v_1564_);
lean_ctor_set(v_reuseFailAlloc_1805_, 3, v_l_1565_);
lean_ctor_set(v_reuseFailAlloc_1805_, 4, v___x_1802_);
v___x_1804_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
return v___x_1804_;
}
}
}
else
{
lean_object* v_k_1807_; lean_object* v_v_1808_; lean_object* v___x_1809_; lean_object* v___x_1811_; 
lean_dec(v_size_1562_);
v_k_1807_ = lean_ctor_get(v___x_1718_, 0);
lean_inc(v_k_1807_);
v_v_1808_ = lean_ctor_get(v___x_1718_, 1);
lean_inc(v_v_1808_);
lean_dec_ref(v___x_1718_);
v___x_1809_ = lean_unsigned_to_nat(3u);
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 4, v_r_1566_);
lean_ctor_set(v___x_1716_, 3, v_r_1566_);
lean_ctor_set(v___x_1716_, 2, v_v_1808_);
lean_ctor_set(v___x_1716_, 1, v_k_1807_);
lean_ctor_set(v___x_1716_, 0, v___x_1572_);
v___x_1811_ = v___x_1716_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1815_; 
v_reuseFailAlloc_1815_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1815_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1815_, 1, v_k_1807_);
lean_ctor_set(v_reuseFailAlloc_1815_, 2, v_v_1808_);
lean_ctor_set(v_reuseFailAlloc_1815_, 3, v_r_1566_);
lean_ctor_set(v_reuseFailAlloc_1815_, 4, v_r_1566_);
v___x_1811_ = v_reuseFailAlloc_1815_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
lean_object* v___x_1813_; 
if (v_isShared_1795_ == 0)
{
lean_ctor_set(v___x_1794_, 4, v___x_1811_);
lean_ctor_set(v___x_1794_, 0, v___x_1809_);
v___x_1813_ = v___x_1794_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1814_; 
v_reuseFailAlloc_1814_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1814_, 0, v___x_1809_);
lean_ctor_set(v_reuseFailAlloc_1814_, 1, v_k_1563_);
lean_ctor_set(v_reuseFailAlloc_1814_, 2, v_v_1564_);
lean_ctor_set(v_reuseFailAlloc_1814_, 3, v_l_1565_);
lean_ctor_set(v_reuseFailAlloc_1814_, 4, v___x_1811_);
v___x_1813_ = v_reuseFailAlloc_1814_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
return v___x_1813_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1566_))
{
lean_object* v___x_1823_; uint8_t v_isShared_1824_; uint8_t v_isSharedCheck_1846_; 
lean_inc(v_l_1565_);
lean_inc(v_v_1564_);
lean_inc(v_k_1563_);
v_isSharedCheck_1846_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1846_ == 0)
{
lean_object* v_unused_1847_; lean_object* v_unused_1848_; lean_object* v_unused_1849_; lean_object* v_unused_1850_; lean_object* v_unused_1851_; 
v_unused_1847_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1847_);
v_unused_1848_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1848_);
v_unused_1849_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1849_);
v_unused_1850_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1850_);
v_unused_1851_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1851_);
v___x_1823_ = v_l_1391_;
v_isShared_1824_ = v_isSharedCheck_1846_;
goto v_resetjp_1822_;
}
else
{
lean_dec(v_l_1391_);
v___x_1823_ = lean_box(0);
v_isShared_1824_ = v_isSharedCheck_1846_;
goto v_resetjp_1822_;
}
v_resetjp_1822_:
{
lean_object* v_k_1825_; lean_object* v_v_1826_; lean_object* v_k_1827_; lean_object* v_v_1828_; lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1842_; 
v_k_1825_ = lean_ctor_get(v___x_1718_, 0);
lean_inc(v_k_1825_);
v_v_1826_ = lean_ctor_get(v___x_1718_, 1);
lean_inc(v_v_1826_);
lean_dec_ref(v___x_1718_);
v_k_1827_ = lean_ctor_get(v_r_1566_, 1);
v_v_1828_ = lean_ctor_get(v_r_1566_, 2);
v_isSharedCheck_1842_ = !lean_is_exclusive(v_r_1566_);
if (v_isSharedCheck_1842_ == 0)
{
lean_object* v_unused_1843_; lean_object* v_unused_1844_; lean_object* v_unused_1845_; 
v_unused_1843_ = lean_ctor_get(v_r_1566_, 4);
lean_dec(v_unused_1843_);
v_unused_1844_ = lean_ctor_get(v_r_1566_, 3);
lean_dec(v_unused_1844_);
v_unused_1845_ = lean_ctor_get(v_r_1566_, 0);
lean_dec(v_unused_1845_);
v___x_1830_ = v_r_1566_;
v_isShared_1831_ = v_isSharedCheck_1842_;
goto v_resetjp_1829_;
}
else
{
lean_inc(v_v_1828_);
lean_inc(v_k_1827_);
lean_dec(v_r_1566_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1842_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v___x_1832_; lean_object* v___x_1834_; 
v___x_1832_ = lean_unsigned_to_nat(3u);
if (v_isShared_1831_ == 0)
{
lean_ctor_set(v___x_1830_, 4, v_l_1565_);
lean_ctor_set(v___x_1830_, 3, v_l_1565_);
lean_ctor_set(v___x_1830_, 2, v_v_1564_);
lean_ctor_set(v___x_1830_, 1, v_k_1563_);
lean_ctor_set(v___x_1830_, 0, v___x_1572_);
v___x_1834_ = v___x_1830_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1841_, 1, v_k_1563_);
lean_ctor_set(v_reuseFailAlloc_1841_, 2, v_v_1564_);
lean_ctor_set(v_reuseFailAlloc_1841_, 3, v_l_1565_);
lean_ctor_set(v_reuseFailAlloc_1841_, 4, v_l_1565_);
v___x_1834_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
lean_object* v___x_1836_; 
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 4, v_l_1565_);
lean_ctor_set(v___x_1716_, 3, v_l_1565_);
lean_ctor_set(v___x_1716_, 2, v_v_1826_);
lean_ctor_set(v___x_1716_, 1, v_k_1825_);
lean_ctor_set(v___x_1716_, 0, v___x_1572_);
v___x_1836_ = v___x_1716_;
goto v_reusejp_1835_;
}
else
{
lean_object* v_reuseFailAlloc_1840_; 
v_reuseFailAlloc_1840_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1840_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1840_, 1, v_k_1825_);
lean_ctor_set(v_reuseFailAlloc_1840_, 2, v_v_1826_);
lean_ctor_set(v_reuseFailAlloc_1840_, 3, v_l_1565_);
lean_ctor_set(v_reuseFailAlloc_1840_, 4, v_l_1565_);
v___x_1836_ = v_reuseFailAlloc_1840_;
goto v_reusejp_1835_;
}
v_reusejp_1835_:
{
lean_object* v___x_1838_; 
if (v_isShared_1824_ == 0)
{
lean_ctor_set(v___x_1823_, 4, v___x_1836_);
lean_ctor_set(v___x_1823_, 3, v___x_1834_);
lean_ctor_set(v___x_1823_, 2, v_v_1828_);
lean_ctor_set(v___x_1823_, 1, v_k_1827_);
lean_ctor_set(v___x_1823_, 0, v___x_1832_);
v___x_1838_ = v___x_1823_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v___x_1832_);
lean_ctor_set(v_reuseFailAlloc_1839_, 1, v_k_1827_);
lean_ctor_set(v_reuseFailAlloc_1839_, 2, v_v_1828_);
lean_ctor_set(v_reuseFailAlloc_1839_, 3, v___x_1834_);
lean_ctor_set(v_reuseFailAlloc_1839_, 4, v___x_1836_);
v___x_1838_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
return v___x_1838_;
}
}
}
}
}
}
else
{
lean_object* v_k_1852_; lean_object* v_v_1853_; lean_object* v___x_1854_; lean_object* v___x_1856_; 
v_k_1852_ = lean_ctor_get(v___x_1718_, 0);
lean_inc(v_k_1852_);
v_v_1853_ = lean_ctor_get(v___x_1718_, 1);
lean_inc(v_v_1853_);
lean_dec_ref(v___x_1718_);
v___x_1854_ = lean_unsigned_to_nat(2u);
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 4, v_r_1566_);
lean_ctor_set(v___x_1716_, 3, v_l_1391_);
lean_ctor_set(v___x_1716_, 2, v_v_1853_);
lean_ctor_set(v___x_1716_, 1, v_k_1852_);
lean_ctor_set(v___x_1716_, 0, v___x_1854_);
v___x_1856_ = v___x_1716_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v___x_1854_);
lean_ctor_set(v_reuseFailAlloc_1857_, 1, v_k_1852_);
lean_ctor_set(v_reuseFailAlloc_1857_, 2, v_v_1853_);
lean_ctor_set(v_reuseFailAlloc_1857_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1857_, 4, v_r_1566_);
v___x_1856_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
return v___x_1856_;
}
}
}
}
}
}
}
else
{
return v_l_1391_;
}
}
else
{
return v_r_1392_;
}
}
case 2:
{
lean_object* v_impl_1864_; lean_object* v___x_1865_; 
v_impl_1864_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_1387_, v_r_1392_);
v___x_1865_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1864_))
{
if (!lean_is_scalar(v_l_1391_))
{
lean_object* v_size_1866_; lean_object* v_size_1867_; lean_object* v_k_1868_; lean_object* v_v_1869_; lean_object* v_l_1870_; lean_object* v_r_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; uint8_t v___x_1874_; 
v_size_1866_ = lean_ctor_get(v_impl_1864_, 0);
v_size_1867_ = lean_ctor_get(v_l_1391_, 0);
v_k_1868_ = lean_ctor_get(v_l_1391_, 1);
v_v_1869_ = lean_ctor_get(v_l_1391_, 2);
v_l_1870_ = lean_ctor_get(v_l_1391_, 3);
v_r_1871_ = lean_ctor_get(v_l_1391_, 4);
lean_inc(v_r_1871_);
v___x_1872_ = lean_unsigned_to_nat(3u);
v___x_1873_ = lean_nat_mul(v___x_1872_, v_size_1866_);
v___x_1874_ = lean_nat_dec_lt(v___x_1873_, v_size_1867_);
lean_dec(v___x_1873_);
if (v___x_1874_ == 0)
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1878_; 
lean_dec(v_r_1871_);
v___x_1875_ = lean_nat_add(v___x_1865_, v_size_1867_);
v___x_1876_ = lean_nat_add(v___x_1875_, v_size_1866_);
lean_dec(v___x_1875_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_impl_1864_);
lean_ctor_set(v___x_1394_, 0, v___x_1876_);
v___x_1878_ = v___x_1394_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v___x_1876_);
lean_ctor_set(v_reuseFailAlloc_1879_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1879_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1879_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1879_, 4, v_impl_1864_);
v___x_1878_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
return v___x_1878_;
}
}
else
{
lean_object* v___x_1881_; uint8_t v_isShared_1882_; uint8_t v_isSharedCheck_1936_; 
lean_inc(v_l_1870_);
lean_inc(v_v_1869_);
lean_inc(v_k_1868_);
lean_inc(v_size_1867_);
v_isSharedCheck_1936_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1936_ == 0)
{
lean_object* v_unused_1937_; lean_object* v_unused_1938_; lean_object* v_unused_1939_; lean_object* v_unused_1940_; lean_object* v_unused_1941_; 
v_unused_1937_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1937_);
v_unused_1938_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1938_);
v_unused_1939_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1939_);
v_unused_1940_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1940_);
v_unused_1941_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1941_);
v___x_1881_ = v_l_1391_;
v_isShared_1882_ = v_isSharedCheck_1936_;
goto v_resetjp_1880_;
}
else
{
lean_dec(v_l_1391_);
v___x_1881_ = lean_box(0);
v_isShared_1882_ = v_isSharedCheck_1936_;
goto v_resetjp_1880_;
}
v_resetjp_1880_:
{
lean_object* v_size_1883_; lean_object* v_size_1884_; lean_object* v_k_1885_; lean_object* v_v_1886_; lean_object* v_l_1887_; lean_object* v_r_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; uint8_t v___x_1891_; 
v_size_1883_ = lean_ctor_get(v_l_1870_, 0);
v_size_1884_ = lean_ctor_get(v_r_1871_, 0);
v_k_1885_ = lean_ctor_get(v_r_1871_, 1);
v_v_1886_ = lean_ctor_get(v_r_1871_, 2);
v_l_1887_ = lean_ctor_get(v_r_1871_, 3);
v_r_1888_ = lean_ctor_get(v_r_1871_, 4);
v___x_1889_ = lean_unsigned_to_nat(2u);
v___x_1890_ = lean_nat_mul(v___x_1889_, v_size_1883_);
v___x_1891_ = lean_nat_dec_lt(v_size_1884_, v___x_1890_);
lean_dec(v___x_1890_);
if (v___x_1891_ == 0)
{
lean_object* v___x_1893_; uint8_t v_isShared_1894_; uint8_t v_isSharedCheck_1920_; 
lean_inc(v_r_1888_);
lean_inc(v_l_1887_);
lean_inc(v_v_1886_);
lean_inc(v_k_1885_);
v_isSharedCheck_1920_ = !lean_is_exclusive(v_r_1871_);
if (v_isSharedCheck_1920_ == 0)
{
lean_object* v_unused_1921_; lean_object* v_unused_1922_; lean_object* v_unused_1923_; lean_object* v_unused_1924_; lean_object* v_unused_1925_; 
v_unused_1921_ = lean_ctor_get(v_r_1871_, 4);
lean_dec(v_unused_1921_);
v_unused_1922_ = lean_ctor_get(v_r_1871_, 3);
lean_dec(v_unused_1922_);
v_unused_1923_ = lean_ctor_get(v_r_1871_, 2);
lean_dec(v_unused_1923_);
v_unused_1924_ = lean_ctor_get(v_r_1871_, 1);
lean_dec(v_unused_1924_);
v_unused_1925_ = lean_ctor_get(v_r_1871_, 0);
lean_dec(v_unused_1925_);
v___x_1893_ = v_r_1871_;
v_isShared_1894_ = v_isSharedCheck_1920_;
goto v_resetjp_1892_;
}
else
{
lean_dec(v_r_1871_);
v___x_1893_ = lean_box(0);
v_isShared_1894_ = v_isSharedCheck_1920_;
goto v_resetjp_1892_;
}
v_resetjp_1892_:
{
lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___y_1898_; lean_object* v___y_1899_; lean_object* v___y_1900_; lean_object* v___x_1908_; lean_object* v___y_1910_; 
v___x_1895_ = lean_nat_add(v___x_1865_, v_size_1867_);
lean_dec(v_size_1867_);
v___x_1896_ = lean_nat_add(v___x_1895_, v_size_1866_);
lean_dec(v___x_1895_);
v___x_1908_ = lean_nat_add(v___x_1865_, v_size_1883_);
if (!lean_is_scalar(v_l_1887_))
{
lean_object* v_size_1918_; 
v_size_1918_ = lean_ctor_get(v_l_1887_, 0);
lean_inc(v_size_1918_);
v___y_1910_ = v_size_1918_;
goto v___jp_1909_;
}
else
{
lean_object* v___x_1919_; 
v___x_1919_ = lean_unsigned_to_nat(0u);
v___y_1910_ = v___x_1919_;
goto v___jp_1909_;
}
v___jp_1897_:
{
lean_object* v___x_1901_; lean_object* v___x_1903_; 
v___x_1901_ = lean_nat_add(v___y_1898_, v___y_1900_);
lean_dec(v___y_1900_);
lean_dec(v___y_1898_);
if (v_isShared_1894_ == 0)
{
lean_ctor_set(v___x_1893_, 4, v_impl_1864_);
lean_ctor_set(v___x_1893_, 3, v_r_1888_);
lean_ctor_set(v___x_1893_, 2, v_v_1390_);
lean_ctor_set(v___x_1893_, 1, v_k_1389_);
lean_ctor_set(v___x_1893_, 0, v___x_1901_);
v___x_1903_ = v___x_1893_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v___x_1901_);
lean_ctor_set(v_reuseFailAlloc_1907_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1907_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1907_, 3, v_r_1888_);
lean_ctor_set(v_reuseFailAlloc_1907_, 4, v_impl_1864_);
v___x_1903_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
lean_object* v___x_1905_; 
if (v_isShared_1882_ == 0)
{
lean_ctor_set(v___x_1881_, 4, v___x_1903_);
lean_ctor_set(v___x_1881_, 3, v___y_1899_);
lean_ctor_set(v___x_1881_, 2, v_v_1886_);
lean_ctor_set(v___x_1881_, 1, v_k_1885_);
lean_ctor_set(v___x_1881_, 0, v___x_1896_);
v___x_1905_ = v___x_1881_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v___x_1896_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v_k_1885_);
lean_ctor_set(v_reuseFailAlloc_1906_, 2, v_v_1886_);
lean_ctor_set(v_reuseFailAlloc_1906_, 3, v___y_1899_);
lean_ctor_set(v_reuseFailAlloc_1906_, 4, v___x_1903_);
v___x_1905_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
return v___x_1905_;
}
}
}
v___jp_1909_:
{
lean_object* v___x_1911_; lean_object* v___x_1913_; 
v___x_1911_ = lean_nat_add(v___x_1908_, v___y_1910_);
lean_dec(v___y_1910_);
lean_dec(v___x_1908_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_l_1887_);
lean_ctor_set(v___x_1394_, 3, v_l_1870_);
lean_ctor_set(v___x_1394_, 2, v_v_1869_);
lean_ctor_set(v___x_1394_, 1, v_k_1868_);
lean_ctor_set(v___x_1394_, 0, v___x_1911_);
v___x_1913_ = v___x_1394_;
goto v_reusejp_1912_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v___x_1911_);
lean_ctor_set(v_reuseFailAlloc_1917_, 1, v_k_1868_);
lean_ctor_set(v_reuseFailAlloc_1917_, 2, v_v_1869_);
lean_ctor_set(v_reuseFailAlloc_1917_, 3, v_l_1870_);
lean_ctor_set(v_reuseFailAlloc_1917_, 4, v_l_1887_);
v___x_1913_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1912_;
}
v_reusejp_1912_:
{
lean_object* v___x_1914_; 
v___x_1914_ = lean_nat_add(v___x_1865_, v_size_1866_);
if (!lean_is_scalar(v_r_1888_))
{
lean_object* v_size_1915_; 
v_size_1915_ = lean_ctor_get(v_r_1888_, 0);
lean_inc(v_size_1915_);
v___y_1898_ = v___x_1914_;
v___y_1899_ = v___x_1913_;
v___y_1900_ = v_size_1915_;
goto v___jp_1897_;
}
else
{
lean_object* v___x_1916_; 
v___x_1916_ = lean_unsigned_to_nat(0u);
v___y_1898_ = v___x_1914_;
v___y_1899_ = v___x_1913_;
v___y_1900_ = v___x_1916_;
goto v___jp_1897_;
}
}
}
}
}
else
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1931_; 
v___x_1926_ = lean_nat_add(v___x_1865_, v_size_1867_);
lean_dec(v_size_1867_);
v___x_1927_ = lean_nat_add(v___x_1926_, v_size_1866_);
lean_dec(v___x_1926_);
v___x_1928_ = lean_nat_add(v___x_1865_, v_size_1866_);
v___x_1929_ = lean_nat_add(v___x_1928_, v_size_1884_);
lean_dec(v___x_1928_);
if (v_isShared_1882_ == 0)
{
lean_ctor_set(v___x_1881_, 4, v_impl_1864_);
lean_ctor_set(v___x_1881_, 3, v_r_1871_);
lean_ctor_set(v___x_1881_, 2, v_v_1390_);
lean_ctor_set(v___x_1881_, 1, v_k_1389_);
lean_ctor_set(v___x_1881_, 0, v___x_1929_);
v___x_1931_ = v___x_1881_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1935_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1935_, 3, v_r_1871_);
lean_ctor_set(v_reuseFailAlloc_1935_, 4, v_impl_1864_);
v___x_1931_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
lean_object* v___x_1933_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1931_);
lean_ctor_set(v___x_1394_, 3, v_l_1870_);
lean_ctor_set(v___x_1394_, 2, v_v_1869_);
lean_ctor_set(v___x_1394_, 1, v_k_1868_);
lean_ctor_set(v___x_1394_, 0, v___x_1927_);
v___x_1933_ = v___x_1394_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v___x_1927_);
lean_ctor_set(v_reuseFailAlloc_1934_, 1, v_k_1868_);
lean_ctor_set(v_reuseFailAlloc_1934_, 2, v_v_1869_);
lean_ctor_set(v_reuseFailAlloc_1934_, 3, v_l_1870_);
lean_ctor_set(v_reuseFailAlloc_1934_, 4, v___x_1931_);
v___x_1933_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
return v___x_1933_;
}
}
}
}
}
}
else
{
lean_object* v_size_1942_; lean_object* v___x_1943_; lean_object* v___x_1945_; 
v_size_1942_ = lean_ctor_get(v_impl_1864_, 0);
v___x_1943_ = lean_nat_add(v___x_1865_, v_size_1942_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_impl_1864_);
lean_ctor_set(v___x_1394_, 0, v___x_1943_);
v___x_1945_ = v___x_1394_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v___x_1943_);
lean_ctor_set(v_reuseFailAlloc_1946_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1946_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1946_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1946_, 4, v_impl_1864_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
}
else
{
if (!lean_is_scalar(v_l_1391_))
{
lean_object* v_l_1947_; 
v_l_1947_ = lean_ctor_get(v_l_1391_, 3);
if (!lean_is_scalar(v_l_1947_))
{
lean_object* v_r_1948_; 
lean_inc_ref(v_l_1947_);
v_r_1948_ = lean_ctor_get(v_l_1391_, 4);
lean_inc(v_r_1948_);
if (!lean_is_scalar(v_r_1948_))
{
lean_object* v_size_1949_; lean_object* v_k_1950_; lean_object* v_v_1951_; lean_object* v___x_1953_; uint8_t v_isShared_1954_; uint8_t v_isSharedCheck_1964_; 
v_size_1949_ = lean_ctor_get(v_l_1391_, 0);
v_k_1950_ = lean_ctor_get(v_l_1391_, 1);
v_v_1951_ = lean_ctor_get(v_l_1391_, 2);
v_isSharedCheck_1964_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1964_ == 0)
{
lean_object* v_unused_1965_; lean_object* v_unused_1966_; 
v_unused_1965_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1965_);
v_unused_1966_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1966_);
v___x_1953_ = v_l_1391_;
v_isShared_1954_ = v_isSharedCheck_1964_;
goto v_resetjp_1952_;
}
else
{
lean_inc(v_v_1951_);
lean_inc(v_k_1950_);
lean_inc(v_size_1949_);
lean_dec(v_l_1391_);
v___x_1953_ = lean_box(0);
v_isShared_1954_ = v_isSharedCheck_1964_;
goto v_resetjp_1952_;
}
v_resetjp_1952_:
{
lean_object* v_size_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1959_; 
v_size_1955_ = lean_ctor_get(v_r_1948_, 0);
v___x_1956_ = lean_nat_add(v___x_1865_, v_size_1949_);
lean_dec(v_size_1949_);
v___x_1957_ = lean_nat_add(v___x_1865_, v_size_1955_);
if (v_isShared_1954_ == 0)
{
lean_ctor_set(v___x_1953_, 4, v_impl_1864_);
lean_ctor_set(v___x_1953_, 3, v_r_1948_);
lean_ctor_set(v___x_1953_, 2, v_v_1390_);
lean_ctor_set(v___x_1953_, 1, v_k_1389_);
lean_ctor_set(v___x_1953_, 0, v___x_1957_);
v___x_1959_ = v___x_1953_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v___x_1957_);
lean_ctor_set(v_reuseFailAlloc_1963_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1963_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1963_, 3, v_r_1948_);
lean_ctor_set(v_reuseFailAlloc_1963_, 4, v_impl_1864_);
v___x_1959_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
lean_object* v___x_1961_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1959_);
lean_ctor_set(v___x_1394_, 3, v_l_1947_);
lean_ctor_set(v___x_1394_, 2, v_v_1951_);
lean_ctor_set(v___x_1394_, 1, v_k_1950_);
lean_ctor_set(v___x_1394_, 0, v___x_1956_);
v___x_1961_ = v___x_1394_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v___x_1956_);
lean_ctor_set(v_reuseFailAlloc_1962_, 1, v_k_1950_);
lean_ctor_set(v_reuseFailAlloc_1962_, 2, v_v_1951_);
lean_ctor_set(v_reuseFailAlloc_1962_, 3, v_l_1947_);
lean_ctor_set(v_reuseFailAlloc_1962_, 4, v___x_1959_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
return v___x_1961_;
}
}
}
}
else
{
lean_object* v_k_1967_; lean_object* v_v_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1979_; 
v_k_1967_ = lean_ctor_get(v_l_1391_, 1);
v_v_1968_ = lean_ctor_get(v_l_1391_, 2);
v_isSharedCheck_1979_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1979_ == 0)
{
lean_object* v_unused_1980_; lean_object* v_unused_1981_; lean_object* v_unused_1982_; 
v_unused_1980_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1980_);
v_unused_1981_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1981_);
v_unused_1982_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1982_);
v___x_1970_ = v_l_1391_;
v_isShared_1971_ = v_isSharedCheck_1979_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_v_1968_);
lean_inc(v_k_1967_);
lean_dec(v_l_1391_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1979_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v___x_1972_; lean_object* v___x_1974_; 
v___x_1972_ = lean_unsigned_to_nat(3u);
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 3, v_r_1948_);
lean_ctor_set(v___x_1970_, 2, v_v_1390_);
lean_ctor_set(v___x_1970_, 1, v_k_1389_);
lean_ctor_set(v___x_1970_, 0, v___x_1865_);
v___x_1974_ = v___x_1970_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v___x_1865_);
lean_ctor_set(v_reuseFailAlloc_1978_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1978_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1978_, 3, v_r_1948_);
lean_ctor_set(v_reuseFailAlloc_1978_, 4, v_r_1948_);
v___x_1974_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
lean_object* v___x_1976_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1974_);
lean_ctor_set(v___x_1394_, 3, v_l_1947_);
lean_ctor_set(v___x_1394_, 2, v_v_1968_);
lean_ctor_set(v___x_1394_, 1, v_k_1967_);
lean_ctor_set(v___x_1394_, 0, v___x_1972_);
v___x_1976_ = v___x_1394_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1977_; 
v_reuseFailAlloc_1977_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1977_, 0, v___x_1972_);
lean_ctor_set(v_reuseFailAlloc_1977_, 1, v_k_1967_);
lean_ctor_set(v_reuseFailAlloc_1977_, 2, v_v_1968_);
lean_ctor_set(v_reuseFailAlloc_1977_, 3, v_l_1947_);
lean_ctor_set(v_reuseFailAlloc_1977_, 4, v___x_1974_);
v___x_1976_ = v_reuseFailAlloc_1977_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
return v___x_1976_;
}
}
}
}
}
else
{
lean_object* v_r_1983_; 
v_r_1983_ = lean_ctor_get(v_l_1391_, 4);
lean_inc(v_r_1983_);
if (!lean_is_scalar(v_r_1983_))
{
lean_object* v_k_1984_; lean_object* v_v_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_2008_; 
lean_inc(v_l_1947_);
v_k_1984_ = lean_ctor_get(v_l_1391_, 1);
v_v_1985_ = lean_ctor_get(v_l_1391_, 2);
v_isSharedCheck_2008_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_2008_ == 0)
{
lean_object* v_unused_2009_; lean_object* v_unused_2010_; lean_object* v_unused_2011_; 
v_unused_2009_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_2009_);
v_unused_2010_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_2010_);
v_unused_2011_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_2011_);
v___x_1987_ = v_l_1391_;
v_isShared_1988_ = v_isSharedCheck_2008_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_v_1985_);
lean_inc(v_k_1984_);
lean_dec(v_l_1391_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_2008_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v_k_1989_; lean_object* v_v_1990_; lean_object* v___x_1992_; uint8_t v_isShared_1993_; uint8_t v_isSharedCheck_2004_; 
v_k_1989_ = lean_ctor_get(v_r_1983_, 1);
v_v_1990_ = lean_ctor_get(v_r_1983_, 2);
v_isSharedCheck_2004_ = !lean_is_exclusive(v_r_1983_);
if (v_isSharedCheck_2004_ == 0)
{
lean_object* v_unused_2005_; lean_object* v_unused_2006_; lean_object* v_unused_2007_; 
v_unused_2005_ = lean_ctor_get(v_r_1983_, 4);
lean_dec(v_unused_2005_);
v_unused_2006_ = lean_ctor_get(v_r_1983_, 3);
lean_dec(v_unused_2006_);
v_unused_2007_ = lean_ctor_get(v_r_1983_, 0);
lean_dec(v_unused_2007_);
v___x_1992_ = v_r_1983_;
v_isShared_1993_ = v_isSharedCheck_2004_;
goto v_resetjp_1991_;
}
else
{
lean_inc(v_v_1990_);
lean_inc(v_k_1989_);
lean_dec(v_r_1983_);
v___x_1992_ = lean_box(0);
v_isShared_1993_ = v_isSharedCheck_2004_;
goto v_resetjp_1991_;
}
v_resetjp_1991_:
{
lean_object* v___x_1994_; lean_object* v___x_1996_; 
v___x_1994_ = lean_unsigned_to_nat(3u);
if (v_isShared_1993_ == 0)
{
lean_ctor_set(v___x_1992_, 4, v_l_1947_);
lean_ctor_set(v___x_1992_, 3, v_l_1947_);
lean_ctor_set(v___x_1992_, 2, v_v_1985_);
lean_ctor_set(v___x_1992_, 1, v_k_1984_);
lean_ctor_set(v___x_1992_, 0, v___x_1865_);
v___x_1996_ = v___x_1992_;
goto v_reusejp_1995_;
}
else
{
lean_object* v_reuseFailAlloc_2003_; 
v_reuseFailAlloc_2003_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2003_, 0, v___x_1865_);
lean_ctor_set(v_reuseFailAlloc_2003_, 1, v_k_1984_);
lean_ctor_set(v_reuseFailAlloc_2003_, 2, v_v_1985_);
lean_ctor_set(v_reuseFailAlloc_2003_, 3, v_l_1947_);
lean_ctor_set(v_reuseFailAlloc_2003_, 4, v_l_1947_);
v___x_1996_ = v_reuseFailAlloc_2003_;
goto v_reusejp_1995_;
}
v_reusejp_1995_:
{
lean_object* v___x_1998_; 
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 4, v_l_1947_);
lean_ctor_set(v___x_1987_, 2, v_v_1390_);
lean_ctor_set(v___x_1987_, 1, v_k_1389_);
lean_ctor_set(v___x_1987_, 0, v___x_1865_);
v___x_1998_ = v___x_1987_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v___x_1865_);
lean_ctor_set(v_reuseFailAlloc_2002_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_2002_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_2002_, 3, v_l_1947_);
lean_ctor_set(v_reuseFailAlloc_2002_, 4, v_l_1947_);
v___x_1998_ = v_reuseFailAlloc_2002_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
lean_object* v___x_2000_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1998_);
lean_ctor_set(v___x_1394_, 3, v___x_1996_);
lean_ctor_set(v___x_1394_, 2, v_v_1990_);
lean_ctor_set(v___x_1394_, 1, v_k_1989_);
lean_ctor_set(v___x_1394_, 0, v___x_1994_);
v___x_2000_ = v___x_1394_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v___x_1994_);
lean_ctor_set(v_reuseFailAlloc_2001_, 1, v_k_1989_);
lean_ctor_set(v_reuseFailAlloc_2001_, 2, v_v_1990_);
lean_ctor_set(v_reuseFailAlloc_2001_, 3, v___x_1996_);
lean_ctor_set(v_reuseFailAlloc_2001_, 4, v___x_1998_);
v___x_2000_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
return v___x_2000_;
}
}
}
}
}
}
else
{
lean_object* v___x_2012_; lean_object* v___x_2014_; 
v___x_2012_ = lean_unsigned_to_nat(2u);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_r_1983_);
lean_ctor_set(v___x_1394_, 0, v___x_2012_);
v___x_2014_ = v___x_1394_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2015_; 
v_reuseFailAlloc_2015_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2015_, 0, v___x_2012_);
lean_ctor_set(v_reuseFailAlloc_2015_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_2015_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_2015_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_2015_, 4, v_r_1983_);
v___x_2014_ = v_reuseFailAlloc_2015_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
return v___x_2014_;
}
}
}
}
else
{
lean_object* v___x_2017_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_l_1391_);
lean_ctor_set(v___x_1394_, 0, v___x_1865_);
v___x_2017_ = v___x_1394_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v___x_1865_);
lean_ctor_set(v_reuseFailAlloc_2018_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_2018_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_2018_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_2018_, 4, v_l_1391_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
return v_t_1388_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg___boxed(lean_object* v_k_2021_, lean_object* v_t_2022_){
_start:
{
lean_object* v_res_2023_; 
v_res_2023_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_2021_, v_t_2022_);
lean_dec(v_k_2021_);
return v_res_2023_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(lean_object* v_xs_2024_, lean_object* v_v_2025_, lean_object* v_i_2026_){
_start:
{
lean_object* v___x_2027_; uint8_t v___x_2028_; 
v___x_2027_ = lean_array_get_size(v_xs_2024_);
v___x_2028_ = lean_nat_dec_lt(v_i_2026_, v___x_2027_);
if (v___x_2028_ == 0)
{
lean_object* v___x_2029_; 
lean_dec(v_i_2026_);
v___x_2029_ = lean_box(0);
return v___x_2029_;
}
else
{
lean_object* v___x_2030_; uint8_t v___x_2031_; 
v___x_2030_ = lean_array_fget_borrowed(v_xs_2024_, v_i_2026_);
v___x_2031_ = l_Lean_instBEqFVarId_beq(v___x_2030_, v_v_2025_);
if (v___x_2031_ == 0)
{
lean_object* v___x_2032_; lean_object* v___x_2033_; 
v___x_2032_ = lean_unsigned_to_nat(1u);
v___x_2033_ = lean_nat_add(v_i_2026_, v___x_2032_);
lean_dec(v_i_2026_);
v_i_2026_ = v___x_2033_;
goto _start;
}
else
{
lean_object* v___x_2035_; 
v___x_2035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2035_, 0, v_i_2026_);
return v___x_2035_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_xs_2036_, lean_object* v_v_2037_, lean_object* v_i_2038_){
_start:
{
lean_object* v_res_2039_; 
v_res_2039_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(v_xs_2036_, v_v_2037_, v_i_2038_);
lean_dec(v_v_2037_);
lean_dec_ref(v_xs_2036_);
return v_res_2039_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(lean_object* v_xs_2040_, lean_object* v_v_2041_){
_start:
{
lean_object* v___x_2042_; lean_object* v___x_2043_; 
v___x_2042_ = lean_unsigned_to_nat(0u);
v___x_2043_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(v_xs_2040_, v_v_2041_, v___x_2042_);
return v___x_2043_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1___boxed(lean_object* v_xs_2044_, lean_object* v_v_2045_){
_start:
{
lean_object* v_res_2046_; 
v_res_2046_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(v_xs_2044_, v_v_2045_);
lean_dec(v_v_2045_);
lean_dec_ref(v_xs_2044_);
return v_res_2046_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(lean_object* v_x_2047_, size_t v_x_2048_, lean_object* v_x_2049_){
_start:
{
if (lean_ptr_tag(v_x_2047_) == 0)
{
lean_object* v_es_2050_; lean_object* v___x_2051_; size_t v___x_2052_; size_t v___x_2053_; lean_object* v_j_2054_; lean_object* v_entry_2055_; 
v_es_2050_ = lean_ctor_get(v_x_2047_, 0);
v___x_2051_ = lean_box(2);
v___x_2052_ = ((size_t)31ULL);
v___x_2053_ = lean_usize_land(v_x_2048_, v___x_2052_);
v_j_2054_ = lean_usize_to_nat(v___x_2053_);
v_entry_2055_ = lean_array_get(v___x_2051_, v_es_2050_, v_j_2054_);
switch(lean_obj_tag(v_entry_2055_))
{
case 0:
{
lean_object* v_key_2056_; uint8_t v___x_2057_; 
v_key_2056_ = lean_ctor_get(v_entry_2055_, 0);
lean_inc(v_key_2056_);
lean_dec_ref_known(v_entry_2055_, 2);
v___x_2057_ = l_Lean_instBEqFVarId_beq(v_x_2049_, v_key_2056_);
lean_dec(v_key_2056_);
if (v___x_2057_ == 0)
{
lean_dec(v_j_2054_);
return v_x_2047_;
}
else
{
lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2065_; 
lean_inc_ref(v_es_2050_);
v_isSharedCheck_2065_ = !lean_is_exclusive(v_x_2047_);
if (v_isSharedCheck_2065_ == 0)
{
lean_object* v_unused_2066_; 
v_unused_2066_ = lean_ctor_get(v_x_2047_, 0);
lean_dec(v_unused_2066_);
v___x_2059_ = v_x_2047_;
v_isShared_2060_ = v_isSharedCheck_2065_;
goto v_resetjp_2058_;
}
else
{
lean_dec(v_x_2047_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2065_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v___x_2061_; lean_object* v___x_2063_; 
v___x_2061_ = lean_array_set(v_es_2050_, v_j_2054_, v___x_2051_);
lean_dec(v_j_2054_);
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 0, v___x_2061_);
v___x_2063_ = v___x_2059_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2064_; 
v_reuseFailAlloc_2064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2064_, 0, v___x_2061_);
v___x_2063_ = v_reuseFailAlloc_2064_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
return v___x_2063_;
}
}
}
}
case 1:
{
lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2101_; 
lean_inc_ref(v_es_2050_);
v_isSharedCheck_2101_ = !lean_is_exclusive(v_x_2047_);
if (v_isSharedCheck_2101_ == 0)
{
lean_object* v_unused_2102_; 
v_unused_2102_ = lean_ctor_get(v_x_2047_, 0);
lean_dec(v_unused_2102_);
v___x_2068_ = v_x_2047_;
v_isShared_2069_ = v_isSharedCheck_2101_;
goto v_resetjp_2067_;
}
else
{
lean_dec(v_x_2047_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2101_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v_node_2070_; lean_object* v___x_2072_; uint8_t v_isShared_2073_; uint8_t v_isSharedCheck_2100_; 
v_node_2070_ = lean_ctor_get(v_entry_2055_, 0);
v_isSharedCheck_2100_ = !lean_is_exclusive(v_entry_2055_);
if (v_isSharedCheck_2100_ == 0)
{
v___x_2072_ = v_entry_2055_;
v_isShared_2073_ = v_isSharedCheck_2100_;
goto v_resetjp_2071_;
}
else
{
lean_inc(v_node_2070_);
lean_dec(v_entry_2055_);
v___x_2072_ = lean_box(0);
v_isShared_2073_ = v_isSharedCheck_2100_;
goto v_resetjp_2071_;
}
v_resetjp_2071_:
{
size_t v___x_2074_; lean_object* v_entries_2075_; size_t v___x_2076_; lean_object* v_newNode_2077_; lean_object* v___x_2078_; 
v___x_2074_ = ((size_t)5ULL);
v_entries_2075_ = lean_array_set(v_es_2050_, v_j_2054_, v___x_2051_);
v___x_2076_ = lean_usize_shift_right(v_x_2048_, v___x_2074_);
v_newNode_2077_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_node_2070_, v___x_2076_, v_x_2049_);
lean_inc_ref(v_newNode_2077_);
v___x_2078_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_2077_);
if (!lean_is_scalar(v___x_2078_))
{
lean_object* v_val_2086_; lean_object* v_fst_2087_; lean_object* v_snd_2088_; lean_object* v___x_2090_; uint8_t v_isShared_2091_; uint8_t v_isSharedCheck_2099_; 
lean_dec_ref(v_newNode_2077_);
lean_del_object(v___x_2072_);
v_val_2086_ = lean_ctor_get(v___x_2078_, 0);
lean_inc(v_val_2086_);
lean_dec_ref_known(v___x_2078_, 1);
v_fst_2087_ = lean_ctor_get(v_val_2086_, 0);
v_snd_2088_ = lean_ctor_get(v_val_2086_, 1);
v_isSharedCheck_2099_ = !lean_is_exclusive(v_val_2086_);
if (v_isSharedCheck_2099_ == 0)
{
v___x_2090_ = v_val_2086_;
v_isShared_2091_ = v_isSharedCheck_2099_;
goto v_resetjp_2089_;
}
else
{
lean_inc(v_snd_2088_);
lean_inc(v_fst_2087_);
lean_dec(v_val_2086_);
v___x_2090_ = lean_box(0);
v_isShared_2091_ = v_isSharedCheck_2099_;
goto v_resetjp_2089_;
}
v_resetjp_2089_:
{
lean_object* v___x_2093_; 
if (v_isShared_2091_ == 0)
{
v___x_2093_ = v___x_2090_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v_fst_2087_);
lean_ctor_set(v_reuseFailAlloc_2098_, 1, v_snd_2088_);
v___x_2093_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2092_;
}
v_reusejp_2092_:
{
lean_object* v___x_2094_; lean_object* v___x_2096_; 
v___x_2094_ = lean_array_set(v_entries_2075_, v_j_2054_, v___x_2093_);
lean_dec(v_j_2054_);
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 0, v___x_2094_);
v___x_2096_ = v___x_2068_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v___x_2094_);
v___x_2096_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
return v___x_2096_;
}
}
}
}
else
{
lean_object* v___x_2080_; 
if (v_isShared_2073_ == 0)
{
lean_ctor_set(v___x_2072_, 0, v_newNode_2077_);
v___x_2080_ = v___x_2072_;
goto v_reusejp_2079_;
}
else
{
lean_object* v_reuseFailAlloc_2085_; 
v_reuseFailAlloc_2085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2085_, 0, v_newNode_2077_);
v___x_2080_ = v_reuseFailAlloc_2085_;
goto v_reusejp_2079_;
}
v_reusejp_2079_:
{
lean_object* v___x_2081_; lean_object* v___x_2083_; 
v___x_2081_ = lean_array_set(v_entries_2075_, v_j_2054_, v___x_2080_);
lean_dec(v_j_2054_);
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 0, v___x_2081_);
v___x_2083_ = v___x_2068_;
goto v_reusejp_2082_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v___x_2081_);
v___x_2083_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2082_;
}
v_reusejp_2082_:
{
return v___x_2083_;
}
}
}
}
}
}
case 2:
{
lean_dec(v_j_2054_);
return v_x_2047_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2103_; lean_object* v_vs_2104_; lean_object* v___x_2106_; uint8_t v_isShared_2107_; uint8_t v_isSharedCheck_2118_; 
v_ks_2103_ = lean_ctor_get(v_x_2047_, 0);
v_vs_2104_ = lean_ctor_get(v_x_2047_, 1);
v_isSharedCheck_2118_ = !lean_is_exclusive(v_x_2047_);
if (v_isSharedCheck_2118_ == 0)
{
v___x_2106_ = v_x_2047_;
v_isShared_2107_ = v_isSharedCheck_2118_;
goto v_resetjp_2105_;
}
else
{
lean_inc(v_vs_2104_);
lean_inc(v_ks_2103_);
lean_dec(v_x_2047_);
v___x_2106_ = lean_box(0);
v_isShared_2107_ = v_isSharedCheck_2118_;
goto v_resetjp_2105_;
}
v_resetjp_2105_:
{
lean_object* v___x_2108_; 
v___x_2108_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(v_ks_2103_, v_x_2049_);
if (!lean_is_scalar(v___x_2108_))
{
lean_object* v_val_2112_; lean_object* v_keys_x27_2113_; lean_object* v_vals_x27_2114_; lean_object* v___x_2116_; 
v_val_2112_ = lean_ctor_get(v___x_2108_, 0);
lean_inc_n(v_val_2112_, 2);
lean_dec_ref_known(v___x_2108_, 1);
v_keys_x27_2113_ = l_Array_eraseIdx___redArg(v_ks_2103_, v_val_2112_);
v_vals_x27_2114_ = l_Array_eraseIdx___redArg(v_vs_2104_, v_val_2112_);
if (v_isShared_2107_ == 0)
{
lean_ctor_set(v___x_2106_, 1, v_vals_x27_2114_);
lean_ctor_set(v___x_2106_, 0, v_keys_x27_2113_);
v___x_2116_ = v___x_2106_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2117_; 
v_reuseFailAlloc_2117_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2117_, 0, v_keys_x27_2113_);
lean_ctor_set(v_reuseFailAlloc_2117_, 1, v_vals_x27_2114_);
v___x_2116_ = v_reuseFailAlloc_2117_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
return v___x_2116_;
}
}
else
{
lean_object* v___x_2110_; 
if (v_isShared_2107_ == 0)
{
v___x_2110_ = v___x_2106_;
goto v_reusejp_2109_;
}
else
{
lean_object* v_reuseFailAlloc_2111_; 
v_reuseFailAlloc_2111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2111_, 0, v_ks_2103_);
lean_ctor_set(v_reuseFailAlloc_2111_, 1, v_vs_2104_);
v___x_2110_ = v_reuseFailAlloc_2111_;
goto v_reusejp_2109_;
}
v_reusejp_2109_:
{
return v___x_2110_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg___boxed(lean_object* v_x_2119_, lean_object* v_x_2120_, lean_object* v_x_2121_){
_start:
{
size_t v_x_2586__boxed_2122_; lean_object* v_res_2123_; 
v_x_2586__boxed_2122_ = lean_unbox_usize(v_x_2120_);
lean_dec(v_x_2120_);
v_res_2123_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2119_, v_x_2586__boxed_2122_, v_x_2121_);
lean_dec(v_x_2121_);
return v_res_2123_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(lean_object* v_x_2124_, lean_object* v_x_2125_){
_start:
{
uint64_t v___x_2126_; size_t v_h_2127_; lean_object* v___x_2128_; 
v___x_2126_ = l_Lean_instHashableFVarId_hash(v_x_2125_);
v_h_2127_ = lean_uint64_to_usize(v___x_2126_);
v___x_2128_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2124_, v_h_2127_, v_x_2125_);
return v___x_2128_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg___boxed(lean_object* v_x_2129_, lean_object* v_x_2130_){
_start:
{
lean_object* v_res_2131_; 
v_res_2131_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_x_2129_, v_x_2130_);
lean_dec(v_x_2130_);
return v_res_2131_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase(lean_object* v_lctx_2132_, lean_object* v_fvarId_2133_){
_start:
{
lean_object* v_fvarIdToDecl_2134_; lean_object* v_decls_2135_; lean_object* v_auxDeclToFullName_2136_; lean_object* v___x_2137_; 
v_fvarIdToDecl_2134_ = lean_ctor_get(v_lctx_2132_, 0);
v_decls_2135_ = lean_ctor_get(v_lctx_2132_, 1);
v_auxDeclToFullName_2136_ = lean_ctor_get(v_lctx_2132_, 2);
v___x_2137_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_2134_, v_fvarId_2133_);
if (!lean_is_scalar(v___x_2137_))
{
lean_object* v___x_2139_; uint8_t v_isShared_2140_; uint8_t v_isSharedCheck_2157_; 
lean_inc(v_auxDeclToFullName_2136_);
lean_inc_ref(v_decls_2135_);
lean_inc_ref(v_fvarIdToDecl_2134_);
v_isSharedCheck_2157_ = !lean_is_exclusive(v_lctx_2132_);
if (v_isSharedCheck_2157_ == 0)
{
lean_object* v_unused_2158_; lean_object* v_unused_2159_; lean_object* v_unused_2160_; 
v_unused_2158_ = lean_ctor_get(v_lctx_2132_, 2);
lean_dec(v_unused_2158_);
v_unused_2159_ = lean_ctor_get(v_lctx_2132_, 1);
lean_dec(v_unused_2159_);
v_unused_2160_ = lean_ctor_get(v_lctx_2132_, 0);
lean_dec(v_unused_2160_);
v___x_2139_ = v_lctx_2132_;
v_isShared_2140_ = v_isSharedCheck_2157_;
goto v_resetjp_2138_;
}
else
{
lean_dec(v_lctx_2132_);
v___x_2139_ = lean_box(0);
v_isShared_2140_ = v_isSharedCheck_2157_;
goto v_resetjp_2138_;
}
v_resetjp_2138_:
{
lean_object* v_val_2141_; lean_object* v___x_2142_; lean_object* v___y_2144_; lean_object* v_index_2156_; 
v_val_2141_ = lean_ctor_get(v___x_2137_, 0);
lean_inc(v_val_2141_);
lean_dec_ref_known(v___x_2137_, 1);
v___x_2142_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_fvarIdToDecl_2134_, v_fvarId_2133_);
v_index_2156_ = lean_ctor_get(v_val_2141_, 0);
lean_inc(v_index_2156_);
v___y_2144_ = v_index_2156_;
goto v___jp_2143_;
v___jp_2143_:
{
lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; uint8_t v___x_2148_; 
v___x_2145_ = lean_box(0);
v___x_2146_ = l_Lean_PersistentArray_set___redArg(v_decls_2135_, v___y_2144_, v___x_2145_);
lean_dec(v___y_2144_);
v___x_2147_ = l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(v___x_2146_);
v___x_2148_ = l_Lean_LocalDecl_isAuxDecl(v_val_2141_);
lean_dec(v_val_2141_);
if (v___x_2148_ == 0)
{
lean_object* v___x_2150_; 
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 1, v___x_2147_);
lean_ctor_set(v___x_2139_, 0, v___x_2142_);
v___x_2150_ = v___x_2139_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2151_; 
v_reuseFailAlloc_2151_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2151_, 0, v___x_2142_);
lean_ctor_set(v_reuseFailAlloc_2151_, 1, v___x_2147_);
lean_ctor_set(v_reuseFailAlloc_2151_, 2, v_auxDeclToFullName_2136_);
v___x_2150_ = v_reuseFailAlloc_2151_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
return v___x_2150_;
}
}
else
{
lean_object* v___x_2152_; lean_object* v___x_2154_; 
v___x_2152_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_fvarId_2133_, v_auxDeclToFullName_2136_);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 2, v___x_2152_);
lean_ctor_set(v___x_2139_, 1, v___x_2147_);
lean_ctor_set(v___x_2139_, 0, v___x_2142_);
v___x_2154_ = v___x_2139_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v___x_2142_);
lean_ctor_set(v_reuseFailAlloc_2155_, 1, v___x_2147_);
lean_ctor_set(v_reuseFailAlloc_2155_, 2, v___x_2152_);
v___x_2154_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
return v___x_2154_;
}
}
}
}
}
else
{
return v_lctx_2132_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase___boxed(lean_object* v_lctx_2161_, lean_object* v_fvarId_2162_){
_start:
{
lean_object* v_res_2163_; 
v_res_2163_ = l_Lean_LocalContext_erase(v_lctx_2161_, v_fvarId_2162_);
lean_dec(v_fvarId_2162_);
return v_res_2163_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(lean_object* v_00_u03b2_2164_, lean_object* v_x_2165_, lean_object* v_x_2166_){
_start:
{
lean_object* v___x_2167_; 
v___x_2167_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_x_2165_, v_x_2166_);
return v___x_2167_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___boxed(lean_object* v_00_u03b2_2168_, lean_object* v_x_2169_, lean_object* v_x_2170_){
_start:
{
lean_object* v_res_2171_; 
v_res_2171_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(v_00_u03b2_2168_, v_x_2169_, v_x_2170_);
lean_dec(v_x_2170_);
return v_res_2171_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(lean_object* v_00_u03b2_2172_, lean_object* v_k_2173_, lean_object* v_t_2174_, lean_object* v_h_2175_){
_start:
{
lean_object* v___x_2176_; 
v___x_2176_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_2173_, v_t_2174_);
return v___x_2176_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___boxed(lean_object* v_00_u03b2_2177_, lean_object* v_k_2178_, lean_object* v_t_2179_, lean_object* v_h_2180_){
_start:
{
lean_object* v_res_2181_; 
v_res_2181_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(v_00_u03b2_2177_, v_k_2178_, v_t_2179_, v_h_2180_);
lean_dec(v_k_2178_);
return v_res_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(lean_object* v_00_u03b2_2182_, lean_object* v_x_2183_, size_t v_x_2184_, lean_object* v_x_2185_){
_start:
{
lean_object* v___x_2186_; 
v___x_2186_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2183_, v_x_2184_, v_x_2185_);
return v___x_2186_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2187_, lean_object* v_x_2188_, lean_object* v_x_2189_, lean_object* v_x_2190_){
_start:
{
size_t v_x_2808__boxed_2191_; lean_object* v_res_2192_; 
v_x_2808__boxed_2191_ = lean_unbox_usize(v_x_2189_);
lean_dec(v_x_2189_);
v_res_2192_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(v_00_u03b2_2187_, v_x_2188_, v_x_2808__boxed_2191_, v_x_2190_);
lean_dec(v_x_2190_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_pop(lean_object* v_lctx_2193_){
_start:
{
lean_object* v_decls_2194_; lean_object* v_fvarIdToDecl_2195_; lean_object* v_auxDeclToFullName_2196_; lean_object* v_size_2197_; lean_object* v___x_2198_; uint8_t v___x_2199_; 
v_decls_2194_ = lean_ctor_get(v_lctx_2193_, 1);
v_fvarIdToDecl_2195_ = lean_ctor_get(v_lctx_2193_, 0);
v_auxDeclToFullName_2196_ = lean_ctor_get(v_lctx_2193_, 2);
v_size_2197_ = lean_ctor_get(v_decls_2194_, 2);
v___x_2198_ = lean_unsigned_to_nat(0u);
v___x_2199_ = lean_nat_dec_eq(v_size_2197_, v___x_2198_);
if (v___x_2199_ == 0)
{
lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; 
v___x_2200_ = lean_box(0);
v___x_2201_ = lean_unsigned_to_nat(1u);
v___x_2202_ = lean_nat_sub(v_size_2197_, v___x_2201_);
v___x_2203_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2200_, v_decls_2194_, v___x_2202_);
lean_dec(v___x_2202_);
if (!lean_is_scalar(v___x_2203_))
{
lean_object* v___x_2205_; uint8_t v_isShared_2206_; uint8_t v_isSharedCheck_2222_; 
lean_inc(v_auxDeclToFullName_2196_);
lean_inc_ref(v_fvarIdToDecl_2195_);
lean_inc_ref(v_decls_2194_);
v_isSharedCheck_2222_ = !lean_is_exclusive(v_lctx_2193_);
if (v_isSharedCheck_2222_ == 0)
{
lean_object* v_unused_2223_; lean_object* v_unused_2224_; lean_object* v_unused_2225_; 
v_unused_2223_ = lean_ctor_get(v_lctx_2193_, 2);
lean_dec(v_unused_2223_);
v_unused_2224_ = lean_ctor_get(v_lctx_2193_, 1);
lean_dec(v_unused_2224_);
v_unused_2225_ = lean_ctor_get(v_lctx_2193_, 0);
lean_dec(v_unused_2225_);
v___x_2205_ = v_lctx_2193_;
v_isShared_2206_ = v_isSharedCheck_2222_;
goto v_resetjp_2204_;
}
else
{
lean_dec(v_lctx_2193_);
v___x_2205_ = lean_box(0);
v_isShared_2206_ = v_isSharedCheck_2222_;
goto v_resetjp_2204_;
}
v_resetjp_2204_:
{
lean_object* v_val_2207_; lean_object* v___y_2209_; lean_object* v_fvarId_2221_; 
v_val_2207_ = lean_ctor_get(v___x_2203_, 0);
lean_inc(v_val_2207_);
lean_dec_ref_known(v___x_2203_, 1);
v_fvarId_2221_ = lean_ctor_get(v_val_2207_, 1);
lean_inc(v_fvarId_2221_);
v___y_2209_ = v_fvarId_2221_;
goto v___jp_2208_;
v___jp_2208_:
{
lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; uint8_t v___x_2213_; 
v___x_2210_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_fvarIdToDecl_2195_, v___y_2209_);
v___x_2211_ = l_Lean_PersistentArray_pop___redArg(v_decls_2194_);
v___x_2212_ = l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(v___x_2211_);
v___x_2213_ = l_Lean_LocalDecl_isAuxDecl(v_val_2207_);
lean_dec(v_val_2207_);
if (v___x_2213_ == 0)
{
lean_object* v___x_2215_; 
lean_dec(v___y_2209_);
if (v_isShared_2206_ == 0)
{
lean_ctor_set(v___x_2205_, 1, v___x_2212_);
lean_ctor_set(v___x_2205_, 0, v___x_2210_);
v___x_2215_ = v___x_2205_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v___x_2210_);
lean_ctor_set(v_reuseFailAlloc_2216_, 1, v___x_2212_);
lean_ctor_set(v_reuseFailAlloc_2216_, 2, v_auxDeclToFullName_2196_);
v___x_2215_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
return v___x_2215_;
}
}
else
{
lean_object* v___x_2217_; lean_object* v___x_2219_; 
v___x_2217_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v___y_2209_, v_auxDeclToFullName_2196_);
lean_dec(v___y_2209_);
if (v_isShared_2206_ == 0)
{
lean_ctor_set(v___x_2205_, 2, v___x_2217_);
lean_ctor_set(v___x_2205_, 1, v___x_2212_);
lean_ctor_set(v___x_2205_, 0, v___x_2210_);
v___x_2219_ = v___x_2205_;
goto v_reusejp_2218_;
}
else
{
lean_object* v_reuseFailAlloc_2220_; 
v_reuseFailAlloc_2220_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2220_, 0, v___x_2210_);
lean_ctor_set(v_reuseFailAlloc_2220_, 1, v___x_2212_);
lean_ctor_set(v_reuseFailAlloc_2220_, 2, v___x_2217_);
v___x_2219_ = v_reuseFailAlloc_2220_;
goto v_reusejp_2218_;
}
v_reusejp_2218_:
{
return v___x_2219_;
}
}
}
}
}
else
{
return v_lctx_2193_;
}
}
else
{
return v_lctx_2193_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(lean_object* v_userName_2226_, lean_object* v_as_2227_, lean_object* v_i_2228_){
_start:
{
lean_object* v_zero_2229_; uint8_t v_isZero_2230_; 
v_zero_2229_ = lean_unsigned_to_nat(0u);
v_isZero_2230_ = lean_nat_dec_eq(v_i_2228_, v_zero_2229_);
if (v_isZero_2230_ == 1)
{
lean_object* v___x_2231_; 
lean_dec(v_i_2228_);
v___x_2231_ = lean_box(0);
return v___x_2231_;
}
else
{
lean_object* v_one_2232_; lean_object* v_n_2233_; lean_object* v___x_2234_; lean_object* v___y_2236_; 
v_one_2232_ = lean_unsigned_to_nat(1u);
v_n_2233_ = lean_nat_sub(v_i_2228_, v_one_2232_);
lean_dec(v_i_2228_);
v___x_2234_ = lean_array_fget_borrowed(v_as_2227_, v_n_2233_);
if (!lean_is_scalar(v___x_2234_))
{
lean_object* v_val_2240_; lean_object* v_userName_2241_; 
v_val_2240_ = lean_ctor_get(v___x_2234_, 0);
v_userName_2241_ = lean_ctor_get(v_val_2240_, 2);
v___y_2236_ = v_userName_2241_;
goto v___jp_2235_;
}
else
{
v_i_2228_ = v_n_2233_;
goto _start;
}
v___jp_2235_:
{
uint8_t v___x_2237_; 
v___x_2237_ = lean_name_eq(v___y_2236_, v_userName_2226_);
if (v___x_2237_ == 0)
{
v_i_2228_ = v_n_2233_;
goto _start;
}
else
{
lean_dec(v_n_2233_);
lean_inc(v___x_2234_);
return v___x_2234_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_userName_2242_, lean_object* v_as_2243_, lean_object* v_i_2244_){
_start:
{
lean_object* v_res_2245_; 
v_res_2245_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2242_, v_as_2243_, v_i_2244_);
lean_dec_ref(v_as_2243_);
lean_dec(v_userName_2242_);
return v_res_2245_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(lean_object* v_userName_2246_, lean_object* v_as_2247_, lean_object* v_i_2248_){
_start:
{
lean_object* v_zero_2249_; uint8_t v_isZero_2250_; 
v_zero_2249_ = lean_unsigned_to_nat(0u);
v_isZero_2250_ = lean_nat_dec_eq(v_i_2248_, v_zero_2249_);
if (v_isZero_2250_ == 1)
{
lean_object* v___x_2251_; 
lean_dec(v_i_2248_);
v___x_2251_ = lean_box(0);
return v___x_2251_;
}
else
{
lean_object* v_one_2252_; lean_object* v_n_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v_one_2252_ = lean_unsigned_to_nat(1u);
v_n_2253_ = lean_nat_sub(v_i_2248_, v_one_2252_);
lean_dec(v_i_2248_);
v___x_2254_ = lean_array_fget_borrowed(v_as_2247_, v_n_2253_);
v___x_2255_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2246_, v___x_2254_);
if (!lean_is_scalar(v___x_2255_))
{
lean_dec(v_n_2253_);
return v___x_2255_;
}
else
{
v_i_2248_ = v_n_2253_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(lean_object* v_userName_2257_, lean_object* v_x_2258_){
_start:
{
if (lean_ptr_tag(v_x_2258_) == 0)
{
lean_object* v_cs_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v_cs_2259_ = lean_ctor_get(v_x_2258_, 0);
v___x_2260_ = lean_array_get_size(v_cs_2259_);
v___x_2261_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2257_, v_cs_2259_, v___x_2260_);
return v___x_2261_;
}
else
{
lean_object* v_vs_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; 
v_vs_2262_ = lean_ctor_get(v_x_2258_, 0);
v___x_2263_ = lean_array_get_size(v_vs_2262_);
v___x_2264_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2257_, v_vs_2262_, v___x_2263_);
return v___x_2264_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1___boxed(lean_object* v_userName_2265_, lean_object* v_x_2266_){
_start:
{
lean_object* v_res_2267_; 
v_res_2267_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2265_, v_x_2266_);
lean_dec_ref(v_x_2266_);
lean_dec(v_userName_2265_);
return v_res_2267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_userName_2268_, lean_object* v_as_2269_, lean_object* v_i_2270_){
_start:
{
lean_object* v_res_2271_; 
v_res_2271_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2268_, v_as_2269_, v_i_2270_);
lean_dec_ref(v_as_2269_);
lean_dec(v_userName_2268_);
return v_res_2271_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(lean_object* v_userName_2272_, lean_object* v_t_2273_){
_start:
{
lean_object* v_root_2274_; lean_object* v_tail_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; 
v_root_2274_ = lean_ctor_get(v_t_2273_, 0);
v_tail_2275_ = lean_ctor_get(v_t_2273_, 1);
v___x_2276_ = lean_array_get_size(v_tail_2275_);
v___x_2277_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2272_, v_tail_2275_, v___x_2276_);
if (!lean_is_scalar(v___x_2277_))
{
return v___x_2277_;
}
else
{
lean_object* v___x_2278_; 
v___x_2278_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2272_, v_root_2274_);
return v___x_2278_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0___boxed(lean_object* v_userName_2279_, lean_object* v_t_2280_){
_start:
{
lean_object* v_res_2281_; 
v_res_2281_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(v_userName_2279_, v_t_2280_);
lean_dec_ref(v_t_2280_);
lean_dec(v_userName_2279_);
return v_res_2281_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f(lean_object* v_lctx_2282_, lean_object* v_userName_2283_){
_start:
{
lean_object* v_decls_2284_; lean_object* v___x_2285_; 
v_decls_2284_ = lean_ctor_get(v_lctx_2282_, 1);
v___x_2285_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(v_userName_2283_, v_decls_2284_);
return v___x_2285_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f___boxed(lean_object* v_lctx_2286_, lean_object* v_userName_2287_){
_start:
{
lean_object* v_res_2288_; 
v_res_2288_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2286_, v_userName_2287_);
lean_dec(v_userName_2287_);
lean_dec_ref(v_lctx_2286_);
return v_res_2288_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(lean_object* v_userName_2289_, lean_object* v_as_2290_, lean_object* v_i_2291_, lean_object* v_a_2292_){
_start:
{
lean_object* v___x_2293_; 
v___x_2293_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2289_, v_as_2290_, v_i_2291_);
return v___x_2293_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___boxed(lean_object* v_userName_2294_, lean_object* v_as_2295_, lean_object* v_i_2296_, lean_object* v_a_2297_){
_start:
{
lean_object* v_res_2298_; 
v_res_2298_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(v_userName_2294_, v_as_2295_, v_i_2296_, v_a_2297_);
lean_dec_ref(v_as_2295_);
lean_dec(v_userName_2294_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(lean_object* v_userName_2299_, lean_object* v_as_2300_, lean_object* v_i_2301_, lean_object* v_a_2302_){
_start:
{
lean_object* v___x_2303_; 
v___x_2303_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2299_, v_as_2300_, v_i_2301_);
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___boxed(lean_object* v_userName_2304_, lean_object* v_as_2305_, lean_object* v_i_2306_, lean_object* v_a_2307_){
_start:
{
lean_object* v_res_2308_; 
v_res_2308_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(v_userName_2304_, v_as_2305_, v_i_2306_, v_a_2307_);
lean_dec_ref(v_as_2305_);
lean_dec(v_userName_2304_);
return v_res_2308_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21(lean_object* v_lctx_2312_, lean_object* v_userName_2313_){
_start:
{
lean_object* v___x_2314_; 
v___x_2314_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2312_, v_userName_2313_);
if (!lean_is_scalar(v___x_2314_))
{
lean_object* v_val_2327_; 
lean_dec(v_userName_2313_);
v_val_2327_ = lean_ctor_get(v___x_2314_, 0);
lean_inc(v_val_2327_);
lean_dec_ref_known(v___x_2314_, 1);
return v_val_2327_;
}
else
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; uint8_t v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; 
v___x_2315_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_2316_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__0));
v___x_2317_ = lean_unsigned_to_nat(419u);
v___x_2318_ = lean_unsigned_to_nat(17u);
v___x_2319_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__1));
v___x_2320_ = 1;
v___x_2321_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_userName_2313_, v___x_2320_);
v___x_2322_ = lean_string_append(v___x_2319_, v___x_2321_);
lean_dec_ref(v___x_2321_);
v___x_2323_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__2));
v___x_2324_ = lean_string_append(v___x_2322_, v___x_2323_);
v___x_2325_ = l_mkPanicMessageWithDecl(v___x_2315_, v___x_2316_, v___x_2317_, v___x_2318_, v___x_2324_);
lean_dec_ref(v___x_2324_);
v___x_2326_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_2325_);
return v___x_2326_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21___boxed(lean_object* v_lctx_2328_, lean_object* v_userName_2329_){
_start:
{
lean_object* v_res_2330_; 
v_res_2330_ = l_Lean_LocalContext_getFromUserName_x21(v_lctx_2328_, v_userName_2329_);
lean_dec_ref(v_lctx_2328_);
return v_res_2330_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_usesUserName(lean_object* v_lctx_2331_, lean_object* v_userName_2332_){
_start:
{
lean_object* v___x_2333_; 
v___x_2333_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2331_, v_userName_2332_);
if (!lean_is_scalar(v___x_2333_))
{
uint8_t v___x_2335_; 
lean_dec_ref_known(v___x_2333_, 1);
v___x_2335_ = 1;
return v___x_2335_;
}
else
{
uint8_t v___x_2334_; 
v___x_2334_ = 0;
return v___x_2334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_usesUserName___boxed(lean_object* v_lctx_2336_, lean_object* v_userName_2337_){
_start:
{
uint8_t v_res_2338_; lean_object* v_r_2339_; 
v_res_2338_ = l_Lean_LocalContext_usesUserName(v_lctx_2336_, v_userName_2337_);
lean_dec(v_userName_2337_);
lean_dec_ref(v_lctx_2336_);
v_r_2339_ = lean_box(v_res_2338_);
return v_r_2339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(lean_object* v_lctx_2340_, lean_object* v_suggestion_2341_, lean_object* v_i_2342_){
_start:
{
lean_object* v_curr_2343_; uint8_t v___x_2344_; 
lean_inc(v_i_2342_);
lean_inc(v_suggestion_2341_);
v_curr_2343_ = lean_name_append_index_after(v_suggestion_2341_, v_i_2342_);
v___x_2344_ = l_Lean_LocalContext_usesUserName(v_lctx_2340_, v_curr_2343_);
if (v___x_2344_ == 0)
{
lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
lean_dec(v_suggestion_2341_);
v___x_2345_ = lean_unsigned_to_nat(1u);
v___x_2346_ = lean_nat_add(v_i_2342_, v___x_2345_);
lean_dec(v_i_2342_);
v___x_2347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2347_, 0, v_curr_2343_);
lean_ctor_set(v___x_2347_, 1, v___x_2346_);
return v___x_2347_;
}
else
{
lean_object* v___x_2348_; lean_object* v___x_2349_; 
lean_dec(v_curr_2343_);
v___x_2348_ = lean_unsigned_to_nat(1u);
v___x_2349_ = lean_nat_add(v_i_2342_, v___x_2348_);
lean_dec(v_i_2342_);
v_i_2342_ = v___x_2349_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux___boxed(lean_object* v_lctx_2351_, lean_object* v_suggestion_2352_, lean_object* v_i_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(v_lctx_2351_, v_suggestion_2352_, v_i_2353_);
lean_dec_ref(v_lctx_2351_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName(lean_object* v_lctx_2355_, lean_object* v_suggestion_2356_){
_start:
{
lean_object* v_suggestion_2357_; uint8_t v___x_2358_; 
v_suggestion_2357_ = l_Lean_Name_eraseMacroScopes(v_suggestion_2356_);
v___x_2358_ = l_Lean_LocalContext_usesUserName(v_lctx_2355_, v_suggestion_2357_);
if (v___x_2358_ == 0)
{
return v_suggestion_2357_;
}
else
{
lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v_fst_2361_; 
v___x_2359_ = lean_unsigned_to_nat(1u);
v___x_2360_ = l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(v_lctx_2355_, v_suggestion_2357_, v___x_2359_);
v_fst_2361_ = lean_ctor_get(v___x_2360_, 0);
lean_inc(v_fst_2361_);
lean_dec_ref(v___x_2360_);
return v_fst_2361_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName___boxed(lean_object* v_lctx_2362_, lean_object* v_suggestion_2363_){
_start:
{
lean_object* v_res_2364_; 
v_res_2364_ = l_Lean_LocalContext_getUnusedName(v_lctx_2362_, v_suggestion_2363_);
lean_dec(v_suggestion_2363_);
lean_dec_ref(v_lctx_2362_);
return v_res_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl(lean_object* v_lctx_2365_){
_start:
{
lean_object* v_decls_2366_; lean_object* v_size_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; uint8_t v___x_2371_; 
v_decls_2366_ = lean_ctor_get(v_lctx_2365_, 1);
v_size_2367_ = lean_ctor_get(v_decls_2366_, 2);
v___x_2368_ = lean_box(0);
v___x_2369_ = lean_unsigned_to_nat(1u);
v___x_2370_ = lean_nat_sub(v_size_2367_, v___x_2369_);
v___x_2371_ = lean_nat_dec_lt(v___x_2370_, v_size_2367_);
if (v___x_2371_ == 0)
{
lean_object* v___x_2372_; 
lean_dec(v___x_2370_);
v___x_2372_ = l_outOfBounds___redArg(v___x_2368_);
return v___x_2372_;
}
else
{
lean_object* v___x_2373_; 
v___x_2373_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2368_, v_decls_2366_, v___x_2370_);
lean_dec(v___x_2370_);
return v___x_2373_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl___boxed(lean_object* v_lctx_2374_){
_start:
{
lean_object* v_res_2375_; 
v_res_2375_ = l_Lean_LocalContext_lastDecl(v_lctx_2374_);
lean_dec_ref(v_lctx_2374_);
return v_res_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName(lean_object* v_lctx_2376_, lean_object* v_fvarId_2377_, lean_object* v_userName_2378_){
_start:
{
lean_object* v_fvarIdToDecl_2379_; lean_object* v_decls_2380_; lean_object* v_auxDeclToFullName_2381_; lean_object* v_decl_2382_; lean_object* v___x_2384_; uint8_t v_isShared_2385_; uint8_t v_isSharedCheck_2400_; 
v_fvarIdToDecl_2379_ = lean_ctor_get(v_lctx_2376_, 0);
lean_inc_ref(v_fvarIdToDecl_2379_);
v_decls_2380_ = lean_ctor_get(v_lctx_2376_, 1);
lean_inc_ref(v_decls_2380_);
v_auxDeclToFullName_2381_ = lean_ctor_get(v_lctx_2376_, 2);
lean_inc(v_auxDeclToFullName_2381_);
v_decl_2382_ = l_Lean_LocalContext_get_x21(v_lctx_2376_, v_fvarId_2377_);
v_isSharedCheck_2400_ = !lean_is_exclusive(v_lctx_2376_);
if (v_isSharedCheck_2400_ == 0)
{
lean_object* v_unused_2401_; lean_object* v_unused_2402_; lean_object* v_unused_2403_; 
v_unused_2401_ = lean_ctor_get(v_lctx_2376_, 2);
lean_dec(v_unused_2401_);
v_unused_2402_ = lean_ctor_get(v_lctx_2376_, 1);
lean_dec(v_unused_2402_);
v_unused_2403_ = lean_ctor_get(v_lctx_2376_, 0);
lean_dec(v_unused_2403_);
v___x_2384_ = v_lctx_2376_;
v_isShared_2385_ = v_isSharedCheck_2400_;
goto v_resetjp_2383_;
}
else
{
lean_dec(v_lctx_2376_);
v___x_2384_ = lean_box(0);
v_isShared_2385_ = v_isSharedCheck_2400_;
goto v_resetjp_2383_;
}
v_resetjp_2383_:
{
lean_object* v_decl_2386_; lean_object* v___y_2388_; lean_object* v___y_2389_; lean_object* v___y_2396_; lean_object* v_fvarId_2399_; 
v_decl_2386_ = l_Lean_LocalDecl_setUserName(v_decl_2382_, v_userName_2378_);
v_fvarId_2399_ = lean_ctor_get(v_decl_2386_, 1);
lean_inc(v_fvarId_2399_);
v___y_2396_ = v_fvarId_2399_;
goto v___jp_2395_;
v___jp_2387_:
{
lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2393_; 
v___x_2390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2390_, 0, v_decl_2386_);
v___x_2391_ = l_Lean_PersistentArray_set___redArg(v_decls_2380_, v___y_2389_, v___x_2390_);
lean_dec(v___y_2389_);
if (v_isShared_2385_ == 0)
{
lean_ctor_set(v___x_2384_, 1, v___x_2391_);
lean_ctor_set(v___x_2384_, 0, v___y_2388_);
v___x_2393_ = v___x_2384_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2394_; 
v_reuseFailAlloc_2394_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2394_, 0, v___y_2388_);
lean_ctor_set(v_reuseFailAlloc_2394_, 1, v___x_2391_);
lean_ctor_set(v_reuseFailAlloc_2394_, 2, v_auxDeclToFullName_2381_);
v___x_2393_ = v_reuseFailAlloc_2394_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
return v___x_2393_;
}
}
v___jp_2395_:
{
lean_object* v___x_2397_; lean_object* v_index_2398_; 
lean_inc_ref(v_decl_2386_);
v___x_2397_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2379_, v___y_2396_, v_decl_2386_);
v_index_2398_ = lean_ctor_get(v_decl_2386_, 0);
lean_inc(v_index_2398_);
v___y_2388_ = v___x_2397_;
v___y_2389_ = v_index_2398_;
goto v___jp_2387_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName___boxed(lean_object* v_lctx_2404_, lean_object* v_fvarId_2405_, lean_object* v_userName_2406_){
_start:
{
lean_object* v_res_2407_; 
v_res_2407_ = l_Lean_LocalContext_setUserName(v_lctx_2404_, v_fvarId_2405_, v_userName_2406_);
lean_dec(v_fvarId_2405_);
return v_res_2407_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName(lean_object* v_lctx_2408_, lean_object* v_fromName_2409_, lean_object* v_toName_2410_){
_start:
{
lean_object* v_fvarIdToDecl_2411_; lean_object* v_decls_2412_; lean_object* v_auxDeclToFullName_2413_; lean_object* v___x_2414_; 
v_fvarIdToDecl_2411_ = lean_ctor_get(v_lctx_2408_, 0);
v_decls_2412_ = lean_ctor_get(v_lctx_2408_, 1);
v_auxDeclToFullName_2413_ = lean_ctor_get(v_lctx_2408_, 2);
v___x_2414_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2408_, v_fromName_2409_);
if (!lean_is_scalar(v___x_2414_))
{
lean_object* v___x_2416_; uint8_t v_isShared_2417_; uint8_t v_isSharedCheck_2439_; 
lean_inc(v_auxDeclToFullName_2413_);
lean_inc_ref(v_decls_2412_);
lean_inc_ref(v_fvarIdToDecl_2411_);
v_isSharedCheck_2439_ = !lean_is_exclusive(v_lctx_2408_);
if (v_isSharedCheck_2439_ == 0)
{
lean_object* v_unused_2440_; lean_object* v_unused_2441_; lean_object* v_unused_2442_; 
v_unused_2440_ = lean_ctor_get(v_lctx_2408_, 2);
lean_dec(v_unused_2440_);
v_unused_2441_ = lean_ctor_get(v_lctx_2408_, 1);
lean_dec(v_unused_2441_);
v_unused_2442_ = lean_ctor_get(v_lctx_2408_, 0);
lean_dec(v_unused_2442_);
v___x_2416_ = v_lctx_2408_;
v_isShared_2417_ = v_isSharedCheck_2439_;
goto v_resetjp_2415_;
}
else
{
lean_dec(v_lctx_2408_);
v___x_2416_ = lean_box(0);
v_isShared_2417_ = v_isSharedCheck_2439_;
goto v_resetjp_2415_;
}
v_resetjp_2415_:
{
lean_object* v_val_2418_; lean_object* v___x_2420_; uint8_t v_isShared_2421_; uint8_t v_isSharedCheck_2438_; 
v_val_2418_ = lean_ctor_get(v___x_2414_, 0);
v_isSharedCheck_2438_ = !lean_is_exclusive(v___x_2414_);
if (v_isSharedCheck_2438_ == 0)
{
v___x_2420_ = v___x_2414_;
v_isShared_2421_ = v_isSharedCheck_2438_;
goto v_resetjp_2419_;
}
else
{
lean_inc(v_val_2418_);
lean_dec(v___x_2414_);
v___x_2420_ = lean_box(0);
v_isShared_2421_ = v_isSharedCheck_2438_;
goto v_resetjp_2419_;
}
v_resetjp_2419_:
{
lean_object* v_decl_2422_; lean_object* v___y_2424_; lean_object* v___y_2425_; lean_object* v___y_2434_; lean_object* v_fvarId_2437_; 
v_decl_2422_ = l_Lean_LocalDecl_setUserName(v_val_2418_, v_toName_2410_);
v_fvarId_2437_ = lean_ctor_get(v_decl_2422_, 1);
lean_inc(v_fvarId_2437_);
v___y_2434_ = v_fvarId_2437_;
goto v___jp_2433_;
v___jp_2423_:
{
lean_object* v___x_2427_; 
if (v_isShared_2421_ == 0)
{
lean_ctor_set(v___x_2420_, 0, v_decl_2422_);
v___x_2427_ = v___x_2420_;
goto v_reusejp_2426_;
}
else
{
lean_object* v_reuseFailAlloc_2432_; 
v_reuseFailAlloc_2432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2432_, 0, v_decl_2422_);
v___x_2427_ = v_reuseFailAlloc_2432_;
goto v_reusejp_2426_;
}
v_reusejp_2426_:
{
lean_object* v___x_2428_; lean_object* v___x_2430_; 
v___x_2428_ = l_Lean_PersistentArray_set___redArg(v_decls_2412_, v___y_2425_, v___x_2427_);
lean_dec(v___y_2425_);
if (v_isShared_2417_ == 0)
{
lean_ctor_set(v___x_2416_, 1, v___x_2428_);
lean_ctor_set(v___x_2416_, 0, v___y_2424_);
v___x_2430_ = v___x_2416_;
goto v_reusejp_2429_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v___y_2424_);
lean_ctor_set(v_reuseFailAlloc_2431_, 1, v___x_2428_);
lean_ctor_set(v_reuseFailAlloc_2431_, 2, v_auxDeclToFullName_2413_);
v___x_2430_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2429_;
}
v_reusejp_2429_:
{
return v___x_2430_;
}
}
}
v___jp_2433_:
{
lean_object* v___x_2435_; lean_object* v_index_2436_; 
lean_inc_ref(v_decl_2422_);
v___x_2435_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2411_, v___y_2434_, v_decl_2422_);
v_index_2436_ = lean_ctor_get(v_decl_2422_, 0);
lean_inc(v_index_2436_);
v___y_2424_ = v___x_2435_;
v___y_2425_ = v_index_2436_;
goto v___jp_2423_;
}
}
}
}
else
{
lean_dec(v_toName_2410_);
return v_lctx_2408_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName___boxed(lean_object* v_lctx_2443_, lean_object* v_fromName_2444_, lean_object* v_toName_2445_){
_start:
{
lean_object* v_res_2446_; 
v_res_2446_ = l_Lean_LocalContext_renameUserName(v_lctx_2443_, v_fromName_2444_, v_toName_2445_);
lean_dec(v_fromName_2444_);
return v_res_2446_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl(lean_object* v_lctx_2449_, lean_object* v_fvarId_2450_, lean_object* v_f_2451_){
_start:
{
lean_object* v_fvarIdToDecl_2452_; lean_object* v_decls_2453_; lean_object* v_auxDeclToFullName_2454_; lean_object* v___x_2455_; 
v_fvarIdToDecl_2452_ = lean_ctor_get(v_lctx_2449_, 0);
v_decls_2453_ = lean_ctor_get(v_lctx_2449_, 1);
v_auxDeclToFullName_2454_ = lean_ctor_get(v_lctx_2449_, 2);
v___x_2455_ = lean_local_ctx_find(v_lctx_2449_, v_fvarId_2450_);
if (!lean_is_scalar(v___x_2455_))
{
lean_object* v___x_2457_; uint8_t v_isShared_2458_; uint8_t v_isSharedCheck_2482_; 
lean_inc(v_auxDeclToFullName_2454_);
lean_inc_ref(v_decls_2453_);
lean_inc_ref(v_fvarIdToDecl_2452_);
v_isSharedCheck_2482_ = !lean_is_exclusive(v_lctx_2449_);
if (v_isSharedCheck_2482_ == 0)
{
lean_object* v_unused_2483_; lean_object* v_unused_2484_; lean_object* v_unused_2485_; 
v_unused_2483_ = lean_ctor_get(v_lctx_2449_, 2);
lean_dec(v_unused_2483_);
v_unused_2484_ = lean_ctor_get(v_lctx_2449_, 1);
lean_dec(v_unused_2484_);
v_unused_2485_ = lean_ctor_get(v_lctx_2449_, 0);
lean_dec(v_unused_2485_);
v___x_2457_ = v_lctx_2449_;
v_isShared_2458_ = v_isSharedCheck_2482_;
goto v_resetjp_2456_;
}
else
{
lean_dec(v_lctx_2449_);
v___x_2457_ = lean_box(0);
v_isShared_2458_ = v_isSharedCheck_2482_;
goto v_resetjp_2456_;
}
v_resetjp_2456_:
{
lean_object* v_val_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2481_; 
v_val_2459_ = lean_ctor_get(v___x_2455_, 0);
v_isSharedCheck_2481_ = !lean_is_exclusive(v___x_2455_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2461_ = v___x_2455_;
v_isShared_2462_ = v_isSharedCheck_2481_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_val_2459_);
lean_dec(v___x_2455_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2481_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v_decl_2465_; lean_object* v___y_2467_; lean_object* v___y_2468_; lean_object* v___y_2477_; lean_object* v_fvarId_2480_; 
v___x_2463_ = ((lean_object*)(l_Lean_LocalContext_modifyLocalDecl___closed__0));
v___x_2464_ = ((lean_object*)(l_Lean_LocalContext_modifyLocalDecl___closed__1));
v_decl_2465_ = lean_apply_1(v_f_2451_, v_val_2459_);
v_fvarId_2480_ = lean_ctor_get(v_decl_2465_, 1);
lean_inc(v_fvarId_2480_);
v___y_2477_ = v_fvarId_2480_;
goto v___jp_2476_;
v___jp_2466_:
{
lean_object* v___x_2470_; 
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 0, v_decl_2465_);
v___x_2470_ = v___x_2461_;
goto v_reusejp_2469_;
}
else
{
lean_object* v_reuseFailAlloc_2475_; 
v_reuseFailAlloc_2475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2475_, 0, v_decl_2465_);
v___x_2470_ = v_reuseFailAlloc_2475_;
goto v_reusejp_2469_;
}
v_reusejp_2469_:
{
lean_object* v___x_2471_; lean_object* v___x_2473_; 
v___x_2471_ = l_Lean_PersistentArray_set___redArg(v_decls_2453_, v___y_2468_, v___x_2470_);
lean_dec(v___y_2468_);
if (v_isShared_2458_ == 0)
{
lean_ctor_set(v___x_2457_, 1, v___x_2471_);
lean_ctor_set(v___x_2457_, 0, v___y_2467_);
v___x_2473_ = v___x_2457_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v___y_2467_);
lean_ctor_set(v_reuseFailAlloc_2474_, 1, v___x_2471_);
lean_ctor_set(v_reuseFailAlloc_2474_, 2, v_auxDeclToFullName_2454_);
v___x_2473_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2472_;
}
v_reusejp_2472_:
{
return v___x_2473_;
}
}
}
v___jp_2476_:
{
lean_object* v___x_2478_; lean_object* v_index_2479_; 
lean_inc_ref(v_decl_2465_);
v___x_2478_ = l_Lean_PersistentHashMap_insert___redArg(v___x_2463_, v___x_2464_, v_fvarIdToDecl_2452_, v___y_2477_, v_decl_2465_);
v_index_2479_ = lean_ctor_get(v_decl_2465_, 0);
lean_inc(v_index_2479_);
v___y_2467_ = v___x_2478_;
v___y_2468_ = v_index_2479_;
goto v___jp_2466_;
}
}
}
}
else
{
lean_dec_ref(v_f_2451_);
return v_lctx_2449_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl___boxed(lean_object* v_lctx_2486_, lean_object* v_fvarId_2487_, lean_object* v_f_2488_){
_start:
{
lean_object* v_res_2489_; 
v_res_2489_ = l_Lean_LocalContext_modifyLocalDecl(v_lctx_2486_, v_fvarId_2487_, v_f_2488_);
lean_dec(v_fvarId_2487_);
return v_res_2489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(lean_object* v_f_2490_, lean_object* v_as_2491_, size_t v_i_2492_, size_t v_stop_2493_, lean_object* v_b_2494_){
_start:
{
lean_object* v___y_2496_; uint8_t v___x_2500_; 
v___x_2500_ = lean_usize_dec_eq(v_i_2492_, v_stop_2493_);
if (v___x_2500_ == 0)
{
lean_object* v___x_2501_; 
v___x_2501_ = lean_array_uget(v_as_2491_, v_i_2492_);
if (!lean_is_scalar(v___x_2501_))
{
lean_object* v_val_2502_; lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2529_; 
v_val_2502_ = lean_ctor_get(v___x_2501_, 0);
v_isSharedCheck_2529_ = !lean_is_exclusive(v___x_2501_);
if (v_isSharedCheck_2529_ == 0)
{
v___x_2504_ = v___x_2501_;
v_isShared_2505_ = v_isSharedCheck_2529_;
goto v_resetjp_2503_;
}
else
{
lean_inc(v_val_2502_);
lean_dec(v___x_2501_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2529_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
lean_object* v_fvarIdToDecl_2506_; lean_object* v_decls_2507_; lean_object* v_auxDeclToFullName_2508_; lean_object* v___x_2510_; uint8_t v_isShared_2511_; uint8_t v_isSharedCheck_2528_; 
v_fvarIdToDecl_2506_ = lean_ctor_get(v_b_2494_, 0);
v_decls_2507_ = lean_ctor_get(v_b_2494_, 1);
v_auxDeclToFullName_2508_ = lean_ctor_get(v_b_2494_, 2);
v_isSharedCheck_2528_ = !lean_is_exclusive(v_b_2494_);
if (v_isSharedCheck_2528_ == 0)
{
v___x_2510_ = v_b_2494_;
v_isShared_2511_ = v_isSharedCheck_2528_;
goto v_resetjp_2509_;
}
else
{
lean_inc(v_auxDeclToFullName_2508_);
lean_inc(v_decls_2507_);
lean_inc(v_fvarIdToDecl_2506_);
lean_dec(v_b_2494_);
v___x_2510_ = lean_box(0);
v_isShared_2511_ = v_isSharedCheck_2528_;
goto v_resetjp_2509_;
}
v_resetjp_2509_:
{
lean_object* v_decl_2512_; lean_object* v___y_2514_; lean_object* v___y_2515_; lean_object* v___y_2524_; lean_object* v_fvarId_2527_; 
lean_inc_ref(v_f_2490_);
v_decl_2512_ = lean_apply_1(v_f_2490_, v_val_2502_);
v_fvarId_2527_ = lean_ctor_get(v_decl_2512_, 1);
lean_inc(v_fvarId_2527_);
v___y_2524_ = v_fvarId_2527_;
goto v___jp_2523_;
v___jp_2513_:
{
lean_object* v___x_2517_; 
if (v_isShared_2505_ == 0)
{
lean_ctor_set(v___x_2504_, 0, v_decl_2512_);
v___x_2517_ = v___x_2504_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v_decl_2512_);
v___x_2517_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
lean_object* v___x_2518_; lean_object* v___x_2520_; 
v___x_2518_ = l_Lean_PersistentArray_set___redArg(v_decls_2507_, v___y_2515_, v___x_2517_);
lean_dec(v___y_2515_);
if (v_isShared_2511_ == 0)
{
lean_ctor_set(v___x_2510_, 1, v___x_2518_);
lean_ctor_set(v___x_2510_, 0, v___y_2514_);
v___x_2520_ = v___x_2510_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v___y_2514_);
lean_ctor_set(v_reuseFailAlloc_2521_, 1, v___x_2518_);
lean_ctor_set(v_reuseFailAlloc_2521_, 2, v_auxDeclToFullName_2508_);
v___x_2520_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
v___y_2496_ = v___x_2520_;
goto v___jp_2495_;
}
}
}
v___jp_2523_:
{
lean_object* v___x_2525_; lean_object* v_index_2526_; 
lean_inc_ref(v_decl_2512_);
v___x_2525_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2506_, v___y_2524_, v_decl_2512_);
v_index_2526_ = lean_ctor_get(v_decl_2512_, 0);
lean_inc(v_index_2526_);
v___y_2514_ = v___x_2525_;
v___y_2515_ = v_index_2526_;
goto v___jp_2513_;
}
}
}
}
else
{
v___y_2496_ = v_b_2494_;
goto v___jp_2495_;
}
}
else
{
lean_dec_ref(v_f_2490_);
return v_b_2494_;
}
v___jp_2495_:
{
size_t v___x_2497_; size_t v___x_2498_; 
v___x_2497_ = ((size_t)1ULL);
v___x_2498_ = lean_usize_add(v_i_2492_, v___x_2497_);
v_i_2492_ = v___x_2498_;
v_b_2494_ = v___y_2496_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1___boxed(lean_object* v_f_2530_, lean_object* v_as_2531_, lean_object* v_i_2532_, lean_object* v_stop_2533_, lean_object* v_b_2534_){
_start:
{
size_t v_i_boxed_2535_; size_t v_stop_boxed_2536_; lean_object* v_res_2537_; 
v_i_boxed_2535_ = lean_unbox_usize(v_i_2532_);
lean_dec(v_i_2532_);
v_stop_boxed_2536_ = lean_unbox_usize(v_stop_2533_);
lean_dec(v_stop_2533_);
v_res_2537_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2530_, v_as_2531_, v_i_boxed_2535_, v_stop_boxed_2536_, v_b_2534_);
lean_dec_ref(v_as_2531_);
return v_res_2537_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(lean_object* v_f_2538_, lean_object* v_x_2539_, lean_object* v_x_2540_){
_start:
{
if (lean_ptr_tag(v_x_2539_) == 0)
{
lean_object* v_cs_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; uint8_t v___x_2544_; 
v_cs_2541_ = lean_ctor_get(v_x_2539_, 0);
v___x_2542_ = lean_unsigned_to_nat(0u);
v___x_2543_ = lean_array_get_size(v_cs_2541_);
v___x_2544_ = lean_nat_dec_lt(v___x_2542_, v___x_2543_);
if (v___x_2544_ == 0)
{
lean_dec_ref(v_f_2538_);
return v_x_2540_;
}
else
{
size_t v___x_2545_; size_t v___x_2546_; lean_object* v___x_2547_; 
v___x_2545_ = ((size_t)0ULL);
v___x_2546_ = lean_usize_of_nat(v___x_2543_);
v___x_2547_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2538_, v_cs_2541_, v___x_2545_, v___x_2546_, v_x_2540_);
return v___x_2547_;
}
}
else
{
lean_object* v_vs_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; uint8_t v___x_2551_; 
v_vs_2548_ = lean_ctor_get(v_x_2539_, 0);
v___x_2549_ = lean_unsigned_to_nat(0u);
v___x_2550_ = lean_array_get_size(v_vs_2548_);
v___x_2551_ = lean_nat_dec_lt(v___x_2549_, v___x_2550_);
if (v___x_2551_ == 0)
{
lean_dec_ref(v_f_2538_);
return v_x_2540_;
}
else
{
size_t v___x_2552_; size_t v___x_2553_; lean_object* v___x_2554_; 
v___x_2552_ = ((size_t)0ULL);
v___x_2553_ = lean_usize_of_nat(v___x_2550_);
v___x_2554_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2538_, v_vs_2548_, v___x_2552_, v___x_2553_, v_x_2540_);
return v___x_2554_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(lean_object* v_f_2555_, lean_object* v_as_2556_, size_t v_i_2557_, size_t v_stop_2558_, lean_object* v_b_2559_){
_start:
{
uint8_t v___x_2560_; 
v___x_2560_ = lean_usize_dec_eq(v_i_2557_, v_stop_2558_);
if (v___x_2560_ == 0)
{
lean_object* v___x_2561_; lean_object* v___x_2562_; size_t v___x_2563_; size_t v___x_2564_; 
v___x_2561_ = lean_array_uget_borrowed(v_as_2556_, v_i_2557_);
lean_inc_ref(v_f_2555_);
v___x_2562_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2555_, v___x_2561_, v_b_2559_);
v___x_2563_ = ((size_t)1ULL);
v___x_2564_ = lean_usize_add(v_i_2557_, v___x_2563_);
v_i_2557_ = v___x_2564_;
v_b_2559_ = v___x_2562_;
goto _start;
}
else
{
lean_dec_ref(v_f_2555_);
return v_b_2559_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1___boxed(lean_object* v_f_2566_, lean_object* v_as_2567_, lean_object* v_i_2568_, lean_object* v_stop_2569_, lean_object* v_b_2570_){
_start:
{
size_t v_i_boxed_2571_; size_t v_stop_boxed_2572_; lean_object* v_res_2573_; 
v_i_boxed_2571_ = lean_unbox_usize(v_i_2568_);
lean_dec(v_i_2568_);
v_stop_boxed_2572_ = lean_unbox_usize(v_stop_2569_);
lean_dec(v_stop_2569_);
v_res_2573_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2566_, v_as_2567_, v_i_boxed_2571_, v_stop_boxed_2572_, v_b_2570_);
lean_dec_ref(v_as_2567_);
return v_res_2573_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2___boxed(lean_object* v_f_2574_, lean_object* v_x_2575_, lean_object* v_x_2576_){
_start:
{
lean_object* v_res_2577_; 
v_res_2577_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2574_, v_x_2575_, v_x_2576_);
lean_dec_ref(v_x_2575_);
return v_res_2577_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(lean_object* v_f_2578_, lean_object* v_x_2579_, size_t v_x_2580_, size_t v_x_2581_, lean_object* v_x_2582_){
_start:
{
if (lean_ptr_tag(v_x_2579_) == 0)
{
lean_object* v_cs_2583_; lean_object* v___x_2584_; size_t v___x_2585_; lean_object* v_j_2586_; lean_object* v___x_2587_; size_t v___x_2588_; size_t v___x_2589_; size_t v___x_2590_; size_t v___x_2591_; size_t v___x_2592_; size_t v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; uint8_t v___x_2598_; 
v_cs_2583_ = lean_ctor_get(v_x_2579_, 0);
v___x_2584_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_2585_ = lean_usize_shift_right(v_x_2580_, v_x_2581_);
v_j_2586_ = lean_usize_to_nat(v___x_2585_);
v___x_2587_ = lean_array_get_borrowed(v___x_2584_, v_cs_2583_, v_j_2586_);
v___x_2588_ = ((size_t)1ULL);
v___x_2589_ = lean_usize_shift_left(v___x_2588_, v_x_2581_);
v___x_2590_ = lean_usize_sub(v___x_2589_, v___x_2588_);
v___x_2591_ = lean_usize_land(v_x_2580_, v___x_2590_);
v___x_2592_ = ((size_t)5ULL);
v___x_2593_ = lean_usize_sub(v_x_2581_, v___x_2592_);
lean_inc_ref(v_f_2578_);
v___x_2594_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2578_, v___x_2587_, v___x_2591_, v___x_2593_, v_x_2582_);
v___x_2595_ = lean_unsigned_to_nat(1u);
v___x_2596_ = lean_nat_add(v_j_2586_, v___x_2595_);
lean_dec(v_j_2586_);
v___x_2597_ = lean_array_get_size(v_cs_2583_);
v___x_2598_ = lean_nat_dec_lt(v___x_2596_, v___x_2597_);
if (v___x_2598_ == 0)
{
lean_dec(v___x_2596_);
lean_dec_ref(v_f_2578_);
return v___x_2594_;
}
else
{
size_t v___x_2599_; size_t v___x_2600_; lean_object* v___x_2601_; 
v___x_2599_ = lean_usize_of_nat(v___x_2596_);
lean_dec(v___x_2596_);
v___x_2600_ = lean_usize_of_nat(v___x_2597_);
v___x_2601_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2578_, v_cs_2583_, v___x_2599_, v___x_2600_, v___x_2594_);
return v___x_2601_;
}
}
else
{
lean_object* v_vs_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; uint8_t v___x_2605_; 
v_vs_2602_ = lean_ctor_get(v_x_2579_, 0);
v___x_2603_ = lean_usize_to_nat(v_x_2580_);
v___x_2604_ = lean_array_get_size(v_vs_2602_);
v___x_2605_ = lean_nat_dec_lt(v___x_2603_, v___x_2604_);
if (v___x_2605_ == 0)
{
lean_dec(v___x_2603_);
lean_dec_ref(v_f_2578_);
return v_x_2582_;
}
else
{
size_t v___x_2606_; size_t v___x_2607_; lean_object* v___x_2608_; 
v___x_2606_ = lean_usize_of_nat(v___x_2603_);
lean_dec(v___x_2603_);
v___x_2607_ = lean_usize_of_nat(v___x_2604_);
v___x_2608_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2578_, v_vs_2602_, v___x_2606_, v___x_2607_, v_x_2582_);
return v___x_2608_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0___boxed(lean_object* v_f_2609_, lean_object* v_x_2610_, lean_object* v_x_2611_, lean_object* v_x_2612_, lean_object* v_x_2613_){
_start:
{
size_t v_x_1046__boxed_2614_; size_t v_x_1047__boxed_2615_; lean_object* v_res_2616_; 
v_x_1046__boxed_2614_ = lean_unbox_usize(v_x_2611_);
lean_dec(v_x_2611_);
v_x_1047__boxed_2615_ = lean_unbox_usize(v_x_2612_);
lean_dec(v_x_2612_);
v_res_2616_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2609_, v_x_2610_, v_x_1046__boxed_2614_, v_x_1047__boxed_2615_, v_x_2613_);
lean_dec_ref(v_x_2610_);
return v_res_2616_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(lean_object* v_f_2617_, lean_object* v_t_2618_, lean_object* v_init_2619_, lean_object* v_start_2620_){
_start:
{
lean_object* v___x_2621_; uint8_t v___x_2622_; 
v___x_2621_ = lean_unsigned_to_nat(0u);
v___x_2622_ = lean_nat_dec_eq(v_start_2620_, v___x_2621_);
if (v___x_2622_ == 0)
{
lean_object* v_root_2623_; lean_object* v_tail_2624_; size_t v_shift_2625_; lean_object* v_tailOff_2626_; uint8_t v___x_2627_; 
v_root_2623_ = lean_ctor_get(v_t_2618_, 0);
v_tail_2624_ = lean_ctor_get(v_t_2618_, 1);
v_shift_2625_ = lean_ctor_get_usize(v_t_2618_, 4);
v_tailOff_2626_ = lean_ctor_get(v_t_2618_, 3);
v___x_2627_ = lean_nat_dec_le(v_tailOff_2626_, v_start_2620_);
if (v___x_2627_ == 0)
{
size_t v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; uint8_t v___x_2631_; 
v___x_2628_ = lean_usize_of_nat(v_start_2620_);
lean_inc_ref(v_f_2617_);
v___x_2629_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2617_, v_root_2623_, v___x_2628_, v_shift_2625_, v_init_2619_);
v___x_2630_ = lean_array_get_size(v_tail_2624_);
v___x_2631_ = lean_nat_dec_lt(v___x_2621_, v___x_2630_);
if (v___x_2631_ == 0)
{
lean_dec_ref(v_f_2617_);
return v___x_2629_;
}
else
{
size_t v___x_2632_; size_t v___x_2633_; lean_object* v___x_2634_; 
v___x_2632_ = ((size_t)0ULL);
v___x_2633_ = lean_usize_of_nat(v___x_2630_);
v___x_2634_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2617_, v_tail_2624_, v___x_2632_, v___x_2633_, v___x_2629_);
return v___x_2634_;
}
}
else
{
lean_object* v___x_2635_; lean_object* v___x_2636_; uint8_t v___x_2637_; 
v___x_2635_ = lean_nat_sub(v_start_2620_, v_tailOff_2626_);
v___x_2636_ = lean_array_get_size(v_tail_2624_);
v___x_2637_ = lean_nat_dec_lt(v___x_2635_, v___x_2636_);
if (v___x_2637_ == 0)
{
lean_dec(v___x_2635_);
lean_dec_ref(v_f_2617_);
return v_init_2619_;
}
else
{
size_t v___x_2638_; size_t v___x_2639_; lean_object* v___x_2640_; 
v___x_2638_ = lean_usize_of_nat(v___x_2635_);
lean_dec(v___x_2635_);
v___x_2639_ = lean_usize_of_nat(v___x_2636_);
v___x_2640_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2617_, v_tail_2624_, v___x_2638_, v___x_2639_, v_init_2619_);
return v___x_2640_;
}
}
}
else
{
lean_object* v_root_2641_; lean_object* v_tail_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; uint8_t v___x_2645_; 
v_root_2641_ = lean_ctor_get(v_t_2618_, 0);
v_tail_2642_ = lean_ctor_get(v_t_2618_, 1);
lean_inc_ref(v_f_2617_);
v___x_2643_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2617_, v_root_2641_, v_init_2619_);
v___x_2644_ = lean_array_get_size(v_tail_2642_);
v___x_2645_ = lean_nat_dec_lt(v___x_2621_, v___x_2644_);
if (v___x_2645_ == 0)
{
lean_dec_ref(v_f_2617_);
return v___x_2643_;
}
else
{
size_t v___x_2646_; size_t v___x_2647_; lean_object* v___x_2648_; 
v___x_2646_ = ((size_t)0ULL);
v___x_2647_ = lean_usize_of_nat(v___x_2644_);
v___x_2648_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2617_, v_tail_2642_, v___x_2646_, v___x_2647_, v___x_2643_);
return v___x_2648_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0___boxed(lean_object* v_f_2649_, lean_object* v_t_2650_, lean_object* v_init_2651_, lean_object* v_start_2652_){
_start:
{
lean_object* v_res_2653_; 
v_res_2653_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(v_f_2649_, v_t_2650_, v_init_2651_, v_start_2652_);
lean_dec(v_start_2652_);
lean_dec_ref(v_t_2650_);
return v_res_2653_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecls(lean_object* v_lctx_2654_, lean_object* v_f_2655_){
_start:
{
lean_object* v_decls_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; 
v_decls_2656_ = lean_ctor_get(v_lctx_2654_, 1);
lean_inc_ref(v_decls_2656_);
v___x_2657_ = lean_unsigned_to_nat(0u);
v___x_2658_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(v_f_2655_, v_decls_2656_, v_lctx_2654_, v___x_2657_);
lean_dec_ref(v_decls_2656_);
return v___x_2658_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind(lean_object* v_lctx_2659_, lean_object* v_fvarId_2660_, uint8_t v_kind_2661_){
_start:
{
lean_object* v_fvarIdToDecl_2662_; lean_object* v_decls_2663_; lean_object* v_auxDeclToFullName_2664_; lean_object* v___x_2665_; 
v_fvarIdToDecl_2662_ = lean_ctor_get(v_lctx_2659_, 0);
v_decls_2663_ = lean_ctor_get(v_lctx_2659_, 1);
v_auxDeclToFullName_2664_ = lean_ctor_get(v_lctx_2659_, 2);
v___x_2665_ = lean_local_ctx_find(v_lctx_2659_, v_fvarId_2660_);
if (!lean_is_scalar(v___x_2665_))
{
lean_object* v___x_2667_; uint8_t v_isShared_2668_; uint8_t v_isSharedCheck_2690_; 
lean_inc(v_auxDeclToFullName_2664_);
lean_inc_ref(v_decls_2663_);
lean_inc_ref(v_fvarIdToDecl_2662_);
v_isSharedCheck_2690_ = !lean_is_exclusive(v_lctx_2659_);
if (v_isSharedCheck_2690_ == 0)
{
lean_object* v_unused_2691_; lean_object* v_unused_2692_; lean_object* v_unused_2693_; 
v_unused_2691_ = lean_ctor_get(v_lctx_2659_, 2);
lean_dec(v_unused_2691_);
v_unused_2692_ = lean_ctor_get(v_lctx_2659_, 1);
lean_dec(v_unused_2692_);
v_unused_2693_ = lean_ctor_get(v_lctx_2659_, 0);
lean_dec(v_unused_2693_);
v___x_2667_ = v_lctx_2659_;
v_isShared_2668_ = v_isSharedCheck_2690_;
goto v_resetjp_2666_;
}
else
{
lean_dec(v_lctx_2659_);
v___x_2667_ = lean_box(0);
v_isShared_2668_ = v_isSharedCheck_2690_;
goto v_resetjp_2666_;
}
v_resetjp_2666_:
{
lean_object* v_val_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2689_; 
v_val_2669_ = lean_ctor_get(v___x_2665_, 0);
v_isSharedCheck_2689_ = !lean_is_exclusive(v___x_2665_);
if (v_isSharedCheck_2689_ == 0)
{
v___x_2671_ = v___x_2665_;
v_isShared_2672_ = v_isSharedCheck_2689_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_val_2669_);
lean_dec(v___x_2665_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2689_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v_decl_2673_; lean_object* v___y_2675_; lean_object* v___y_2676_; lean_object* v___y_2685_; lean_object* v_fvarId_2688_; 
v_decl_2673_ = l_Lean_LocalDecl_setKind(v_val_2669_, v_kind_2661_);
v_fvarId_2688_ = lean_ctor_get(v_decl_2673_, 1);
lean_inc(v_fvarId_2688_);
v___y_2685_ = v_fvarId_2688_;
goto v___jp_2684_;
v___jp_2674_:
{
lean_object* v___x_2678_; 
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 0, v_decl_2673_);
v___x_2678_ = v___x_2671_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v_decl_2673_);
v___x_2678_ = v_reuseFailAlloc_2683_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
lean_object* v___x_2679_; lean_object* v___x_2681_; 
v___x_2679_ = l_Lean_PersistentArray_set___redArg(v_decls_2663_, v___y_2676_, v___x_2678_);
lean_dec(v___y_2676_);
if (v_isShared_2668_ == 0)
{
lean_ctor_set(v___x_2667_, 1, v___x_2679_);
lean_ctor_set(v___x_2667_, 0, v___y_2675_);
v___x_2681_ = v___x_2667_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v___y_2675_);
lean_ctor_set(v_reuseFailAlloc_2682_, 1, v___x_2679_);
lean_ctor_set(v_reuseFailAlloc_2682_, 2, v_auxDeclToFullName_2664_);
v___x_2681_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
return v___x_2681_;
}
}
}
v___jp_2684_:
{
lean_object* v___x_2686_; lean_object* v_index_2687_; 
lean_inc_ref(v_decl_2673_);
v___x_2686_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2662_, v___y_2685_, v_decl_2673_);
v_index_2687_ = lean_ctor_get(v_decl_2673_, 0);
lean_inc(v_index_2687_);
v___y_2675_ = v___x_2686_;
v___y_2676_ = v_index_2687_;
goto v___jp_2674_;
}
}
}
}
else
{
return v_lctx_2659_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind___boxed(lean_object* v_lctx_2694_, lean_object* v_fvarId_2695_, lean_object* v_kind_2696_){
_start:
{
uint8_t v_kind_boxed_2697_; lean_object* v_res_2698_; 
v_kind_boxed_2697_ = lean_unbox(v_kind_2696_);
v_res_2698_ = l_Lean_LocalContext_setKind(v_lctx_2694_, v_fvarId_2695_, v_kind_boxed_2697_);
lean_dec(v_fvarId_2695_);
return v_res_2698_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo(lean_object* v_lctx_2699_, lean_object* v_fvarId_2700_, uint8_t v_bi_2701_){
_start:
{
lean_object* v_fvarIdToDecl_2702_; lean_object* v_decls_2703_; lean_object* v_auxDeclToFullName_2704_; lean_object* v___x_2705_; 
v_fvarIdToDecl_2702_ = lean_ctor_get(v_lctx_2699_, 0);
v_decls_2703_ = lean_ctor_get(v_lctx_2699_, 1);
v_auxDeclToFullName_2704_ = lean_ctor_get(v_lctx_2699_, 2);
v___x_2705_ = lean_local_ctx_find(v_lctx_2699_, v_fvarId_2700_);
if (!lean_is_scalar(v___x_2705_))
{
lean_object* v___x_2707_; uint8_t v_isShared_2708_; uint8_t v_isSharedCheck_2730_; 
lean_inc(v_auxDeclToFullName_2704_);
lean_inc_ref(v_decls_2703_);
lean_inc_ref(v_fvarIdToDecl_2702_);
v_isSharedCheck_2730_ = !lean_is_exclusive(v_lctx_2699_);
if (v_isSharedCheck_2730_ == 0)
{
lean_object* v_unused_2731_; lean_object* v_unused_2732_; lean_object* v_unused_2733_; 
v_unused_2731_ = lean_ctor_get(v_lctx_2699_, 2);
lean_dec(v_unused_2731_);
v_unused_2732_ = lean_ctor_get(v_lctx_2699_, 1);
lean_dec(v_unused_2732_);
v_unused_2733_ = lean_ctor_get(v_lctx_2699_, 0);
lean_dec(v_unused_2733_);
v___x_2707_ = v_lctx_2699_;
v_isShared_2708_ = v_isSharedCheck_2730_;
goto v_resetjp_2706_;
}
else
{
lean_dec(v_lctx_2699_);
v___x_2707_ = lean_box(0);
v_isShared_2708_ = v_isSharedCheck_2730_;
goto v_resetjp_2706_;
}
v_resetjp_2706_:
{
lean_object* v_val_2709_; lean_object* v___x_2711_; uint8_t v_isShared_2712_; uint8_t v_isSharedCheck_2729_; 
v_val_2709_ = lean_ctor_get(v___x_2705_, 0);
v_isSharedCheck_2729_ = !lean_is_exclusive(v___x_2705_);
if (v_isSharedCheck_2729_ == 0)
{
v___x_2711_ = v___x_2705_;
v_isShared_2712_ = v_isSharedCheck_2729_;
goto v_resetjp_2710_;
}
else
{
lean_inc(v_val_2709_);
lean_dec(v___x_2705_);
v___x_2711_ = lean_box(0);
v_isShared_2712_ = v_isSharedCheck_2729_;
goto v_resetjp_2710_;
}
v_resetjp_2710_:
{
lean_object* v_decl_2713_; lean_object* v___y_2715_; lean_object* v___y_2716_; lean_object* v___y_2725_; lean_object* v_fvarId_2728_; 
v_decl_2713_ = l_Lean_LocalDecl_setBinderInfo(v_val_2709_, v_bi_2701_);
v_fvarId_2728_ = lean_ctor_get(v_decl_2713_, 1);
lean_inc(v_fvarId_2728_);
v___y_2725_ = v_fvarId_2728_;
goto v___jp_2724_;
v___jp_2714_:
{
lean_object* v___x_2718_; 
if (v_isShared_2712_ == 0)
{
lean_ctor_set(v___x_2711_, 0, v_decl_2713_);
v___x_2718_ = v___x_2711_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2723_; 
v_reuseFailAlloc_2723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2723_, 0, v_decl_2713_);
v___x_2718_ = v_reuseFailAlloc_2723_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
lean_object* v___x_2719_; lean_object* v___x_2721_; 
v___x_2719_ = l_Lean_PersistentArray_set___redArg(v_decls_2703_, v___y_2716_, v___x_2718_);
lean_dec(v___y_2716_);
if (v_isShared_2708_ == 0)
{
lean_ctor_set(v___x_2707_, 1, v___x_2719_);
lean_ctor_set(v___x_2707_, 0, v___y_2715_);
v___x_2721_ = v___x_2707_;
goto v_reusejp_2720_;
}
else
{
lean_object* v_reuseFailAlloc_2722_; 
v_reuseFailAlloc_2722_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2722_, 0, v___y_2715_);
lean_ctor_set(v_reuseFailAlloc_2722_, 1, v___x_2719_);
lean_ctor_set(v_reuseFailAlloc_2722_, 2, v_auxDeclToFullName_2704_);
v___x_2721_ = v_reuseFailAlloc_2722_;
goto v_reusejp_2720_;
}
v_reusejp_2720_:
{
return v___x_2721_;
}
}
}
v___jp_2724_:
{
lean_object* v___x_2726_; lean_object* v_index_2727_; 
lean_inc_ref(v_decl_2713_);
v___x_2726_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2702_, v___y_2725_, v_decl_2713_);
v_index_2727_ = lean_ctor_get(v_decl_2713_, 0);
lean_inc(v_index_2727_);
v___y_2715_ = v___x_2726_;
v___y_2716_ = v_index_2727_;
goto v___jp_2714_;
}
}
}
}
else
{
return v_lctx_2699_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo___boxed(lean_object* v_lctx_2734_, lean_object* v_fvarId_2735_, lean_object* v_bi_2736_){
_start:
{
uint8_t v_bi_boxed_2737_; lean_object* v_res_2738_; 
v_bi_boxed_2737_ = lean_unbox(v_bi_2736_);
v_res_2738_ = l_Lean_LocalContext_setBinderInfo(v_lctx_2734_, v_fvarId_2735_, v_bi_boxed_2737_);
lean_dec(v_fvarId_2735_);
return v_res_2738_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType(lean_object* v_lctx_2739_, lean_object* v_fvarId_2740_, lean_object* v_type_2741_){
_start:
{
lean_object* v_fvarIdToDecl_2742_; lean_object* v_decls_2743_; lean_object* v_auxDeclToFullName_2744_; lean_object* v___x_2745_; 
v_fvarIdToDecl_2742_ = lean_ctor_get(v_lctx_2739_, 0);
v_decls_2743_ = lean_ctor_get(v_lctx_2739_, 1);
v_auxDeclToFullName_2744_ = lean_ctor_get(v_lctx_2739_, 2);
v___x_2745_ = lean_local_ctx_find(v_lctx_2739_, v_fvarId_2740_);
if (!lean_is_scalar(v___x_2745_))
{
lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2770_; 
lean_inc(v_auxDeclToFullName_2744_);
lean_inc_ref(v_decls_2743_);
lean_inc_ref(v_fvarIdToDecl_2742_);
v_isSharedCheck_2770_ = !lean_is_exclusive(v_lctx_2739_);
if (v_isSharedCheck_2770_ == 0)
{
lean_object* v_unused_2771_; lean_object* v_unused_2772_; lean_object* v_unused_2773_; 
v_unused_2771_ = lean_ctor_get(v_lctx_2739_, 2);
lean_dec(v_unused_2771_);
v_unused_2772_ = lean_ctor_get(v_lctx_2739_, 1);
lean_dec(v_unused_2772_);
v_unused_2773_ = lean_ctor_get(v_lctx_2739_, 0);
lean_dec(v_unused_2773_);
v___x_2747_ = v_lctx_2739_;
v_isShared_2748_ = v_isSharedCheck_2770_;
goto v_resetjp_2746_;
}
else
{
lean_dec(v_lctx_2739_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2770_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v_val_2749_; lean_object* v___x_2751_; uint8_t v_isShared_2752_; uint8_t v_isSharedCheck_2769_; 
v_val_2749_ = lean_ctor_get(v___x_2745_, 0);
v_isSharedCheck_2769_ = !lean_is_exclusive(v___x_2745_);
if (v_isSharedCheck_2769_ == 0)
{
v___x_2751_ = v___x_2745_;
v_isShared_2752_ = v_isSharedCheck_2769_;
goto v_resetjp_2750_;
}
else
{
lean_inc(v_val_2749_);
lean_dec(v___x_2745_);
v___x_2751_ = lean_box(0);
v_isShared_2752_ = v_isSharedCheck_2769_;
goto v_resetjp_2750_;
}
v_resetjp_2750_:
{
lean_object* v_decl_2753_; lean_object* v___y_2755_; lean_object* v___y_2756_; lean_object* v___y_2765_; lean_object* v_fvarId_2768_; 
v_decl_2753_ = l_Lean_LocalDecl_setType(v_val_2749_, v_type_2741_);
v_fvarId_2768_ = lean_ctor_get(v_decl_2753_, 1);
lean_inc(v_fvarId_2768_);
v___y_2765_ = v_fvarId_2768_;
goto v___jp_2764_;
v___jp_2754_:
{
lean_object* v___x_2758_; 
if (v_isShared_2752_ == 0)
{
lean_ctor_set(v___x_2751_, 0, v_decl_2753_);
v___x_2758_ = v___x_2751_;
goto v_reusejp_2757_;
}
else
{
lean_object* v_reuseFailAlloc_2763_; 
v_reuseFailAlloc_2763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2763_, 0, v_decl_2753_);
v___x_2758_ = v_reuseFailAlloc_2763_;
goto v_reusejp_2757_;
}
v_reusejp_2757_:
{
lean_object* v___x_2759_; lean_object* v___x_2761_; 
v___x_2759_ = l_Lean_PersistentArray_set___redArg(v_decls_2743_, v___y_2756_, v___x_2758_);
lean_dec(v___y_2756_);
if (v_isShared_2748_ == 0)
{
lean_ctor_set(v___x_2747_, 1, v___x_2759_);
lean_ctor_set(v___x_2747_, 0, v___y_2755_);
v___x_2761_ = v___x_2747_;
goto v_reusejp_2760_;
}
else
{
lean_object* v_reuseFailAlloc_2762_; 
v_reuseFailAlloc_2762_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2762_, 0, v___y_2755_);
lean_ctor_set(v_reuseFailAlloc_2762_, 1, v___x_2759_);
lean_ctor_set(v_reuseFailAlloc_2762_, 2, v_auxDeclToFullName_2744_);
v___x_2761_ = v_reuseFailAlloc_2762_;
goto v_reusejp_2760_;
}
v_reusejp_2760_:
{
return v___x_2761_;
}
}
}
v___jp_2764_:
{
lean_object* v___x_2766_; lean_object* v_index_2767_; 
lean_inc_ref(v_decl_2753_);
v___x_2766_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2742_, v___y_2765_, v_decl_2753_);
v_index_2767_ = lean_ctor_get(v_decl_2753_, 0);
lean_inc(v_index_2767_);
v___y_2755_ = v___x_2766_;
v___y_2756_ = v_index_2767_;
goto v___jp_2754_;
}
}
}
}
else
{
lean_dec_ref(v_type_2741_);
return v_lctx_2739_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType___boxed(lean_object* v_lctx_2774_, lean_object* v_fvarId_2775_, lean_object* v_type_2776_){
_start:
{
lean_object* v_res_2777_; 
v_res_2777_ = l_Lean_LocalContext_setType(v_lctx_2774_, v_fvarId_2775_, v_type_2776_);
lean_dec(v_fvarId_2775_);
return v_res_2777_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_num_indices(lean_object* v_lctx_2778_){
_start:
{
lean_object* v_decls_2779_; lean_object* v_size_2780_; 
v_decls_2779_ = lean_ctor_get(v_lctx_2778_, 1);
v_size_2780_ = lean_ctor_get(v_decls_2779_, 2);
lean_inc(v_size_2780_);
return v_size_2780_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_numIndices___boxed(lean_object* v_lctx_2781_){
_start:
{
lean_object* v_res_2782_; 
v_res_2782_ = lean_local_ctx_num_indices(v_lctx_2781_);
lean_dec_ref(v_lctx_2781_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f(lean_object* v_lctx_2783_, lean_object* v_i_2784_){
_start:
{
lean_object* v_decls_2785_; lean_object* v_size_2786_; lean_object* v___x_2787_; uint8_t v___x_2788_; 
v_decls_2785_ = lean_ctor_get(v_lctx_2783_, 1);
v_size_2786_ = lean_ctor_get(v_decls_2785_, 2);
v___x_2787_ = lean_box(0);
v___x_2788_ = lean_nat_dec_lt(v_i_2784_, v_size_2786_);
if (v___x_2788_ == 0)
{
lean_object* v___x_2789_; 
v___x_2789_ = l_outOfBounds___redArg(v___x_2787_);
return v___x_2789_;
}
else
{
lean_object* v___x_2790_; 
v___x_2790_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2787_, v_decls_2785_, v_i_2784_);
return v___x_2790_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f___boxed(lean_object* v_lctx_2791_, lean_object* v_i_2792_){
_start:
{
lean_object* v_res_2793_; 
v_res_2793_ = l_Lean_LocalContext_getAt_x3f(v_lctx_2791_, v_i_2792_);
lean_dec(v_i_2792_);
lean_dec_ref(v_lctx_2791_);
return v_res_2793_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___lam__0(lean_object* v_toPure_2794_, lean_object* v_f_2795_, lean_object* v_b_2796_, lean_object* v_decl_2797_){
_start:
{
if (!lean_is_scalar(v_decl_2797_))
{
lean_object* v_val_2799_; lean_object* v___x_2800_; 
lean_dec(v_toPure_2794_);
v_val_2799_ = lean_ctor_get(v_decl_2797_, 0);
lean_inc(v_val_2799_);
lean_dec_ref_known(v_decl_2797_, 1);
v___x_2800_ = lean_apply_2(v_f_2795_, v_b_2796_, v_val_2799_);
return v___x_2800_;
}
else
{
lean_object* v___x_2798_; 
lean_dec(v_f_2795_);
v___x_2798_ = lean_apply_2(v_toPure_2794_, lean_box(0), v_b_2796_);
return v___x_2798_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg(lean_object* v_inst_2801_, lean_object* v_lctx_2802_, lean_object* v_f_2803_, lean_object* v_init_2804_, lean_object* v_start_2805_){
_start:
{
lean_object* v_toApplicative_2806_; lean_object* v_decls_2807_; lean_object* v_toPure_2808_; lean_object* v___f_2809_; lean_object* v___x_2810_; 
v_toApplicative_2806_ = lean_ctor_get(v_inst_2801_, 0);
v_decls_2807_ = lean_ctor_get(v_lctx_2802_, 1);
lean_inc_ref(v_decls_2807_);
lean_dec_ref(v_lctx_2802_);
v_toPure_2808_ = lean_ctor_get(v_toApplicative_2806_, 1);
lean_inc(v_toPure_2808_);
v___f_2809_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2809_, 0, v_toPure_2808_);
lean_closure_set(v___f_2809_, 1, v_f_2803_);
v___x_2810_ = l_Lean_PersistentArray_foldlM___redArg(v_inst_2801_, v_decls_2807_, v___f_2809_, v_init_2804_, v_start_2805_);
return v___x_2810_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___boxed(lean_object* v_inst_2811_, lean_object* v_lctx_2812_, lean_object* v_f_2813_, lean_object* v_init_2814_, lean_object* v_start_2815_){
_start:
{
lean_object* v_res_2816_; 
v_res_2816_ = l_Lean_LocalContext_foldlM___redArg(v_inst_2811_, v_lctx_2812_, v_f_2813_, v_init_2814_, v_start_2815_);
lean_dec(v_start_2815_);
return v_res_2816_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM(lean_object* v_m_2817_, lean_object* v_00_u03b2_2818_, lean_object* v_inst_2819_, lean_object* v_lctx_2820_, lean_object* v_f_2821_, lean_object* v_init_2822_, lean_object* v_start_2823_){
_start:
{
lean_object* v___x_2824_; 
v___x_2824_ = l_Lean_LocalContext_foldlM___redArg(v_inst_2819_, v_lctx_2820_, v_f_2821_, v_init_2822_, v_start_2823_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___boxed(lean_object* v_m_2825_, lean_object* v_00_u03b2_2826_, lean_object* v_inst_2827_, lean_object* v_lctx_2828_, lean_object* v_f_2829_, lean_object* v_init_2830_, lean_object* v_start_2831_){
_start:
{
lean_object* v_res_2832_; 
v_res_2832_ = l_Lean_LocalContext_foldlM(v_m_2825_, v_00_u03b2_2826_, v_inst_2827_, v_lctx_2828_, v_f_2829_, v_init_2830_, v_start_2831_);
lean_dec(v_start_2831_);
return v_res_2832_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg___lam__0(lean_object* v_toPure_2833_, lean_object* v_f_2834_, lean_object* v_decl_2835_, lean_object* v_b_2836_){
_start:
{
if (!lean_is_scalar(v_decl_2835_))
{
lean_object* v_val_2838_; lean_object* v___x_2839_; 
lean_dec(v_toPure_2833_);
v_val_2838_ = lean_ctor_get(v_decl_2835_, 0);
lean_inc(v_val_2838_);
lean_dec_ref_known(v_decl_2835_, 1);
v___x_2839_ = lean_apply_2(v_f_2834_, v_val_2838_, v_b_2836_);
return v___x_2839_;
}
else
{
lean_object* v___x_2837_; 
lean_dec(v_f_2834_);
v___x_2837_ = lean_apply_2(v_toPure_2833_, lean_box(0), v_b_2836_);
return v___x_2837_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg(lean_object* v_inst_2840_, lean_object* v_lctx_2841_, lean_object* v_f_2842_, lean_object* v_init_2843_){
_start:
{
lean_object* v_toApplicative_2844_; lean_object* v_decls_2845_; lean_object* v_toPure_2846_; lean_object* v___f_2847_; lean_object* v___x_2848_; 
v_toApplicative_2844_ = lean_ctor_get(v_inst_2840_, 0);
v_decls_2845_ = lean_ctor_get(v_lctx_2841_, 1);
lean_inc_ref(v_decls_2845_);
lean_dec_ref(v_lctx_2841_);
v_toPure_2846_ = lean_ctor_get(v_toApplicative_2844_, 1);
lean_inc(v_toPure_2846_);
v___f_2847_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldrM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2847_, 0, v_toPure_2846_);
lean_closure_set(v___f_2847_, 1, v_f_2842_);
v___x_2848_ = l_Lean_PersistentArray_foldrM___redArg(v_inst_2840_, v_decls_2845_, v___f_2847_, v_init_2843_);
return v___x_2848_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM(lean_object* v_m_2849_, lean_object* v_00_u03b2_2850_, lean_object* v_inst_2851_, lean_object* v_lctx_2852_, lean_object* v_f_2853_, lean_object* v_init_2854_){
_start:
{
lean_object* v___x_2855_; 
v___x_2855_ = l_Lean_LocalContext_foldrM___redArg(v_inst_2851_, v_lctx_2852_, v_f_2853_, v_init_2854_);
return v___x_2855_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___lam__0(lean_object* v_toPure_2856_, lean_object* v_f_2857_, lean_object* v_decl_2858_){
_start:
{
if (!lean_is_scalar(v_decl_2858_))
{
lean_object* v_val_2861_; lean_object* v___x_2862_; 
lean_dec(v_toPure_2856_);
v_val_2861_ = lean_ctor_get(v_decl_2858_, 0);
lean_inc(v_val_2861_);
lean_dec_ref_known(v_decl_2858_, 1);
v___x_2862_ = lean_apply_1(v_f_2857_, v_val_2861_);
return v___x_2862_;
}
else
{
lean_object* v___x_2859_; lean_object* v___x_2860_; 
lean_dec(v_f_2857_);
v___x_2859_ = lean_box(0);
v___x_2860_ = lean_apply_2(v_toPure_2856_, lean_box(0), v___x_2859_);
return v___x_2860_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg(lean_object* v_inst_2863_, lean_object* v_lctx_2864_, lean_object* v_f_2865_, lean_object* v_start_2866_){
_start:
{
lean_object* v_toApplicative_2867_; lean_object* v_decls_2868_; lean_object* v_toPure_2869_; lean_object* v___f_2870_; lean_object* v___x_2871_; 
v_toApplicative_2867_ = lean_ctor_get(v_inst_2863_, 0);
v_decls_2868_ = lean_ctor_get(v_lctx_2864_, 1);
lean_inc_ref(v_decls_2868_);
lean_dec_ref(v_lctx_2864_);
v_toPure_2869_ = lean_ctor_get(v_toApplicative_2867_, 1);
lean_inc(v_toPure_2869_);
v___f_2870_ = lean_alloc_closure((void*)(l_Lean_LocalContext_forM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2870_, 0, v_toPure_2869_);
lean_closure_set(v___f_2870_, 1, v_f_2865_);
v___x_2871_ = l_Lean_PersistentArray_forM___redArg(v_inst_2863_, v_decls_2868_, v___f_2870_, v_start_2866_);
return v___x_2871_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___boxed(lean_object* v_inst_2872_, lean_object* v_lctx_2873_, lean_object* v_f_2874_, lean_object* v_start_2875_){
_start:
{
lean_object* v_res_2876_; 
v_res_2876_ = l_Lean_LocalContext_forM___redArg(v_inst_2872_, v_lctx_2873_, v_f_2874_, v_start_2875_);
lean_dec(v_start_2875_);
return v_res_2876_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM(lean_object* v_m_2877_, lean_object* v_inst_2878_, lean_object* v_lctx_2879_, lean_object* v_f_2880_, lean_object* v_start_2881_){
_start:
{
lean_object* v___x_2882_; 
v___x_2882_ = l_Lean_LocalContext_forM___redArg(v_inst_2878_, v_lctx_2879_, v_f_2880_, v_start_2881_);
return v___x_2882_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___boxed(lean_object* v_m_2883_, lean_object* v_inst_2884_, lean_object* v_lctx_2885_, lean_object* v_f_2886_, lean_object* v_start_2887_){
_start:
{
lean_object* v_res_2888_; 
v_res_2888_ = l_Lean_LocalContext_forM(v_m_2883_, v_inst_2884_, v_lctx_2885_, v_f_2886_, v_start_2887_);
lean_dec(v_start_2887_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0(lean_object* v_toPure_2889_, lean_object* v_f_2890_, lean_object* v_decl_2891_){
_start:
{
if (!lean_is_scalar(v_decl_2891_))
{
lean_object* v_val_2894_; lean_object* v___x_2895_; 
lean_dec(v_toPure_2889_);
v_val_2894_ = lean_ctor_get(v_decl_2891_, 0);
lean_inc(v_val_2894_);
lean_dec_ref_known(v_decl_2891_, 1);
v___x_2895_ = lean_apply_1(v_f_2890_, v_val_2894_);
return v___x_2895_;
}
else
{
lean_object* v___x_2892_; lean_object* v___x_2893_; 
lean_dec(v_f_2890_);
v___x_2892_ = lean_box(0);
v___x_2893_ = lean_apply_2(v_toPure_2889_, lean_box(0), v___x_2892_);
return v___x_2893_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg(lean_object* v_inst_2896_, lean_object* v_lctx_2897_, lean_object* v_f_2898_){
_start:
{
lean_object* v_toApplicative_2899_; lean_object* v_decls_2900_; lean_object* v_toPure_2901_; lean_object* v___f_2902_; lean_object* v___x_2903_; 
v_toApplicative_2899_ = lean_ctor_get(v_inst_2896_, 0);
v_decls_2900_ = lean_ctor_get(v_lctx_2897_, 1);
lean_inc_ref(v_decls_2900_);
lean_dec_ref(v_lctx_2897_);
v_toPure_2901_ = lean_ctor_get(v_toApplicative_2899_, 1);
lean_inc(v_toPure_2901_);
v___f_2902_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2902_, 0, v_toPure_2901_);
lean_closure_set(v___f_2902_, 1, v_f_2898_);
v___x_2903_ = l_Lean_PersistentArray_findSomeM_x3f___redArg(v_inst_2896_, v_decls_2900_, v___f_2902_);
return v___x_2903_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f(lean_object* v_m_2904_, lean_object* v_00_u03b2_2905_, lean_object* v_inst_2906_, lean_object* v_lctx_2907_, lean_object* v_f_2908_){
_start:
{
lean_object* v___x_2909_; 
v___x_2909_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v_inst_2906_, v_lctx_2907_, v_f_2908_);
return v___x_2909_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f___redArg(lean_object* v_inst_2910_, lean_object* v_lctx_2911_, lean_object* v_f_2912_){
_start:
{
lean_object* v_toApplicative_2913_; lean_object* v_decls_2914_; lean_object* v_toPure_2915_; lean_object* v___f_2916_; lean_object* v___x_2917_; 
v_toApplicative_2913_ = lean_ctor_get(v_inst_2910_, 0);
v_decls_2914_ = lean_ctor_get(v_lctx_2911_, 1);
lean_inc_ref(v_decls_2914_);
lean_dec_ref(v_lctx_2911_);
v_toPure_2915_ = lean_ctor_get(v_toApplicative_2913_, 1);
lean_inc(v_toPure_2915_);
v___f_2916_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2916_, 0, v_toPure_2915_);
lean_closure_set(v___f_2916_, 1, v_f_2912_);
v___x_2917_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v_inst_2910_, v_decls_2914_, v___f_2916_);
return v___x_2917_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f(lean_object* v_m_2918_, lean_object* v_00_u03b2_2919_, lean_object* v_inst_2920_, lean_object* v_lctx_2921_, lean_object* v_f_2922_){
_start:
{
lean_object* v___x_2923_; 
v___x_2923_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v_inst_2920_, v_lctx_2921_, v_f_2922_);
return v___x_2923_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0(lean_object* v_toPure_2924_, lean_object* v_f_2925_, lean_object* v_d_x3f_2926_, lean_object* v_b_2927_){
_start:
{
if (!lean_is_scalar(v_d_x3f_2926_))
{
lean_object* v_val_2930_; lean_object* v___x_2931_; 
lean_dec(v_toPure_2924_);
v_val_2930_ = lean_ctor_get(v_d_x3f_2926_, 0);
lean_inc(v_val_2930_);
lean_dec_ref_known(v_d_x3f_2926_, 1);
v___x_2931_ = lean_apply_2(v_f_2925_, v_val_2930_, v_b_2927_);
return v___x_2931_;
}
else
{
lean_object* v___x_2928_; lean_object* v___x_2929_; 
lean_dec(v_f_2925_);
v___x_2928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2928_, 0, v_b_2927_);
v___x_2929_ = lean_apply_2(v_toPure_2924_, lean_box(0), v___x_2928_);
return v___x_2929_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(lean_object* v_toPure_2932_, lean_object* v_inst_2933_, lean_object* v_00_u03b2_2934_, lean_object* v_lctx_2935_, lean_object* v_init_2936_, lean_object* v_f_2937_){
_start:
{
lean_object* v_decls_2938_; lean_object* v___f_2939_; lean_object* v___x_2940_; 
v_decls_2938_ = lean_ctor_get(v_lctx_2935_, 1);
v___f_2939_ = lean_alloc_closure((void*)(l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2939_, 0, v_toPure_2932_);
lean_closure_set(v___f_2939_, 1, v_f_2937_);
v___x_2940_ = l_Lean_PersistentArray_forIn___redArg(v_inst_2933_, v_decls_2938_, v_init_2936_, v___f_2939_);
return v___x_2940_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed(lean_object* v_toPure_2941_, lean_object* v_inst_2942_, lean_object* v_00_u03b2_2943_, lean_object* v_lctx_2944_, lean_object* v_init_2945_, lean_object* v_f_2946_){
_start:
{
lean_object* v_res_2947_; 
v_res_2947_ = l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(v_toPure_2941_, v_inst_2942_, v_00_u03b2_2943_, v_lctx_2944_, v_init_2945_, v_f_2946_);
lean_dec_ref(v_lctx_2944_);
return v_res_2947_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(lean_object* v_inst_2948_){
_start:
{
lean_object* v_toApplicative_2949_; lean_object* v_toPure_2950_; lean_object* v___f_2951_; 
v_toApplicative_2949_ = lean_ctor_get(v_inst_2948_, 0);
v_toPure_2950_ = lean_ctor_get(v_toApplicative_2949_, 1);
lean_inc(v_toPure_2950_);
v___f_2951_ = lean_alloc_closure((void*)(l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed), 6, 2);
lean_closure_set(v___f_2951_, 0, v_toPure_2950_);
lean_closure_set(v___f_2951_, 1, v_inst_2948_);
return v___f_2951_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad(lean_object* v_m_2952_, lean_object* v_inst_2953_){
_start:
{
lean_object* v___x_2954_; 
v___x_2954_ = l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(v_inst_2953_);
return v___x_2954_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___lam__0(lean_object* v_f_2955_, lean_object* v_x1_2956_, lean_object* v_x2_2957_){
_start:
{
lean_object* v___x_2958_; 
v___x_2958_ = lean_apply_2(v_f_2955_, v_x1_2956_, v_x2_2957_);
return v___x_2958_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg(lean_object* v_lctx_2978_, lean_object* v_f_2979_, lean_object* v_init_2980_, lean_object* v_start_2981_){
_start:
{
lean_object* v___f_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; 
v___f_2982_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2982_, 0, v_f_2979_);
v___x_2983_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_2984_ = l_Lean_LocalContext_foldlM___redArg(v___x_2983_, v_lctx_2978_, v___f_2982_, v_init_2980_, v_start_2981_);
return v___x_2984_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___boxed(lean_object* v_lctx_2985_, lean_object* v_f_2986_, lean_object* v_init_2987_, lean_object* v_start_2988_){
_start:
{
lean_object* v_res_2989_; 
v_res_2989_ = l_Lean_LocalContext_foldl___redArg(v_lctx_2985_, v_f_2986_, v_init_2987_, v_start_2988_);
lean_dec(v_start_2988_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl(lean_object* v_00_u03b2_2990_, lean_object* v_lctx_2991_, lean_object* v_f_2992_, lean_object* v_init_2993_, lean_object* v_start_2994_){
_start:
{
lean_object* v___f_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; 
v___f_2995_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2995_, 0, v_f_2992_);
v___x_2996_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_2997_ = l_Lean_LocalContext_foldlM___redArg(v___x_2996_, v_lctx_2991_, v___f_2995_, v_init_2993_, v_start_2994_);
return v___x_2997_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___boxed(lean_object* v_00_u03b2_2998_, lean_object* v_lctx_2999_, lean_object* v_f_3000_, lean_object* v_init_3001_, lean_object* v_start_3002_){
_start:
{
lean_object* v_res_3003_; 
v_res_3003_ = l_Lean_LocalContext_foldl(v_00_u03b2_2998_, v_lctx_2999_, v_f_3000_, v_init_3001_, v_start_3002_);
lean_dec(v_start_3002_);
return v_res_3003_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg___lam__0(lean_object* v_f_3004_, lean_object* v_x1_3005_, lean_object* v_x2_3006_){
_start:
{
lean_object* v___x_3007_; 
v___x_3007_ = lean_apply_2(v_f_3004_, v_x1_3005_, v_x2_3006_);
return v___x_3007_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg(lean_object* v_lctx_3008_, lean_object* v_f_3009_, lean_object* v_init_3010_){
_start:
{
lean_object* v___f_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; 
v___f_3011_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3011_, 0, v_f_3009_);
v___x_3012_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3013_ = l_Lean_LocalContext_foldrM___redArg(v___x_3012_, v_lctx_3008_, v___f_3011_, v_init_3010_);
return v___x_3013_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr(lean_object* v_00_u03b2_3014_, lean_object* v_lctx_3015_, lean_object* v_f_3016_, lean_object* v_init_3017_){
_start:
{
lean_object* v___f_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; 
v___f_3018_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3018_, 0, v_f_3016_);
v___x_3019_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3020_ = l_Lean_LocalContext_foldrM___redArg(v___x_3019_, v_lctx_3015_, v___f_3018_, v_init_3017_);
return v___x_3020_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(lean_object* v_as_3021_, size_t v_i_3022_, size_t v_stop_3023_, lean_object* v_b_3024_){
_start:
{
lean_object* v___y_3026_; uint8_t v___x_3030_; 
v___x_3030_ = lean_usize_dec_eq(v_i_3022_, v_stop_3023_);
if (v___x_3030_ == 0)
{
lean_object* v___x_3031_; 
v___x_3031_ = lean_array_uget_borrowed(v_as_3021_, v_i_3022_);
if (!lean_is_scalar(v___x_3031_))
{
lean_object* v___x_3032_; lean_object* v___x_3033_; 
v___x_3032_ = lean_unsigned_to_nat(1u);
v___x_3033_ = lean_nat_add(v_b_3024_, v___x_3032_);
lean_dec(v_b_3024_);
v___y_3026_ = v___x_3033_;
goto v___jp_3025_;
}
else
{
v___y_3026_ = v_b_3024_;
goto v___jp_3025_;
}
}
else
{
return v_b_3024_;
}
v___jp_3025_:
{
size_t v___x_3027_; size_t v___x_3028_; 
v___x_3027_ = ((size_t)1ULL);
v___x_3028_ = lean_usize_add(v_i_3022_, v___x_3027_);
v_i_3022_ = v___x_3028_;
v_b_3024_ = v___y_3026_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2___boxed(lean_object* v_as_3034_, lean_object* v_i_3035_, lean_object* v_stop_3036_, lean_object* v_b_3037_){
_start:
{
size_t v_i_boxed_3038_; size_t v_stop_boxed_3039_; lean_object* v_res_3040_; 
v_i_boxed_3038_ = lean_unbox_usize(v_i_3035_);
lean_dec(v_i_3035_);
v_stop_boxed_3039_ = lean_unbox_usize(v_stop_3036_);
lean_dec(v_stop_3036_);
v_res_3040_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_as_3034_, v_i_boxed_3038_, v_stop_boxed_3039_, v_b_3037_);
lean_dec_ref(v_as_3034_);
return v_res_3040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(lean_object* v_x_3041_, lean_object* v_x_3042_){
_start:
{
if (lean_ptr_tag(v_x_3041_) == 0)
{
lean_object* v_cs_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; uint8_t v___x_3046_; 
v_cs_3043_ = lean_ctor_get(v_x_3041_, 0);
v___x_3044_ = lean_unsigned_to_nat(0u);
v___x_3045_ = lean_array_get_size(v_cs_3043_);
v___x_3046_ = lean_nat_dec_lt(v___x_3044_, v___x_3045_);
if (v___x_3046_ == 0)
{
return v_x_3042_;
}
else
{
size_t v___x_3047_; size_t v___x_3048_; lean_object* v___x_3049_; 
v___x_3047_ = ((size_t)0ULL);
v___x_3048_ = lean_usize_of_nat(v___x_3045_);
v___x_3049_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_cs_3043_, v___x_3047_, v___x_3048_, v_x_3042_);
return v___x_3049_;
}
}
else
{
lean_object* v_vs_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; uint8_t v___x_3053_; 
v_vs_3050_ = lean_ctor_get(v_x_3041_, 0);
v___x_3051_ = lean_unsigned_to_nat(0u);
v___x_3052_ = lean_array_get_size(v_vs_3050_);
v___x_3053_ = lean_nat_dec_lt(v___x_3051_, v___x_3052_);
if (v___x_3053_ == 0)
{
return v_x_3042_;
}
else
{
size_t v___x_3054_; size_t v___x_3055_; lean_object* v___x_3056_; 
v___x_3054_ = ((size_t)0ULL);
v___x_3055_ = lean_usize_of_nat(v___x_3052_);
v___x_3056_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_vs_3050_, v___x_3054_, v___x_3055_, v_x_3042_);
return v___x_3056_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_as_3057_, size_t v_i_3058_, size_t v_stop_3059_, lean_object* v_b_3060_){
_start:
{
uint8_t v___x_3061_; 
v___x_3061_ = lean_usize_dec_eq(v_i_3058_, v_stop_3059_);
if (v___x_3061_ == 0)
{
lean_object* v___x_3062_; lean_object* v___x_3063_; size_t v___x_3064_; size_t v___x_3065_; 
v___x_3062_ = lean_array_uget_borrowed(v_as_3057_, v_i_3058_);
v___x_3063_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v___x_3062_, v_b_3060_);
v___x_3064_ = ((size_t)1ULL);
v___x_3065_ = lean_usize_add(v_i_3058_, v___x_3064_);
v_i_3058_ = v___x_3065_;
v_b_3060_ = v___x_3063_;
goto _start;
}
else
{
return v_b_3060_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_as_3067_, lean_object* v_i_3068_, lean_object* v_stop_3069_, lean_object* v_b_3070_){
_start:
{
size_t v_i_boxed_3071_; size_t v_stop_boxed_3072_; lean_object* v_res_3073_; 
v_i_boxed_3071_ = lean_unbox_usize(v_i_3068_);
lean_dec(v_i_3068_);
v_stop_boxed_3072_ = lean_unbox_usize(v_stop_3069_);
lean_dec(v_stop_3069_);
v_res_3073_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_as_3067_, v_i_boxed_3071_, v_stop_boxed_3072_, v_b_3070_);
lean_dec_ref(v_as_3067_);
return v_res_3073_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3___boxed(lean_object* v_x_3074_, lean_object* v_x_3075_){
_start:
{
lean_object* v_res_3076_; 
v_res_3076_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v_x_3074_, v_x_3075_);
lean_dec_ref(v_x_3074_);
return v_res_3076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(lean_object* v_x_3077_, size_t v_x_3078_, size_t v_x_3079_, lean_object* v_x_3080_){
_start:
{
if (lean_ptr_tag(v_x_3077_) == 0)
{
lean_object* v_cs_3081_; lean_object* v___x_3082_; size_t v___x_3083_; lean_object* v_j_3084_; lean_object* v___x_3085_; size_t v___x_3086_; size_t v___x_3087_; size_t v___x_3088_; size_t v___x_3089_; size_t v___x_3090_; size_t v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; uint8_t v___x_3096_; 
v_cs_3081_ = lean_ctor_get(v_x_3077_, 0);
v___x_3082_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_3083_ = lean_usize_shift_right(v_x_3078_, v_x_3079_);
v_j_3084_ = lean_usize_to_nat(v___x_3083_);
v___x_3085_ = lean_array_get_borrowed(v___x_3082_, v_cs_3081_, v_j_3084_);
v___x_3086_ = ((size_t)1ULL);
v___x_3087_ = lean_usize_shift_left(v___x_3086_, v_x_3079_);
v___x_3088_ = lean_usize_sub(v___x_3087_, v___x_3086_);
v___x_3089_ = lean_usize_land(v_x_3078_, v___x_3088_);
v___x_3090_ = ((size_t)5ULL);
v___x_3091_ = lean_usize_sub(v_x_3079_, v___x_3090_);
v___x_3092_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v___x_3085_, v___x_3089_, v___x_3091_, v_x_3080_);
v___x_3093_ = lean_unsigned_to_nat(1u);
v___x_3094_ = lean_nat_add(v_j_3084_, v___x_3093_);
lean_dec(v_j_3084_);
v___x_3095_ = lean_array_get_size(v_cs_3081_);
v___x_3096_ = lean_nat_dec_lt(v___x_3094_, v___x_3095_);
if (v___x_3096_ == 0)
{
lean_dec(v___x_3094_);
return v___x_3092_;
}
else
{
size_t v___x_3097_; size_t v___x_3098_; lean_object* v___x_3099_; 
v___x_3097_ = lean_usize_of_nat(v___x_3094_);
lean_dec(v___x_3094_);
v___x_3098_ = lean_usize_of_nat(v___x_3095_);
v___x_3099_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_cs_3081_, v___x_3097_, v___x_3098_, v___x_3092_);
return v___x_3099_;
}
}
else
{
lean_object* v_vs_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; uint8_t v___x_3103_; 
v_vs_3100_ = lean_ctor_get(v_x_3077_, 0);
v___x_3101_ = lean_usize_to_nat(v_x_3078_);
v___x_3102_ = lean_array_get_size(v_vs_3100_);
v___x_3103_ = lean_nat_dec_lt(v___x_3101_, v___x_3102_);
if (v___x_3103_ == 0)
{
lean_dec(v___x_3101_);
return v_x_3080_;
}
else
{
size_t v___x_3104_; size_t v___x_3105_; lean_object* v___x_3106_; 
v___x_3104_ = lean_usize_of_nat(v___x_3101_);
lean_dec(v___x_3101_);
v___x_3105_ = lean_usize_of_nat(v___x_3102_);
v___x_3106_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_vs_3100_, v___x_3104_, v___x_3105_, v_x_3080_);
return v___x_3106_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3107_, lean_object* v_x_3108_, lean_object* v_x_3109_, lean_object* v_x_3110_){
_start:
{
size_t v_x_710__boxed_3111_; size_t v_x_711__boxed_3112_; lean_object* v_res_3113_; 
v_x_710__boxed_3111_ = lean_unbox_usize(v_x_3108_);
lean_dec(v_x_3108_);
v_x_711__boxed_3112_ = lean_unbox_usize(v_x_3109_);
lean_dec(v_x_3109_);
v_res_3113_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v_x_3107_, v_x_710__boxed_3111_, v_x_711__boxed_3112_, v_x_3110_);
lean_dec_ref(v_x_3107_);
return v_res_3113_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(lean_object* v_t_3114_, lean_object* v_init_3115_, lean_object* v_start_3116_){
_start:
{
lean_object* v___x_3117_; uint8_t v___x_3118_; 
v___x_3117_ = lean_unsigned_to_nat(0u);
v___x_3118_ = lean_nat_dec_eq(v_start_3116_, v___x_3117_);
if (v___x_3118_ == 0)
{
lean_object* v_root_3119_; lean_object* v_tail_3120_; size_t v_shift_3121_; lean_object* v_tailOff_3122_; uint8_t v___x_3123_; 
v_root_3119_ = lean_ctor_get(v_t_3114_, 0);
v_tail_3120_ = lean_ctor_get(v_t_3114_, 1);
v_shift_3121_ = lean_ctor_get_usize(v_t_3114_, 4);
v_tailOff_3122_ = lean_ctor_get(v_t_3114_, 3);
v___x_3123_ = lean_nat_dec_le(v_tailOff_3122_, v_start_3116_);
if (v___x_3123_ == 0)
{
size_t v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; uint8_t v___x_3127_; 
v___x_3124_ = lean_usize_of_nat(v_start_3116_);
v___x_3125_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v_root_3119_, v___x_3124_, v_shift_3121_, v_init_3115_);
v___x_3126_ = lean_array_get_size(v_tail_3120_);
v___x_3127_ = lean_nat_dec_lt(v___x_3117_, v___x_3126_);
if (v___x_3127_ == 0)
{
return v___x_3125_;
}
else
{
size_t v___x_3128_; size_t v___x_3129_; lean_object* v___x_3130_; 
v___x_3128_ = ((size_t)0ULL);
v___x_3129_ = lean_usize_of_nat(v___x_3126_);
v___x_3130_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3120_, v___x_3128_, v___x_3129_, v___x_3125_);
return v___x_3130_;
}
}
else
{
lean_object* v___x_3131_; lean_object* v___x_3132_; uint8_t v___x_3133_; 
v___x_3131_ = lean_nat_sub(v_start_3116_, v_tailOff_3122_);
v___x_3132_ = lean_array_get_size(v_tail_3120_);
v___x_3133_ = lean_nat_dec_lt(v___x_3131_, v___x_3132_);
if (v___x_3133_ == 0)
{
lean_dec(v___x_3131_);
return v_init_3115_;
}
else
{
size_t v___x_3134_; size_t v___x_3135_; lean_object* v___x_3136_; 
v___x_3134_ = lean_usize_of_nat(v___x_3131_);
lean_dec(v___x_3131_);
v___x_3135_ = lean_usize_of_nat(v___x_3132_);
v___x_3136_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3120_, v___x_3134_, v___x_3135_, v_init_3115_);
return v___x_3136_;
}
}
}
else
{
lean_object* v_root_3137_; lean_object* v_tail_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; uint8_t v___x_3141_; 
v_root_3137_ = lean_ctor_get(v_t_3114_, 0);
v_tail_3138_ = lean_ctor_get(v_t_3114_, 1);
v___x_3139_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v_root_3137_, v_init_3115_);
v___x_3140_ = lean_array_get_size(v_tail_3138_);
v___x_3141_ = lean_nat_dec_lt(v___x_3117_, v___x_3140_);
if (v___x_3141_ == 0)
{
return v___x_3139_;
}
else
{
size_t v___x_3142_; size_t v___x_3143_; lean_object* v___x_3144_; 
v___x_3142_ = ((size_t)0ULL);
v___x_3143_ = lean_usize_of_nat(v___x_3140_);
v___x_3144_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3138_, v___x_3142_, v___x_3143_, v___x_3139_);
return v___x_3144_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0___boxed(lean_object* v_t_3145_, lean_object* v_init_3146_, lean_object* v_start_3147_){
_start:
{
lean_object* v_res_3148_; 
v_res_3148_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(v_t_3145_, v_init_3146_, v_start_3147_);
lean_dec(v_start_3147_);
lean_dec_ref(v_t_3145_);
return v_res_3148_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(lean_object* v_lctx_3149_, lean_object* v_init_3150_, lean_object* v_start_3151_){
_start:
{
lean_object* v_decls_3152_; lean_object* v___x_3153_; 
v_decls_3152_ = lean_ctor_get(v_lctx_3149_, 1);
v___x_3153_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(v_decls_3152_, v_init_3150_, v_start_3151_);
return v___x_3153_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0___boxed(lean_object* v_lctx_3154_, lean_object* v_init_3155_, lean_object* v_start_3156_){
_start:
{
lean_object* v_res_3157_; 
v_res_3157_ = l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(v_lctx_3154_, v_init_3155_, v_start_3156_);
lean_dec(v_start_3156_);
lean_dec_ref(v_lctx_3154_);
return v_res_3157_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_size(lean_object* v_lctx_3158_){
_start:
{
lean_object* v___x_3159_; lean_object* v___x_3160_; 
v___x_3159_ = lean_unsigned_to_nat(0u);
v___x_3160_ = l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(v_lctx_3158_, v___x_3159_, v___x_3159_);
return v___x_3160_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_size___boxed(lean_object* v_lctx_3161_){
_start:
{
lean_object* v_res_3162_; 
v_res_3162_ = l_Lean_LocalContext_size(v_lctx_3161_);
lean_dec_ref(v_lctx_3161_);
return v_res_3162_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg___lam__0(lean_object* v_f_3163_, lean_object* v_x_3164_){
_start:
{
lean_object* v___x_3165_; 
v___x_3165_ = lean_apply_1(v_f_3163_, v_x_3164_);
return v___x_3165_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg(lean_object* v_lctx_3166_, lean_object* v_f_3167_){
_start:
{
lean_object* v___f_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; 
v___f_3168_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3168_, 0, v_f_3167_);
v___x_3169_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3170_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v___x_3169_, v_lctx_3166_, v___f_3168_);
return v___x_3170_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f(lean_object* v_00_u03b2_3171_, lean_object* v_lctx_3172_, lean_object* v_f_3173_){
_start:
{
lean_object* v___f_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; 
v___f_3174_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3174_, 0, v_f_3173_);
v___x_3175_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3176_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v___x_3175_, v_lctx_3172_, v___f_3174_);
return v___x_3176_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f___redArg(lean_object* v_lctx_3177_, lean_object* v_f_3178_){
_start:
{
lean_object* v___f_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___f_3179_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3179_, 0, v_f_3178_);
v___x_3180_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3181_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v___x_3180_, v_lctx_3177_, v___f_3179_);
return v___x_3181_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f(lean_object* v_00_u03b2_3182_, lean_object* v_lctx_3183_, lean_object* v_f_3184_){
_start:
{
lean_object* v___f_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; 
v___f_3185_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3185_, 0, v_f_3184_);
v___x_3186_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3187_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v___x_3186_, v_lctx_3183_, v___f_3185_);
return v___x_3187_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(lean_object* v_val_3188_, lean_object* v_as_3189_, size_t v_i_3190_, size_t v_stop_3191_){
_start:
{
uint8_t v___x_3192_; 
v___x_3192_ = lean_usize_dec_eq(v_i_3190_, v_stop_3191_);
if (v___x_3192_ == 0)
{
uint8_t v___x_3193_; uint8_t v___y_3195_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v_fvarId_3201_; uint8_t v___x_3202_; 
v___x_3193_ = 1;
v___x_3199_ = lean_array_uget_borrowed(v_as_3189_, v_i_3190_);
v___x_3200_ = l_Lean_Expr_fvarId_x21(v___x_3199_);
v_fvarId_3201_ = lean_ctor_get(v_val_3188_, 1);
v___x_3202_ = l_Lean_instBEqFVarId_beq(v___x_3200_, v_fvarId_3201_);
lean_dec(v___x_3200_);
v___y_3195_ = v___x_3202_;
goto v___jp_3194_;
v___jp_3194_:
{
if (v___y_3195_ == 0)
{
size_t v___x_3196_; size_t v___x_3197_; 
v___x_3196_ = ((size_t)1ULL);
v___x_3197_ = lean_usize_add(v_i_3190_, v___x_3196_);
v_i_3190_ = v___x_3197_;
goto _start;
}
else
{
return v___x_3193_;
}
}
}
else
{
uint8_t v___x_3203_; 
v___x_3203_ = 0;
return v___x_3203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0___boxed(lean_object* v_val_3204_, lean_object* v_as_3205_, lean_object* v_i_3206_, lean_object* v_stop_3207_){
_start:
{
size_t v_i_boxed_3208_; size_t v_stop_boxed_3209_; uint8_t v_res_3210_; lean_object* v_r_3211_; 
v_i_boxed_3208_ = lean_unbox_usize(v_i_3206_);
lean_dec(v_i_3206_);
v_stop_boxed_3209_ = lean_unbox_usize(v_stop_3207_);
lean_dec(v_stop_3207_);
v_res_3210_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(v_val_3204_, v_as_3205_, v_i_boxed_3208_, v_stop_boxed_3209_);
lean_dec_ref(v_as_3205_);
lean_dec_ref(v_val_3204_);
v_r_3211_ = lean_box(v_res_3210_);
return v_r_3211_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOfAux(lean_object* v_a_u2081_3212_, lean_object* v_a_u2082_3213_, lean_object* v_exceptFVars_3214_, lean_object* v_i_3215_, lean_object* v_j_3216_){
_start:
{
lean_object* v___y_3218_; lean_object* v___y_3219_; lean_object* v___y_3229_; lean_object* v___y_3230_; lean_object* v_size_3232_; uint8_t v___x_3233_; 
v_size_3232_ = lean_ctor_get(v_a_u2081_3212_, 2);
v___x_3233_ = lean_nat_dec_lt(v_i_3215_, v_size_3232_);
if (v___x_3233_ == 0)
{
uint8_t v___x_3234_; 
lean_dec(v_j_3216_);
lean_dec(v_i_3215_);
v___x_3234_ = 1;
return v___x_3234_;
}
else
{
lean_object* v___x_3235_; lean_object* v___x_3236_; 
v___x_3235_ = lean_box(0);
v___x_3236_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3235_, v_a_u2081_3212_, v_i_3215_);
if (!lean_is_scalar(v___x_3236_))
{
lean_object* v_val_3240_; lean_object* v___x_3250_; lean_object* v___x_3251_; uint8_t v___x_3252_; 
v_val_3240_ = lean_ctor_get(v___x_3236_, 0);
lean_inc(v_val_3240_);
lean_dec_ref_known(v___x_3236_, 1);
v___x_3250_ = lean_unsigned_to_nat(0u);
v___x_3251_ = lean_array_get_size(v_exceptFVars_3214_);
v___x_3252_ = lean_nat_dec_lt(v___x_3250_, v___x_3251_);
if (v___x_3252_ == 0)
{
goto v___jp_3241_;
}
else
{
if (v___x_3252_ == 0)
{
goto v___jp_3241_;
}
else
{
size_t v___x_3253_; size_t v___x_3254_; uint8_t v___x_3255_; 
v___x_3253_ = ((size_t)0ULL);
v___x_3254_ = lean_usize_of_nat(v___x_3251_);
v___x_3255_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(v_val_3240_, v_exceptFVars_3214_, v___x_3253_, v___x_3254_);
if (v___x_3255_ == 0)
{
goto v___jp_3241_;
}
else
{
lean_object* v___x_3256_; lean_object* v___x_3257_; 
lean_dec(v_val_3240_);
v___x_3256_ = lean_unsigned_to_nat(1u);
v___x_3257_ = lean_nat_add(v_i_3215_, v___x_3256_);
lean_dec(v_i_3215_);
v_i_3215_ = v___x_3257_;
goto _start;
}
}
}
v___jp_3241_:
{
lean_object* v_size_3242_; uint8_t v___x_3243_; 
v_size_3242_ = lean_ctor_get(v_a_u2082_3213_, 2);
v___x_3243_ = lean_nat_dec_lt(v_j_3216_, v_size_3242_);
if (v___x_3243_ == 0)
{
lean_dec(v_val_3240_);
lean_dec(v_j_3216_);
lean_dec(v_i_3215_);
return v___x_3243_;
}
else
{
lean_object* v___x_3244_; 
v___x_3244_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3235_, v_a_u2082_3213_, v_j_3216_);
if (!lean_is_scalar(v___x_3244_))
{
lean_object* v_val_3248_; lean_object* v_fvarId_3249_; 
v_val_3248_ = lean_ctor_get(v___x_3244_, 0);
lean_inc(v_val_3248_);
lean_dec_ref_known(v___x_3244_, 1);
v_fvarId_3249_ = lean_ctor_get(v_val_3240_, 1);
lean_inc(v_fvarId_3249_);
lean_dec(v_val_3240_);
v___y_3229_ = v_val_3248_;
v___y_3230_ = v_fvarId_3249_;
goto v___jp_3228_;
}
else
{
lean_object* v___x_3245_; lean_object* v___x_3246_; 
lean_dec(v_val_3240_);
v___x_3245_ = lean_unsigned_to_nat(1u);
v___x_3246_ = lean_nat_add(v_j_3216_, v___x_3245_);
lean_dec(v_j_3216_);
v_j_3216_ = v___x_3246_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3237_; lean_object* v___x_3238_; 
v___x_3237_ = lean_unsigned_to_nat(1u);
v___x_3238_ = lean_nat_add(v_i_3215_, v___x_3237_);
lean_dec(v_i_3215_);
v_i_3215_ = v___x_3238_;
goto _start;
}
}
v___jp_3217_:
{
uint8_t v___x_3220_; 
v___x_3220_ = l_Lean_instBEqFVarId_beq(v___y_3218_, v___y_3219_);
lean_dec(v___y_3219_);
lean_dec(v___y_3218_);
if (v___x_3220_ == 0)
{
lean_object* v___x_3221_; lean_object* v___x_3222_; 
v___x_3221_ = lean_unsigned_to_nat(1u);
v___x_3222_ = lean_nat_add(v_j_3216_, v___x_3221_);
lean_dec(v_j_3216_);
v_j_3216_ = v___x_3222_;
goto _start;
}
else
{
lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; 
v___x_3224_ = lean_unsigned_to_nat(1u);
v___x_3225_ = lean_nat_add(v_i_3215_, v___x_3224_);
lean_dec(v_i_3215_);
v___x_3226_ = lean_nat_add(v_j_3216_, v___x_3224_);
lean_dec(v_j_3216_);
v_i_3215_ = v___x_3225_;
v_j_3216_ = v___x_3226_;
goto _start;
}
}
v___jp_3228_:
{
lean_object* v_fvarId_3231_; 
v_fvarId_3231_ = lean_ctor_get(v___y_3229_, 1);
lean_inc(v_fvarId_3231_);
lean_dec_ref(v___y_3229_);
v___y_3218_ = v___y_3230_;
v___y_3219_ = v_fvarId_3231_;
goto v___jp_3217_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOfAux___boxed(lean_object* v_a_u2081_3259_, lean_object* v_a_u2082_3260_, lean_object* v_exceptFVars_3261_, lean_object* v_i_3262_, lean_object* v_j_3263_){
_start:
{
uint8_t v_res_3264_; lean_object* v_r_3265_; 
v_res_3264_ = l_Lean_LocalContext_isSubPrefixOfAux(v_a_u2081_3259_, v_a_u2082_3260_, v_exceptFVars_3261_, v_i_3262_, v_j_3263_);
lean_dec_ref(v_exceptFVars_3261_);
lean_dec_ref(v_a_u2082_3260_);
lean_dec_ref(v_a_u2081_3259_);
v_r_3265_ = lean_box(v_res_3264_);
return v_r_3265_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOf(lean_object* v_lctx_u2081_3266_, lean_object* v_lctx_u2082_3267_, lean_object* v_exceptFVars_3268_){
_start:
{
lean_object* v_decls_3269_; lean_object* v_decls_3270_; lean_object* v___x_3271_; uint8_t v___x_3272_; 
v_decls_3269_ = lean_ctor_get(v_lctx_u2081_3266_, 1);
v_decls_3270_ = lean_ctor_get(v_lctx_u2082_3267_, 1);
v___x_3271_ = lean_unsigned_to_nat(0u);
v___x_3272_ = l_Lean_LocalContext_isSubPrefixOfAux(v_decls_3269_, v_decls_3270_, v_exceptFVars_3268_, v___x_3271_, v___x_3271_);
return v___x_3272_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOf___boxed(lean_object* v_lctx_u2081_3273_, lean_object* v_lctx_u2082_3274_, lean_object* v_exceptFVars_3275_){
_start:
{
uint8_t v_res_3276_; lean_object* v_r_3277_; 
v_res_3276_ = l_Lean_LocalContext_isSubPrefixOf(v_lctx_u2081_3273_, v_lctx_u2082_3274_, v_exceptFVars_3275_);
lean_dec_ref(v_exceptFVars_3275_);
lean_dec_ref(v_lctx_u2082_3274_);
lean_dec_ref(v_lctx_u2081_3273_);
v_r_3277_ = lean_box(v_res_3276_);
return v_r_3277_;
}
}
static lean_object* _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; 
v___x_3279_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__1));
v___x_3280_ = lean_unsigned_to_nat(14u);
v___x_3281_ = lean_unsigned_to_nat(593u);
v___x_3282_ = ((lean_object*)(l_Lean_LocalContext_mkBinding___lam__0___closed__0));
v___x_3283_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_3284_ = l_mkPanicMessageWithDecl(v___x_3283_, v___x_3282_, v___x_3281_, v___x_3280_, v___x_3279_);
return v___x_3284_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0(lean_object* v_xs_3285_, lean_object* v_lctx_3286_, lean_object* v___x_3287_, uint8_t v_isLambda_3288_, uint8_t v_usedLetOnly_3289_, uint8_t v_generalizeNondepLet_3290_, lean_object* v_i_3291_, lean_object* v_x_3292_, lean_object* v_b_3293_){
_start:
{
lean_object* v_n_3295_; lean_object* v_ty_3296_; uint8_t v_bi_3297_; lean_object* v_x_3301_; lean_object* v___x_3302_; 
v_x_3301_ = lean_array_fget_borrowed(v_xs_3285_, v_i_3291_);
v___x_3302_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3286_, v_x_3301_);
if (!lean_is_scalar(v___x_3302_))
{
lean_object* v_val_3305_; 
v_val_3305_ = lean_ctor_get(v___x_3302_, 0);
lean_inc(v_val_3305_);
lean_dec_ref_known(v___x_3302_, 1);
if (lean_obj_tag(v_val_3305_) == 0)
{
lean_object* v_userName_3306_; lean_object* v_type_3307_; uint8_t v_bi_3308_; 
v_userName_3306_ = lean_ctor_get(v_val_3305_, 2);
lean_inc(v_userName_3306_);
v_type_3307_ = lean_ctor_get(v_val_3305_, 3);
lean_inc_ref(v_type_3307_);
v_bi_3308_ = lean_ctor_get_uint8(v_val_3305_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3305_, 4);
v_n_3295_ = v_userName_3306_;
v_ty_3296_ = v_type_3307_;
v_bi_3297_ = v_bi_3308_;
goto v___jp_3294_;
}
else
{
lean_object* v_userName_3309_; lean_object* v_type_3310_; lean_object* v_value_3311_; uint8_t v_nondep_3312_; uint8_t v___y_3318_; 
v_userName_3309_ = lean_ctor_get(v_val_3305_, 2);
lean_inc(v_userName_3309_);
v_type_3310_ = lean_ctor_get(v_val_3305_, 3);
lean_inc_ref(v_type_3310_);
v_value_3311_ = lean_ctor_get(v_val_3305_, 4);
lean_inc_ref(v_value_3311_);
v_nondep_3312_ = lean_ctor_get_uint8(v_val_3305_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3305_, 5);
if (v_nondep_3312_ == 0)
{
v___y_3318_ = v_nondep_3312_;
goto v___jp_3317_;
}
else
{
if (v_generalizeNondepLet_3290_ == 0)
{
v___y_3318_ = v_generalizeNondepLet_3290_;
goto v___jp_3317_;
}
else
{
uint8_t v___x_3323_; 
lean_dec_ref(v_value_3311_);
v___x_3323_ = 0;
v_n_3295_ = v_userName_3309_;
v_ty_3296_ = v_type_3310_;
v_bi_3297_ = v___x_3323_;
goto v___jp_3294_;
}
}
v___jp_3313_:
{
lean_object* v_ty_3314_; lean_object* v_val_3315_; lean_object* v___x_3316_; 
v_ty_3314_ = lean_expr_abstract_range(v_type_3310_, v_i_3291_, v_xs_3285_);
lean_dec_ref(v_type_3310_);
v_val_3315_ = lean_expr_abstract_range(v_value_3311_, v_i_3291_, v_xs_3285_);
lean_dec_ref(v_value_3311_);
v___x_3316_ = l_Lean_Expr_letE___override(v_userName_3309_, v_ty_3314_, v_val_3315_, v_b_3293_, v_nondep_3312_);
return v___x_3316_;
}
v___jp_3317_:
{
if (v_usedLetOnly_3289_ == 0)
{
goto v___jp_3313_;
}
else
{
if (v___y_3318_ == 0)
{
lean_object* v___x_3319_; uint8_t v___x_3320_; 
v___x_3319_ = lean_unsigned_to_nat(0u);
v___x_3320_ = lean_expr_has_loose_bvar(v_b_3293_, v___x_3319_);
if (v___x_3320_ == 0)
{
lean_object* v___x_3321_; lean_object* v___x_3322_; 
lean_dec_ref(v_value_3311_);
lean_dec_ref(v_type_3310_);
lean_dec(v_userName_3309_);
v___x_3321_ = lean_unsigned_to_nat(1u);
v___x_3322_ = lean_expr_lower_loose_bvars(v_b_3293_, v___x_3321_, v___x_3321_);
lean_dec_ref(v_b_3293_);
return v___x_3322_;
}
else
{
goto v___jp_3313_;
}
}
else
{
goto v___jp_3313_;
}
}
}
}
}
else
{
lean_object* v___x_3303_; lean_object* v___x_3304_; 
lean_dec_ref(v_b_3293_);
v___x_3303_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3304_ = l_panic___redArg(v___x_3287_, v___x_3303_);
return v___x_3304_;
}
v___jp_3294_:
{
lean_object* v_ty_3298_; 
v_ty_3298_ = lean_expr_abstract_range(v_ty_3296_, v_i_3291_, v_xs_3285_);
lean_dec_ref(v_ty_3296_);
if (v_isLambda_3288_ == 0)
{
lean_object* v___x_3299_; 
v___x_3299_ = l_Lean_mkForall(v_n_3295_, v_bi_3297_, v_ty_3298_, v_b_3293_);
return v___x_3299_;
}
else
{
lean_object* v___x_3300_; 
v___x_3300_ = l_Lean_mkLambda(v_n_3295_, v_bi_3297_, v_ty_3298_, v_b_3293_);
return v___x_3300_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0___boxed(lean_object* v_xs_3324_, lean_object* v_lctx_3325_, lean_object* v___x_3326_, lean_object* v_isLambda_3327_, lean_object* v_usedLetOnly_3328_, lean_object* v_generalizeNondepLet_3329_, lean_object* v_i_3330_, lean_object* v_x_3331_, lean_object* v_b_3332_){
_start:
{
uint8_t v_isLambda_boxed_3333_; uint8_t v_usedLetOnly_boxed_3334_; uint8_t v_generalizeNondepLet_boxed_3335_; lean_object* v_res_3336_; 
v_isLambda_boxed_3333_ = lean_unbox(v_isLambda_3327_);
v_usedLetOnly_boxed_3334_ = lean_unbox(v_usedLetOnly_3328_);
v_generalizeNondepLet_boxed_3335_ = lean_unbox(v_generalizeNondepLet_3329_);
v_res_3336_ = l_Lean_LocalContext_mkBinding___lam__0(v_xs_3324_, v_lctx_3325_, v___x_3326_, v_isLambda_boxed_3333_, v_usedLetOnly_boxed_3334_, v_generalizeNondepLet_boxed_3335_, v_i_3330_, v_x_3331_, v_b_3332_);
lean_dec(v_i_3330_);
lean_dec_ref(v___x_3326_);
lean_dec_ref(v_lctx_3325_);
lean_dec_ref(v_xs_3324_);
return v_res_3336_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding(uint8_t v_isLambda_3337_, lean_object* v_lctx_3338_, lean_object* v_xs_3339_, lean_object* v_b_3340_, uint8_t v_usedLetOnly_3341_, uint8_t v_generalizeNondepLet_3342_){
_start:
{
lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___f_3347_; lean_object* v_b_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; 
v___x_3343_ = l_Lean_instInhabitedExpr;
v___x_3344_ = lean_box(v_isLambda_3337_);
v___x_3345_ = lean_box(v_usedLetOnly_3341_);
v___x_3346_ = lean_box(v_generalizeNondepLet_3342_);
lean_inc_ref(v_xs_3339_);
v___f_3347_ = lean_alloc_closure((void*)(l_Lean_LocalContext_mkBinding___lam__0___boxed), 9, 6);
lean_closure_set(v___f_3347_, 0, v_xs_3339_);
lean_closure_set(v___f_3347_, 1, v_lctx_3338_);
lean_closure_set(v___f_3347_, 2, v___x_3343_);
lean_closure_set(v___f_3347_, 3, v___x_3344_);
lean_closure_set(v___f_3347_, 4, v___x_3345_);
lean_closure_set(v___f_3347_, 5, v___x_3346_);
v_b_3348_ = lean_expr_abstract(v_b_3340_, v_xs_3339_);
v___x_3349_ = lean_array_get_size(v_xs_3339_);
lean_dec_ref(v_xs_3339_);
v___x_3350_ = l_Nat_foldRev___redArg(v___x_3349_, v___f_3347_, v_b_3348_);
return v___x_3350_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___boxed(lean_object* v_isLambda_3351_, lean_object* v_lctx_3352_, lean_object* v_xs_3353_, lean_object* v_b_3354_, lean_object* v_usedLetOnly_3355_, lean_object* v_generalizeNondepLet_3356_){
_start:
{
uint8_t v_isLambda_boxed_3357_; uint8_t v_usedLetOnly_boxed_3358_; uint8_t v_generalizeNondepLet_boxed_3359_; lean_object* v_res_3360_; 
v_isLambda_boxed_3357_ = lean_unbox(v_isLambda_3351_);
v_usedLetOnly_boxed_3358_ = lean_unbox(v_usedLetOnly_3355_);
v_generalizeNondepLet_boxed_3359_ = lean_unbox(v_generalizeNondepLet_3356_);
v_res_3360_ = l_Lean_LocalContext_mkBinding(v_isLambda_boxed_3357_, v_lctx_3352_, v_xs_3353_, v_b_3354_, v_usedLetOnly_boxed_3358_, v_generalizeNondepLet_boxed_3359_);
lean_dec_ref(v_b_3354_);
return v_res_3360_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(lean_object* v_xs_3361_, lean_object* v_lctx_3362_, uint8_t v_usedLetOnly_3363_, uint8_t v_generalizeNondepLet_3364_, lean_object* v_x_3365_, lean_object* v_x_3366_){
_start:
{
lean_object* v_zero_3367_; uint8_t v_isZero_3368_; 
v_zero_3367_ = lean_unsigned_to_nat(0u);
v_isZero_3368_ = lean_nat_dec_eq(v_x_3365_, v_zero_3367_);
if (v_isZero_3368_ == 1)
{
lean_dec(v_x_3365_);
return v_x_3366_;
}
else
{
lean_object* v_one_3369_; lean_object* v_n_3370_; lean_object* v_n_3372_; lean_object* v_ty_3373_; uint8_t v_bi_3374_; lean_object* v_x_3378_; lean_object* v___x_3379_; 
v_one_3369_ = lean_unsigned_to_nat(1u);
v_n_3370_ = lean_nat_sub(v_x_3365_, v_one_3369_);
lean_dec(v_x_3365_);
v_x_3378_ = lean_array_fget_borrowed(v_xs_3361_, v_n_3370_);
v___x_3379_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3362_, v_x_3378_);
if (!lean_is_scalar(v___x_3379_))
{
lean_object* v_val_3383_; 
v_val_3383_ = lean_ctor_get(v___x_3379_, 0);
lean_inc(v_val_3383_);
lean_dec_ref_known(v___x_3379_, 1);
if (lean_obj_tag(v_val_3383_) == 0)
{
lean_object* v_userName_3384_; lean_object* v_type_3385_; uint8_t v_bi_3386_; 
v_userName_3384_ = lean_ctor_get(v_val_3383_, 2);
lean_inc(v_userName_3384_);
v_type_3385_ = lean_ctor_get(v_val_3383_, 3);
lean_inc_ref(v_type_3385_);
v_bi_3386_ = lean_ctor_get_uint8(v_val_3383_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3383_, 4);
v_n_3372_ = v_userName_3384_;
v_ty_3373_ = v_type_3385_;
v_bi_3374_ = v_bi_3386_;
goto v___jp_3371_;
}
else
{
lean_object* v_userName_3387_; lean_object* v_type_3388_; lean_object* v_value_3389_; uint8_t v_nondep_3390_; uint8_t v___y_3397_; 
v_userName_3387_ = lean_ctor_get(v_val_3383_, 2);
lean_inc(v_userName_3387_);
v_type_3388_ = lean_ctor_get(v_val_3383_, 3);
lean_inc_ref(v_type_3388_);
v_value_3389_ = lean_ctor_get(v_val_3383_, 4);
lean_inc_ref(v_value_3389_);
v_nondep_3390_ = lean_ctor_get_uint8(v_val_3383_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3383_, 5);
if (v_nondep_3390_ == 0)
{
v___y_3397_ = v_nondep_3390_;
goto v___jp_3396_;
}
else
{
if (v_generalizeNondepLet_3364_ == 0)
{
v___y_3397_ = v_generalizeNondepLet_3364_;
goto v___jp_3396_;
}
else
{
uint8_t v___x_3401_; 
lean_dec_ref(v_value_3389_);
v___x_3401_ = 0;
v_n_3372_ = v_userName_3387_;
v_ty_3373_ = v_type_3388_;
v_bi_3374_ = v___x_3401_;
goto v___jp_3371_;
}
}
v___jp_3391_:
{
lean_object* v_ty_3392_; lean_object* v_val_3393_; lean_object* v___x_3394_; 
v_ty_3392_ = lean_expr_abstract_range(v_type_3388_, v_n_3370_, v_xs_3361_);
lean_dec_ref(v_type_3388_);
v_val_3393_ = lean_expr_abstract_range(v_value_3389_, v_n_3370_, v_xs_3361_);
lean_dec_ref(v_value_3389_);
v___x_3394_ = l_Lean_Expr_letE___override(v_userName_3387_, v_ty_3392_, v_val_3393_, v_x_3366_, v_nondep_3390_);
v_x_3365_ = v_n_3370_;
v_x_3366_ = v___x_3394_;
goto _start;
}
v___jp_3396_:
{
if (v_usedLetOnly_3363_ == 0)
{
goto v___jp_3391_;
}
else
{
if (v___y_3397_ == 0)
{
uint8_t v___x_3398_; 
v___x_3398_ = lean_expr_has_loose_bvar(v_x_3366_, v_zero_3367_);
if (v___x_3398_ == 0)
{
lean_object* v___x_3399_; 
lean_dec_ref(v_value_3389_);
lean_dec_ref(v_type_3388_);
lean_dec(v_userName_3387_);
v___x_3399_ = lean_expr_lower_loose_bvars(v_x_3366_, v_one_3369_, v_one_3369_);
lean_dec_ref(v_x_3366_);
v_x_3365_ = v_n_3370_;
v_x_3366_ = v___x_3399_;
goto _start;
}
else
{
goto v___jp_3391_;
}
}
else
{
goto v___jp_3391_;
}
}
}
}
}
else
{
lean_object* v___x_3380_; lean_object* v___x_3381_; 
lean_dec_ref(v_x_3366_);
v___x_3380_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3381_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3380_);
v_x_3365_ = v_n_3370_;
v_x_3366_ = v___x_3381_;
goto _start;
}
v___jp_3371_:
{
lean_object* v_ty_3375_; lean_object* v___x_3376_; 
v_ty_3375_ = lean_expr_abstract_range(v_ty_3373_, v_n_3370_, v_xs_3361_);
lean_dec_ref(v_ty_3373_);
v___x_3376_ = l_Lean_mkLambda(v_n_3372_, v_bi_3374_, v_ty_3375_, v_x_3366_);
v_x_3365_ = v_n_3370_;
v_x_3366_ = v___x_3376_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0___boxed(lean_object* v_xs_3402_, lean_object* v_lctx_3403_, lean_object* v_usedLetOnly_3404_, lean_object* v_generalizeNondepLet_3405_, lean_object* v_x_3406_, lean_object* v_x_3407_){
_start:
{
uint8_t v_usedLetOnly_boxed_3408_; uint8_t v_generalizeNondepLet_boxed_3409_; lean_object* v_res_3410_; 
v_usedLetOnly_boxed_3408_ = lean_unbox(v_usedLetOnly_3404_);
v_generalizeNondepLet_boxed_3409_ = lean_unbox(v_generalizeNondepLet_3405_);
v_res_3410_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3402_, v_lctx_3403_, v_usedLetOnly_boxed_3408_, v_generalizeNondepLet_boxed_3409_, v_x_3406_, v_x_3407_);
lean_dec_ref(v_lctx_3403_);
lean_dec_ref(v_xs_3402_);
return v_res_3410_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(lean_object* v_xs_3411_, lean_object* v_lctx_3412_, uint8_t v_usedLetOnly_3413_, uint8_t v_generalizeNondepLet_3414_, lean_object* v_x_3415_, lean_object* v_x_3416_){
_start:
{
lean_object* v_zero_3417_; uint8_t v_isZero_3418_; 
v_zero_3417_ = lean_unsigned_to_nat(0u);
v_isZero_3418_ = lean_nat_dec_eq(v_x_3415_, v_zero_3417_);
if (v_isZero_3418_ == 1)
{
return v_x_3416_;
}
else
{
lean_object* v_one_3419_; lean_object* v_n_3420_; lean_object* v_n_3422_; lean_object* v_ty_3423_; uint8_t v_bi_3424_; lean_object* v_x_3428_; lean_object* v___x_3429_; 
v_one_3419_ = lean_unsigned_to_nat(1u);
v_n_3420_ = lean_nat_sub(v_x_3415_, v_one_3419_);
v_x_3428_ = lean_array_fget_borrowed(v_xs_3411_, v_n_3420_);
v___x_3429_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3412_, v_x_3428_);
if (!lean_is_scalar(v___x_3429_))
{
lean_object* v_val_3433_; 
v_val_3433_ = lean_ctor_get(v___x_3429_, 0);
lean_inc(v_val_3433_);
lean_dec_ref_known(v___x_3429_, 1);
if (lean_obj_tag(v_val_3433_) == 0)
{
lean_object* v_userName_3434_; lean_object* v_type_3435_; uint8_t v_bi_3436_; 
v_userName_3434_ = lean_ctor_get(v_val_3433_, 2);
lean_inc(v_userName_3434_);
v_type_3435_ = lean_ctor_get(v_val_3433_, 3);
lean_inc_ref(v_type_3435_);
v_bi_3436_ = lean_ctor_get_uint8(v_val_3433_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3433_, 4);
v_n_3422_ = v_userName_3434_;
v_ty_3423_ = v_type_3435_;
v_bi_3424_ = v_bi_3436_;
goto v___jp_3421_;
}
else
{
lean_object* v_userName_3437_; lean_object* v_type_3438_; lean_object* v_value_3439_; uint8_t v_nondep_3440_; uint8_t v___y_3447_; 
v_userName_3437_ = lean_ctor_get(v_val_3433_, 2);
lean_inc(v_userName_3437_);
v_type_3438_ = lean_ctor_get(v_val_3433_, 3);
lean_inc_ref(v_type_3438_);
v_value_3439_ = lean_ctor_get(v_val_3433_, 4);
lean_inc_ref(v_value_3439_);
v_nondep_3440_ = lean_ctor_get_uint8(v_val_3433_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3433_, 5);
if (v_nondep_3440_ == 0)
{
v___y_3447_ = v_nondep_3440_;
goto v___jp_3446_;
}
else
{
if (v_generalizeNondepLet_3414_ == 0)
{
v___y_3447_ = v_generalizeNondepLet_3414_;
goto v___jp_3446_;
}
else
{
uint8_t v___x_3451_; 
lean_dec_ref(v_value_3439_);
v___x_3451_ = 0;
v_n_3422_ = v_userName_3437_;
v_ty_3423_ = v_type_3438_;
v_bi_3424_ = v___x_3451_;
goto v___jp_3421_;
}
}
v___jp_3441_:
{
lean_object* v_ty_3442_; lean_object* v_val_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; 
v_ty_3442_ = lean_expr_abstract_range(v_type_3438_, v_n_3420_, v_xs_3411_);
lean_dec_ref(v_type_3438_);
v_val_3443_ = lean_expr_abstract_range(v_value_3439_, v_n_3420_, v_xs_3411_);
lean_dec_ref(v_value_3439_);
v___x_3444_ = l_Lean_Expr_letE___override(v_userName_3437_, v_ty_3442_, v_val_3443_, v_x_3416_, v_nondep_3440_);
v___x_3445_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3411_, v_lctx_3412_, v_usedLetOnly_3413_, v_generalizeNondepLet_3414_, v_n_3420_, v___x_3444_);
return v___x_3445_;
}
v___jp_3446_:
{
if (v_usedLetOnly_3413_ == 0)
{
goto v___jp_3441_;
}
else
{
if (v___y_3447_ == 0)
{
uint8_t v___x_3448_; 
v___x_3448_ = lean_expr_has_loose_bvar(v_x_3416_, v_zero_3417_);
if (v___x_3448_ == 0)
{
lean_object* v___x_3449_; lean_object* v___x_3450_; 
lean_dec_ref(v_value_3439_);
lean_dec_ref(v_type_3438_);
lean_dec(v_userName_3437_);
v___x_3449_ = lean_expr_lower_loose_bvars(v_x_3416_, v_one_3419_, v_one_3419_);
lean_dec_ref(v_x_3416_);
v___x_3450_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3411_, v_lctx_3412_, v_usedLetOnly_3413_, v_generalizeNondepLet_3414_, v_n_3420_, v___x_3449_);
return v___x_3450_;
}
else
{
goto v___jp_3441_;
}
}
else
{
goto v___jp_3441_;
}
}
}
}
}
else
{
lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; 
lean_dec_ref(v_x_3416_);
v___x_3430_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3431_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3430_);
v___x_3432_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3411_, v_lctx_3412_, v_usedLetOnly_3413_, v_generalizeNondepLet_3414_, v_n_3420_, v___x_3431_);
return v___x_3432_;
}
v___jp_3421_:
{
lean_object* v_ty_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; 
v_ty_3425_ = lean_expr_abstract_range(v_ty_3423_, v_n_3420_, v_xs_3411_);
lean_dec_ref(v_ty_3423_);
v___x_3426_ = l_Lean_mkLambda(v_n_3422_, v_bi_3424_, v_ty_3425_, v_x_3416_);
v___x_3427_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3411_, v_lctx_3412_, v_usedLetOnly_3413_, v_generalizeNondepLet_3414_, v_n_3420_, v___x_3426_);
return v___x_3427_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0___boxed(lean_object* v_xs_3452_, lean_object* v_lctx_3453_, lean_object* v_usedLetOnly_3454_, lean_object* v_generalizeNondepLet_3455_, lean_object* v_x_3456_, lean_object* v_x_3457_){
_start:
{
uint8_t v_usedLetOnly_boxed_3458_; uint8_t v_generalizeNondepLet_boxed_3459_; lean_object* v_res_3460_; 
v_usedLetOnly_boxed_3458_ = lean_unbox(v_usedLetOnly_3454_);
v_generalizeNondepLet_boxed_3459_ = lean_unbox(v_generalizeNondepLet_3455_);
v_res_3460_ = l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(v_xs_3452_, v_lctx_3453_, v_usedLetOnly_boxed_3458_, v_generalizeNondepLet_boxed_3459_, v_x_3456_, v_x_3457_);
lean_dec(v_x_3456_);
lean_dec_ref(v_lctx_3453_);
lean_dec_ref(v_xs_3452_);
return v_res_3460_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda(lean_object* v_lctx_3461_, lean_object* v_xs_3462_, lean_object* v_b_3463_, uint8_t v_usedLetOnly_3464_, uint8_t v_generalizeNondepLet_3465_){
_start:
{
lean_object* v_b_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; 
v_b_3466_ = lean_expr_abstract(v_b_3463_, v_xs_3462_);
v___x_3467_ = lean_array_get_size(v_xs_3462_);
v___x_3468_ = l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(v_xs_3462_, v_lctx_3461_, v_usedLetOnly_3464_, v_generalizeNondepLet_3465_, v___x_3467_, v_b_3466_);
return v___x_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda___boxed(lean_object* v_lctx_3469_, lean_object* v_xs_3470_, lean_object* v_b_3471_, lean_object* v_usedLetOnly_3472_, lean_object* v_generalizeNondepLet_3473_){
_start:
{
uint8_t v_usedLetOnly_boxed_3474_; uint8_t v_generalizeNondepLet_boxed_3475_; lean_object* v_res_3476_; 
v_usedLetOnly_boxed_3474_ = lean_unbox(v_usedLetOnly_3472_);
v_generalizeNondepLet_boxed_3475_ = lean_unbox(v_generalizeNondepLet_3473_);
v_res_3476_ = l_Lean_LocalContext_mkLambda(v_lctx_3469_, v_xs_3470_, v_b_3471_, v_usedLetOnly_boxed_3474_, v_generalizeNondepLet_boxed_3475_);
lean_dec_ref(v_b_3471_);
lean_dec_ref(v_xs_3470_);
lean_dec_ref(v_lctx_3469_);
return v_res_3476_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(lean_object* v_xs_3477_, lean_object* v_lctx_3478_, uint8_t v_usedLetOnly_3479_, uint8_t v_generalizeNondepLet_3480_, lean_object* v_x_3481_, lean_object* v_x_3482_){
_start:
{
lean_object* v_zero_3483_; uint8_t v_isZero_3484_; 
v_zero_3483_ = lean_unsigned_to_nat(0u);
v_isZero_3484_ = lean_nat_dec_eq(v_x_3481_, v_zero_3483_);
if (v_isZero_3484_ == 1)
{
lean_dec(v_x_3481_);
return v_x_3482_;
}
else
{
lean_object* v_one_3485_; lean_object* v_n_3486_; lean_object* v_n_3488_; lean_object* v_ty_3489_; uint8_t v_bi_3490_; lean_object* v_x_3494_; lean_object* v___x_3495_; 
v_one_3485_ = lean_unsigned_to_nat(1u);
v_n_3486_ = lean_nat_sub(v_x_3481_, v_one_3485_);
lean_dec(v_x_3481_);
v_x_3494_ = lean_array_fget_borrowed(v_xs_3477_, v_n_3486_);
v___x_3495_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3478_, v_x_3494_);
if (!lean_is_scalar(v___x_3495_))
{
lean_object* v_val_3499_; 
v_val_3499_ = lean_ctor_get(v___x_3495_, 0);
lean_inc(v_val_3499_);
lean_dec_ref_known(v___x_3495_, 1);
if (lean_obj_tag(v_val_3499_) == 0)
{
lean_object* v_userName_3500_; lean_object* v_type_3501_; uint8_t v_bi_3502_; 
v_userName_3500_ = lean_ctor_get(v_val_3499_, 2);
lean_inc(v_userName_3500_);
v_type_3501_ = lean_ctor_get(v_val_3499_, 3);
lean_inc_ref(v_type_3501_);
v_bi_3502_ = lean_ctor_get_uint8(v_val_3499_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3499_, 4);
v_n_3488_ = v_userName_3500_;
v_ty_3489_ = v_type_3501_;
v_bi_3490_ = v_bi_3502_;
goto v___jp_3487_;
}
else
{
lean_object* v_userName_3503_; lean_object* v_type_3504_; lean_object* v_value_3505_; uint8_t v_nondep_3506_; uint8_t v___y_3513_; 
v_userName_3503_ = lean_ctor_get(v_val_3499_, 2);
lean_inc(v_userName_3503_);
v_type_3504_ = lean_ctor_get(v_val_3499_, 3);
lean_inc_ref(v_type_3504_);
v_value_3505_ = lean_ctor_get(v_val_3499_, 4);
lean_inc_ref(v_value_3505_);
v_nondep_3506_ = lean_ctor_get_uint8(v_val_3499_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3499_, 5);
if (v_nondep_3506_ == 0)
{
v___y_3513_ = v_nondep_3506_;
goto v___jp_3512_;
}
else
{
if (v_generalizeNondepLet_3480_ == 0)
{
v___y_3513_ = v_generalizeNondepLet_3480_;
goto v___jp_3512_;
}
else
{
uint8_t v___x_3517_; 
lean_dec_ref(v_value_3505_);
v___x_3517_ = 0;
v_n_3488_ = v_userName_3503_;
v_ty_3489_ = v_type_3504_;
v_bi_3490_ = v___x_3517_;
goto v___jp_3487_;
}
}
v___jp_3507_:
{
lean_object* v_ty_3508_; lean_object* v_val_3509_; lean_object* v___x_3510_; 
v_ty_3508_ = lean_expr_abstract_range(v_type_3504_, v_n_3486_, v_xs_3477_);
lean_dec_ref(v_type_3504_);
v_val_3509_ = lean_expr_abstract_range(v_value_3505_, v_n_3486_, v_xs_3477_);
lean_dec_ref(v_value_3505_);
v___x_3510_ = l_Lean_Expr_letE___override(v_userName_3503_, v_ty_3508_, v_val_3509_, v_x_3482_, v_nondep_3506_);
v_x_3481_ = v_n_3486_;
v_x_3482_ = v___x_3510_;
goto _start;
}
v___jp_3512_:
{
if (v_usedLetOnly_3479_ == 0)
{
goto v___jp_3507_;
}
else
{
if (v___y_3513_ == 0)
{
uint8_t v___x_3514_; 
v___x_3514_ = lean_expr_has_loose_bvar(v_x_3482_, v_zero_3483_);
if (v___x_3514_ == 0)
{
lean_object* v___x_3515_; 
lean_dec_ref(v_value_3505_);
lean_dec_ref(v_type_3504_);
lean_dec(v_userName_3503_);
v___x_3515_ = lean_expr_lower_loose_bvars(v_x_3482_, v_one_3485_, v_one_3485_);
lean_dec_ref(v_x_3482_);
v_x_3481_ = v_n_3486_;
v_x_3482_ = v___x_3515_;
goto _start;
}
else
{
goto v___jp_3507_;
}
}
else
{
goto v___jp_3507_;
}
}
}
}
}
else
{
lean_object* v___x_3496_; lean_object* v___x_3497_; 
lean_dec_ref(v_x_3482_);
v___x_3496_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3497_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3496_);
v_x_3481_ = v_n_3486_;
v_x_3482_ = v___x_3497_;
goto _start;
}
v___jp_3487_:
{
lean_object* v_ty_3491_; lean_object* v___x_3492_; 
v_ty_3491_ = lean_expr_abstract_range(v_ty_3489_, v_n_3486_, v_xs_3477_);
lean_dec_ref(v_ty_3489_);
v___x_3492_ = l_Lean_mkForall(v_n_3488_, v_bi_3490_, v_ty_3491_, v_x_3482_);
v_x_3481_ = v_n_3486_;
v_x_3482_ = v___x_3492_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0___boxed(lean_object* v_xs_3518_, lean_object* v_lctx_3519_, lean_object* v_usedLetOnly_3520_, lean_object* v_generalizeNondepLet_3521_, lean_object* v_x_3522_, lean_object* v_x_3523_){
_start:
{
uint8_t v_usedLetOnly_boxed_3524_; uint8_t v_generalizeNondepLet_boxed_3525_; lean_object* v_res_3526_; 
v_usedLetOnly_boxed_3524_ = lean_unbox(v_usedLetOnly_3520_);
v_generalizeNondepLet_boxed_3525_ = lean_unbox(v_generalizeNondepLet_3521_);
v_res_3526_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3518_, v_lctx_3519_, v_usedLetOnly_boxed_3524_, v_generalizeNondepLet_boxed_3525_, v_x_3522_, v_x_3523_);
lean_dec_ref(v_lctx_3519_);
lean_dec_ref(v_xs_3518_);
return v_res_3526_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(lean_object* v_xs_3527_, lean_object* v_lctx_3528_, uint8_t v_usedLetOnly_3529_, uint8_t v_generalizeNondepLet_3530_, lean_object* v_x_3531_, lean_object* v_x_3532_){
_start:
{
lean_object* v_zero_3533_; uint8_t v_isZero_3534_; 
v_zero_3533_ = lean_unsigned_to_nat(0u);
v_isZero_3534_ = lean_nat_dec_eq(v_x_3531_, v_zero_3533_);
if (v_isZero_3534_ == 1)
{
return v_x_3532_;
}
else
{
lean_object* v_one_3535_; lean_object* v_n_3536_; lean_object* v_n_3538_; lean_object* v_ty_3539_; uint8_t v_bi_3540_; lean_object* v_x_3544_; lean_object* v___x_3545_; 
v_one_3535_ = lean_unsigned_to_nat(1u);
v_n_3536_ = lean_nat_sub(v_x_3531_, v_one_3535_);
v_x_3544_ = lean_array_fget_borrowed(v_xs_3527_, v_n_3536_);
v___x_3545_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3528_, v_x_3544_);
if (!lean_is_scalar(v___x_3545_))
{
lean_object* v_val_3549_; 
v_val_3549_ = lean_ctor_get(v___x_3545_, 0);
lean_inc(v_val_3549_);
lean_dec_ref_known(v___x_3545_, 1);
if (lean_obj_tag(v_val_3549_) == 0)
{
lean_object* v_userName_3550_; lean_object* v_type_3551_; uint8_t v_bi_3552_; 
v_userName_3550_ = lean_ctor_get(v_val_3549_, 2);
lean_inc(v_userName_3550_);
v_type_3551_ = lean_ctor_get(v_val_3549_, 3);
lean_inc_ref(v_type_3551_);
v_bi_3552_ = lean_ctor_get_uint8(v_val_3549_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3549_, 4);
v_n_3538_ = v_userName_3550_;
v_ty_3539_ = v_type_3551_;
v_bi_3540_ = v_bi_3552_;
goto v___jp_3537_;
}
else
{
lean_object* v_userName_3553_; lean_object* v_type_3554_; lean_object* v_value_3555_; uint8_t v_nondep_3556_; uint8_t v___y_3563_; 
v_userName_3553_ = lean_ctor_get(v_val_3549_, 2);
lean_inc(v_userName_3553_);
v_type_3554_ = lean_ctor_get(v_val_3549_, 3);
lean_inc_ref(v_type_3554_);
v_value_3555_ = lean_ctor_get(v_val_3549_, 4);
lean_inc_ref(v_value_3555_);
v_nondep_3556_ = lean_ctor_get_uint8(v_val_3549_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3549_, 5);
if (v_nondep_3556_ == 0)
{
v___y_3563_ = v_nondep_3556_;
goto v___jp_3562_;
}
else
{
if (v_generalizeNondepLet_3530_ == 0)
{
v___y_3563_ = v_generalizeNondepLet_3530_;
goto v___jp_3562_;
}
else
{
uint8_t v___x_3567_; 
lean_dec_ref(v_value_3555_);
v___x_3567_ = 0;
v_n_3538_ = v_userName_3553_;
v_ty_3539_ = v_type_3554_;
v_bi_3540_ = v___x_3567_;
goto v___jp_3537_;
}
}
v___jp_3557_:
{
lean_object* v_ty_3558_; lean_object* v_val_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; 
v_ty_3558_ = lean_expr_abstract_range(v_type_3554_, v_n_3536_, v_xs_3527_);
lean_dec_ref(v_type_3554_);
v_val_3559_ = lean_expr_abstract_range(v_value_3555_, v_n_3536_, v_xs_3527_);
lean_dec_ref(v_value_3555_);
v___x_3560_ = l_Lean_Expr_letE___override(v_userName_3553_, v_ty_3558_, v_val_3559_, v_x_3532_, v_nondep_3556_);
v___x_3561_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3527_, v_lctx_3528_, v_usedLetOnly_3529_, v_generalizeNondepLet_3530_, v_n_3536_, v___x_3560_);
return v___x_3561_;
}
v___jp_3562_:
{
if (v_usedLetOnly_3529_ == 0)
{
goto v___jp_3557_;
}
else
{
if (v___y_3563_ == 0)
{
uint8_t v___x_3564_; 
v___x_3564_ = lean_expr_has_loose_bvar(v_x_3532_, v_zero_3533_);
if (v___x_3564_ == 0)
{
lean_object* v___x_3565_; lean_object* v___x_3566_; 
lean_dec_ref(v_value_3555_);
lean_dec_ref(v_type_3554_);
lean_dec(v_userName_3553_);
v___x_3565_ = lean_expr_lower_loose_bvars(v_x_3532_, v_one_3535_, v_one_3535_);
lean_dec_ref(v_x_3532_);
v___x_3566_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3527_, v_lctx_3528_, v_usedLetOnly_3529_, v_generalizeNondepLet_3530_, v_n_3536_, v___x_3565_);
return v___x_3566_;
}
else
{
goto v___jp_3557_;
}
}
else
{
goto v___jp_3557_;
}
}
}
}
}
else
{
lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; 
lean_dec_ref(v_x_3532_);
v___x_3546_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3547_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3546_);
v___x_3548_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3527_, v_lctx_3528_, v_usedLetOnly_3529_, v_generalizeNondepLet_3530_, v_n_3536_, v___x_3547_);
return v___x_3548_;
}
v___jp_3537_:
{
lean_object* v_ty_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; 
v_ty_3541_ = lean_expr_abstract_range(v_ty_3539_, v_n_3536_, v_xs_3527_);
lean_dec_ref(v_ty_3539_);
v___x_3542_ = l_Lean_mkForall(v_n_3538_, v_bi_3540_, v_ty_3541_, v_x_3532_);
v___x_3543_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3527_, v_lctx_3528_, v_usedLetOnly_3529_, v_generalizeNondepLet_3530_, v_n_3536_, v___x_3542_);
return v___x_3543_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0___boxed(lean_object* v_xs_3568_, lean_object* v_lctx_3569_, lean_object* v_usedLetOnly_3570_, lean_object* v_generalizeNondepLet_3571_, lean_object* v_x_3572_, lean_object* v_x_3573_){
_start:
{
uint8_t v_usedLetOnly_boxed_3574_; uint8_t v_generalizeNondepLet_boxed_3575_; lean_object* v_res_3576_; 
v_usedLetOnly_boxed_3574_ = lean_unbox(v_usedLetOnly_3570_);
v_generalizeNondepLet_boxed_3575_ = lean_unbox(v_generalizeNondepLet_3571_);
v_res_3576_ = l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(v_xs_3568_, v_lctx_3569_, v_usedLetOnly_boxed_3574_, v_generalizeNondepLet_boxed_3575_, v_x_3572_, v_x_3573_);
lean_dec(v_x_3572_);
lean_dec_ref(v_lctx_3569_);
lean_dec_ref(v_xs_3568_);
return v_res_3576_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall(lean_object* v_lctx_3577_, lean_object* v_xs_3578_, lean_object* v_b_3579_, uint8_t v_usedLetOnly_3580_, uint8_t v_generalizeNondepLet_3581_){
_start:
{
lean_object* v_b_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; 
v_b_3582_ = lean_expr_abstract(v_b_3579_, v_xs_3578_);
v___x_3583_ = lean_array_get_size(v_xs_3578_);
v___x_3584_ = l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(v_xs_3578_, v_lctx_3577_, v_usedLetOnly_3580_, v_generalizeNondepLet_3581_, v___x_3583_, v_b_3582_);
return v___x_3584_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall___boxed(lean_object* v_lctx_3585_, lean_object* v_xs_3586_, lean_object* v_b_3587_, lean_object* v_usedLetOnly_3588_, lean_object* v_generalizeNondepLet_3589_){
_start:
{
uint8_t v_usedLetOnly_boxed_3590_; uint8_t v_generalizeNondepLet_boxed_3591_; lean_object* v_res_3592_; 
v_usedLetOnly_boxed_3590_ = lean_unbox(v_usedLetOnly_3588_);
v_generalizeNondepLet_boxed_3591_ = lean_unbox(v_generalizeNondepLet_3589_);
v_res_3592_ = l_Lean_LocalContext_mkForall(v_lctx_3585_, v_xs_3586_, v_b_3587_, v_usedLetOnly_boxed_3590_, v_generalizeNondepLet_boxed_3591_);
lean_dec_ref(v_b_3587_);
lean_dec_ref(v_xs_3586_);
lean_dec_ref(v_lctx_3585_);
return v_res_3592_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg___lam__0(lean_object* v_toPure_3593_, lean_object* v_p_3594_, lean_object* v_d_3595_){
_start:
{
if (!lean_is_scalar(v_d_3595_))
{
lean_object* v_val_3599_; lean_object* v___x_3600_; 
lean_dec(v_toPure_3593_);
v_val_3599_ = lean_ctor_get(v_d_3595_, 0);
lean_inc(v_val_3599_);
lean_dec_ref_known(v_d_3595_, 1);
v___x_3600_ = lean_apply_1(v_p_3594_, v_val_3599_);
return v___x_3600_;
}
else
{
uint8_t v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; 
lean_dec(v_p_3594_);
v___x_3596_ = 0;
v___x_3597_ = lean_box(v___x_3596_);
v___x_3598_ = lean_apply_2(v_toPure_3593_, lean_box(0), v___x_3597_);
return v___x_3598_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg(lean_object* v_inst_3601_, lean_object* v_lctx_3602_, lean_object* v_p_3603_){
_start:
{
lean_object* v_toApplicative_3604_; lean_object* v_decls_3605_; lean_object* v_toPure_3606_; lean_object* v___f_3607_; lean_object* v___x_3608_; 
v_toApplicative_3604_ = lean_ctor_get(v_inst_3601_, 0);
v_decls_3605_ = lean_ctor_get(v_lctx_3602_, 1);
lean_inc_ref(v_decls_3605_);
lean_dec_ref(v_lctx_3602_);
v_toPure_3606_ = lean_ctor_get(v_toApplicative_3604_, 1);
lean_inc(v_toPure_3606_);
v___f_3607_ = lean_alloc_closure((void*)(l_Lean_LocalContext_anyM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3607_, 0, v_toPure_3606_);
lean_closure_set(v___f_3607_, 1, v_p_3603_);
v___x_3608_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3601_, v_decls_3605_, v___f_3607_);
return v___x_3608_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM(lean_object* v_m_3609_, lean_object* v_inst_3610_, lean_object* v_lctx_3611_, lean_object* v_p_3612_){
_start:
{
lean_object* v_toApplicative_3613_; lean_object* v_decls_3614_; lean_object* v_toPure_3615_; lean_object* v___f_3616_; lean_object* v___x_3617_; 
v_toApplicative_3613_ = lean_ctor_get(v_inst_3610_, 0);
v_decls_3614_ = lean_ctor_get(v_lctx_3611_, 1);
lean_inc_ref(v_decls_3614_);
lean_dec_ref(v_lctx_3611_);
v_toPure_3615_ = lean_ctor_get(v_toApplicative_3613_, 1);
lean_inc(v_toPure_3615_);
v___f_3616_ = lean_alloc_closure((void*)(l_Lean_LocalContext_anyM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3616_, 0, v_toPure_3615_);
lean_closure_set(v___f_3616_, 1, v_p_3612_);
v___x_3617_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3610_, v_decls_3614_, v___f_3616_);
return v___x_3617_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0(lean_object* v_toPure_3618_, uint8_t v_b_3619_){
_start:
{
if (v_b_3619_ == 0)
{
uint8_t v___x_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; 
v___x_3620_ = 1;
v___x_3621_ = lean_box(v___x_3620_);
v___x_3622_ = lean_apply_2(v_toPure_3618_, lean_box(0), v___x_3621_);
return v___x_3622_;
}
else
{
uint8_t v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; 
v___x_3623_ = 0;
v___x_3624_ = lean_box(v___x_3623_);
v___x_3625_ = lean_apply_2(v_toPure_3618_, lean_box(0), v___x_3624_);
return v___x_3625_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0___boxed(lean_object* v_toPure_3626_, lean_object* v_b_3627_){
_start:
{
uint8_t v_b_boxed_3628_; lean_object* v_res_3629_; 
v_b_boxed_3628_ = lean_unbox(v_b_3627_);
v_res_3629_ = l_Lean_LocalContext_allM___redArg___lam__0(v_toPure_3626_, v_b_boxed_3628_);
return v_res_3629_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__2(lean_object* v_toPure_3630_, lean_object* v_toBind_3631_, lean_object* v___f_3632_, lean_object* v_p_3633_, lean_object* v_v_3634_){
_start:
{
if (!lean_is_scalar(v_v_3634_))
{
lean_object* v_val_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; 
lean_dec(v_toPure_3630_);
v_val_3639_ = lean_ctor_get(v_v_3634_, 0);
lean_inc(v_val_3639_);
lean_dec_ref_known(v_v_3634_, 1);
v___x_3640_ = lean_apply_1(v_p_3633_, v_val_3639_);
v___x_3641_ = lean_apply_4(v_toBind_3631_, lean_box(0), lean_box(0), v___x_3640_, v___f_3632_);
return v___x_3641_;
}
else
{
uint8_t v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; 
lean_dec(v_p_3633_);
v___x_3635_ = 1;
v___x_3636_ = lean_box(v___x_3635_);
v___x_3637_ = lean_apply_2(v_toPure_3630_, lean_box(0), v___x_3636_);
v___x_3638_ = lean_apply_4(v_toBind_3631_, lean_box(0), lean_box(0), v___x_3637_, v___f_3632_);
return v___x_3638_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg(lean_object* v_inst_3642_, lean_object* v_lctx_3643_, lean_object* v_p_3644_){
_start:
{
lean_object* v_toApplicative_3645_; lean_object* v_decls_3646_; lean_object* v_toBind_3647_; lean_object* v_toPure_3648_; lean_object* v___f_3649_; lean_object* v___f_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; 
v_toApplicative_3645_ = lean_ctor_get(v_inst_3642_, 0);
v_decls_3646_ = lean_ctor_get(v_lctx_3643_, 1);
lean_inc_ref(v_decls_3646_);
lean_dec_ref(v_lctx_3643_);
v_toBind_3647_ = lean_ctor_get(v_inst_3642_, 1);
lean_inc_n(v_toBind_3647_, 2);
v_toPure_3648_ = lean_ctor_get(v_toApplicative_3645_, 1);
lean_inc_n(v_toPure_3648_, 2);
v___f_3649_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3649_, 0, v_toPure_3648_);
lean_inc_ref(v___f_3649_);
v___f_3650_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3650_, 0, v_toPure_3648_);
lean_closure_set(v___f_3650_, 1, v_toBind_3647_);
lean_closure_set(v___f_3650_, 2, v___f_3649_);
lean_closure_set(v___f_3650_, 3, v_p_3644_);
v___x_3651_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3642_, v_decls_3646_, v___f_3650_);
v___x_3652_ = lean_apply_4(v_toBind_3647_, lean_box(0), lean_box(0), v___x_3651_, v___f_3649_);
return v___x_3652_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM(lean_object* v_m_3653_, lean_object* v_inst_3654_, lean_object* v_lctx_3655_, lean_object* v_p_3656_){
_start:
{
lean_object* v_toApplicative_3657_; lean_object* v_decls_3658_; lean_object* v_toBind_3659_; lean_object* v_toPure_3660_; lean_object* v___f_3661_; lean_object* v___f_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; 
v_toApplicative_3657_ = lean_ctor_get(v_inst_3654_, 0);
v_decls_3658_ = lean_ctor_get(v_lctx_3655_, 1);
lean_inc_ref(v_decls_3658_);
lean_dec_ref(v_lctx_3655_);
v_toBind_3659_ = lean_ctor_get(v_inst_3654_, 1);
lean_inc_n(v_toBind_3659_, 2);
v_toPure_3660_ = lean_ctor_get(v_toApplicative_3657_, 1);
lean_inc_n(v_toPure_3660_, 2);
v___f_3661_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3661_, 0, v_toPure_3660_);
lean_inc_ref(v___f_3661_);
v___f_3662_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3662_, 0, v_toPure_3660_);
lean_closure_set(v___f_3662_, 1, v_toBind_3659_);
lean_closure_set(v___f_3662_, 2, v___f_3661_);
lean_closure_set(v___f_3662_, 3, v_p_3656_);
v___x_3663_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3654_, v_decls_3658_, v___f_3662_);
v___x_3664_ = lean_apply_4(v_toBind_3659_, lean_box(0), lean_box(0), v___x_3663_, v___f_3661_);
return v___x_3664_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_any___lam__0(lean_object* v_p_3665_, lean_object* v_d_3666_){
_start:
{
if (!lean_is_scalar(v_d_3666_))
{
lean_object* v_val_3668_; lean_object* v___x_3669_; uint8_t v___x_3670_; 
v_val_3668_ = lean_ctor_get(v_d_3666_, 0);
lean_inc(v_val_3668_);
lean_dec_ref_known(v_d_3666_, 1);
v___x_3669_ = lean_apply_1(v_p_3665_, v_val_3668_);
v___x_3670_ = lean_unbox(v___x_3669_);
return v___x_3670_;
}
else
{
uint8_t v___x_3667_; 
lean_dec_ref(v_p_3665_);
v___x_3667_ = 0;
return v___x_3667_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___lam__0___boxed(lean_object* v_p_3671_, lean_object* v_d_3672_){
_start:
{
uint8_t v_res_3673_; lean_object* v_r_3674_; 
v_res_3673_ = l_Lean_LocalContext_any___lam__0(v_p_3671_, v_d_3672_);
v_r_3674_ = lean_box(v_res_3673_);
return v_r_3674_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_any(lean_object* v_lctx_3675_, lean_object* v_p_3676_){
_start:
{
lean_object* v___x_3677_; lean_object* v_decls_3678_; lean_object* v___f_3679_; lean_object* v___x_3680_; uint8_t v___x_3681_; 
v___x_3677_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v_decls_3678_ = lean_ctor_get(v_lctx_3675_, 1);
lean_inc_ref(v_decls_3678_);
lean_dec_ref(v_lctx_3675_);
v___f_3679_ = lean_alloc_closure((void*)(l_Lean_LocalContext_any___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3679_, 0, v_p_3676_);
v___x_3680_ = l_Lean_PersistentArray_anyM___redArg(v___x_3677_, v_decls_3678_, v___f_3679_);
v___x_3681_ = lean_unbox(v___x_3680_);
lean_dec(v___x_3680_);
return v___x_3681_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___boxed(lean_object* v_lctx_3682_, lean_object* v_p_3683_){
_start:
{
uint8_t v_res_3684_; lean_object* v_r_3685_; 
v_res_3684_ = l_Lean_LocalContext_any(v_lctx_3682_, v_p_3683_);
v_r_3685_ = lean_box(v_res_3684_);
return v_r_3685_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_all___lam__0(lean_object* v_p_3686_, lean_object* v_v_3687_){
_start:
{
if (!lean_is_scalar(v_v_3687_))
{
lean_object* v_val_3689_; lean_object* v___x_3690_; uint8_t v___x_3691_; 
v_val_3689_ = lean_ctor_get(v_v_3687_, 0);
lean_inc(v_val_3689_);
lean_dec_ref_known(v_v_3687_, 1);
v___x_3690_ = lean_apply_1(v_p_3686_, v_val_3689_);
v___x_3691_ = lean_unbox(v___x_3690_);
if (v___x_3691_ == 0)
{
uint8_t v___x_3692_; 
v___x_3692_ = 1;
return v___x_3692_;
}
else
{
uint8_t v___x_3693_; 
v___x_3693_ = 0;
return v___x_3693_;
}
}
else
{
uint8_t v___x_3688_; 
lean_dec_ref(v_p_3686_);
v___x_3688_ = 0;
return v___x_3688_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___lam__0___boxed(lean_object* v_p_3694_, lean_object* v_v_3695_){
_start:
{
uint8_t v_res_3696_; lean_object* v_r_3697_; 
v_res_3696_ = l_Lean_LocalContext_all___lam__0(v_p_3694_, v_v_3695_);
v_r_3697_ = lean_box(v_res_3696_);
return v_r_3697_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_all(lean_object* v_lctx_3698_, lean_object* v_p_3699_){
_start:
{
lean_object* v___x_3700_; lean_object* v_decls_3701_; lean_object* v___f_3702_; lean_object* v___x_3703_; uint8_t v___x_3704_; 
v___x_3700_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v_decls_3701_ = lean_ctor_get(v_lctx_3698_, 1);
lean_inc_ref(v_decls_3701_);
lean_dec_ref(v_lctx_3698_);
v___f_3702_ = lean_alloc_closure((void*)(l_Lean_LocalContext_all___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3702_, 0, v_p_3699_);
v___x_3703_ = l_Lean_PersistentArray_anyM___redArg(v___x_3700_, v_decls_3701_, v___f_3702_);
v___x_3704_ = lean_unbox(v___x_3703_);
lean_dec(v___x_3703_);
if (v___x_3704_ == 0)
{
uint8_t v___x_3705_; 
v___x_3705_ = 1;
return v___x_3705_;
}
else
{
uint8_t v___x_3706_; 
v___x_3706_ = 0;
return v___x_3706_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___boxed(lean_object* v_lctx_3707_, lean_object* v_p_3708_){
_start:
{
uint8_t v_res_3709_; lean_object* v_r_3710_; 
v_res_3709_ = l_Lean_LocalContext_all(v_lctx_3707_, v_p_3708_);
v_r_3710_ = lean_box(v_res_3709_);
return v_r_3710_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(lean_object* v_i_3711_, lean_object* v_a_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_){
_start:
{
lean_object* v_zero_3715_; uint8_t v_isZero_3716_; 
v_zero_3715_ = lean_unsigned_to_nat(0u);
v_isZero_3716_ = lean_nat_dec_eq(v_i_3711_, v_zero_3715_);
if (v_isZero_3716_ == 1)
{
lean_object* v___x_3717_; lean_object* v___x_3718_; 
lean_dec(v_i_3711_);
v___x_3717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3717_, 0, v_a_3712_);
lean_ctor_set(v___x_3717_, 1, v___y_3713_);
v___x_3718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3718_, 0, v___x_3717_);
lean_ctor_set(v___x_3718_, 1, v___y_3714_);
return v___x_3718_;
}
else
{
lean_object* v_decls_3719_; lean_object* v_size_3720_; lean_object* v___x_3721_; lean_object* v_one_3722_; lean_object* v_n_3723_; lean_object* v___y_3725_; lean_object* v___y_3726_; lean_object* v___y_3727_; lean_object* v___y_3728_; lean_object* v___y_3732_; lean_object* v___y_3733_; lean_object* v___y_3740_; lean_object* v___y_3741_; uint8_t v___y_3742_; lean_object* v___y_3746_; lean_object* v___y_3747_; lean_object* v___y_3752_; uint8_t v___x_3756_; 
v_decls_3719_ = lean_ctor_get(v_a_3712_, 1);
v_size_3720_ = lean_ctor_get(v_decls_3719_, 2);
v___x_3721_ = lean_box(0);
v_one_3722_ = lean_unsigned_to_nat(1u);
v_n_3723_ = lean_nat_sub(v_i_3711_, v_one_3722_);
lean_dec(v_i_3711_);
v___x_3756_ = lean_nat_dec_lt(v_n_3723_, v_size_3720_);
if (v___x_3756_ == 0)
{
lean_object* v___x_3757_; 
v___x_3757_ = l_outOfBounds___redArg(v___x_3721_);
v___y_3752_ = v___x_3757_;
goto v___jp_3751_;
}
else
{
lean_object* v___x_3758_; 
v___x_3758_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3721_, v_decls_3719_, v_n_3723_);
v___y_3752_ = v___x_3758_;
goto v___jp_3751_;
}
v___jp_3724_:
{
lean_object* v___x_3729_; 
v___x_3729_ = l_Lean_LocalContext_setUserName(v_a_3712_, v___y_3728_, v___y_3727_);
lean_dec(v___y_3728_);
v_i_3711_ = v_n_3723_;
v_a_3712_ = v___x_3729_;
v___y_3713_ = v___y_3726_;
v___y_3714_ = v___y_3725_;
goto _start;
}
v___jp_3731_:
{
lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v_fst_3736_; lean_object* v_snd_3737_; lean_object* v_fvarId_3738_; 
lean_inc(v___y_3732_);
v___x_3734_ = l_Lean_NameSet_insert(v___y_3713_, v___y_3732_);
v___x_3735_ = l_Lean_sanitizeName(v___y_3732_, v___y_3714_);
v_fst_3736_ = lean_ctor_get(v___x_3735_, 0);
lean_inc(v_fst_3736_);
v_snd_3737_ = lean_ctor_get(v___x_3735_, 1);
lean_inc(v_snd_3737_);
lean_dec_ref(v___x_3735_);
v_fvarId_3738_ = lean_ctor_get(v___y_3733_, 1);
lean_inc(v_fvarId_3738_);
lean_dec_ref(v___y_3733_);
v___y_3725_ = v_snd_3737_;
v___y_3726_ = v___x_3734_;
v___y_3727_ = v_fst_3736_;
v___y_3728_ = v_fvarId_3738_;
goto v___jp_3724_;
}
v___jp_3739_:
{
if (v___y_3742_ == 0)
{
lean_object* v___x_3743_; 
lean_dec_ref(v___y_3741_);
v___x_3743_ = l_Lean_NameSet_insert(v___y_3713_, v___y_3740_);
v_i_3711_ = v_n_3723_;
v___y_3713_ = v___x_3743_;
goto _start;
}
else
{
v___y_3732_ = v___y_3740_;
v___y_3733_ = v___y_3741_;
goto v___jp_3731_;
}
}
v___jp_3745_:
{
uint8_t v___x_3748_; 
v___x_3748_ = l_Lean_Name_hasMacroScopes(v___y_3747_);
if (v___x_3748_ == 0)
{
lean_object* v_userName_3749_; uint8_t v___x_3750_; 
v_userName_3749_ = lean_ctor_get(v___y_3746_, 2);
v___x_3750_ = l_Lean_NameSet_contains(v___y_3713_, v_userName_3749_);
v___y_3740_ = v___y_3747_;
v___y_3741_ = v___y_3746_;
v___y_3742_ = v___x_3750_;
goto v___jp_3739_;
}
else
{
v___y_3732_ = v___y_3747_;
v___y_3733_ = v___y_3746_;
goto v___jp_3731_;
}
}
v___jp_3751_:
{
if (!lean_is_scalar(v___y_3752_))
{
lean_object* v_val_3754_; lean_object* v_userName_3755_; 
v_val_3754_ = lean_ctor_get(v___y_3752_, 0);
lean_inc(v_val_3754_);
lean_dec_ref_known(v___y_3752_, 1);
v_userName_3755_ = lean_ctor_get(v_val_3754_, 2);
lean_inc(v_userName_3755_);
v___y_3746_ = v_val_3754_;
v___y_3747_ = v_userName_3755_;
goto v___jp_3745_;
}
else
{
v_i_3711_ = v_n_3723_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sanitizeNames(lean_object* v_lctx_3759_, lean_object* v_a_3760_){
_start:
{
lean_object* v_options_3761_; uint8_t v___x_3762_; 
v_options_3761_ = lean_ctor_get(v_a_3760_, 0);
v___x_3762_ = l_Lean_getSanitizeNames(v_options_3761_);
if (v___x_3762_ == 0)
{
lean_object* v___x_3763_; 
v___x_3763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3763_, 0, v_lctx_3759_);
lean_ctor_set(v___x_3763_, 1, v_a_3760_);
return v___x_3763_;
}
else
{
lean_object* v_decls_3764_; lean_object* v_size_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v_fst_3768_; lean_object* v_snd_3769_; lean_object* v_fst_3770_; lean_object* v___x_3772_; uint8_t v_isShared_3773_; uint8_t v_isSharedCheck_3777_; 
v_decls_3764_ = lean_ctor_get(v_lctx_3759_, 1);
v_size_3765_ = lean_ctor_get(v_decls_3764_, 2);
lean_inc(v_size_3765_);
v___x_3766_ = l_Lean_NameSet_empty;
v___x_3767_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(v_size_3765_, v_lctx_3759_, v___x_3766_, v_a_3760_);
v_fst_3768_ = lean_ctor_get(v___x_3767_, 0);
lean_inc(v_fst_3768_);
v_snd_3769_ = lean_ctor_get(v___x_3767_, 1);
lean_inc(v_snd_3769_);
lean_dec_ref(v___x_3767_);
v_fst_3770_ = lean_ctor_get(v_fst_3768_, 0);
v_isSharedCheck_3777_ = !lean_is_exclusive(v_fst_3768_);
if (v_isSharedCheck_3777_ == 0)
{
lean_object* v_unused_3778_; 
v_unused_3778_ = lean_ctor_get(v_fst_3768_, 1);
lean_dec(v_unused_3778_);
v___x_3772_ = v_fst_3768_;
v_isShared_3773_ = v_isSharedCheck_3777_;
goto v_resetjp_3771_;
}
else
{
lean_inc(v_fst_3770_);
lean_dec(v_fst_3768_);
v___x_3772_ = lean_box(0);
v_isShared_3773_ = v_isSharedCheck_3777_;
goto v_resetjp_3771_;
}
v_resetjp_3771_:
{
lean_object* v___x_3775_; 
if (v_isShared_3773_ == 0)
{
lean_ctor_set(v___x_3772_, 1, v_snd_3769_);
v___x_3775_ = v___x_3772_;
goto v_reusejp_3774_;
}
else
{
lean_object* v_reuseFailAlloc_3776_; 
v_reuseFailAlloc_3776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3776_, 0, v_fst_3770_);
lean_ctor_set(v_reuseFailAlloc_3776_, 1, v_snd_3769_);
v___x_3775_ = v_reuseFailAlloc_3776_;
goto v_reusejp_3774_;
}
v_reusejp_3774_:
{
return v___x_3775_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(lean_object* v_n_3779_, lean_object* v_i_3780_, lean_object* v_a_3781_, lean_object* v_a_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_){
_start:
{
lean_object* v___x_3785_; 
v___x_3785_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(v_i_3780_, v_a_3782_, v___y_3783_, v___y_3784_);
return v___x_3785_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___boxed(lean_object* v_n_3786_, lean_object* v_i_3787_, lean_object* v_a_3788_, lean_object* v_a_3789_, lean_object* v___y_3790_, lean_object* v___y_3791_){
_start:
{
lean_object* v_res_3792_; 
v_res_3792_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(v_n_3786_, v_i_3787_, v_a_3788_, v_a_3789_, v___y_3790_, v___y_3791_);
lean_dec(v_n_3786_);
return v_res_3792_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f(lean_object* v_lctx_3793_, lean_object* v_fvarId_3794_){
_start:
{
lean_object* v___y_3796_; lean_object* v___y_3797_; lean_object* v___y_3798_; lean_object* v___y_3803_; lean_object* v___y_3804_; lean_object* v___y_3805_; lean_object* v___x_3807_; 
v___x_3807_ = lean_local_ctx_find(v_lctx_3793_, v_fvarId_3794_);
if (!lean_is_scalar(v___x_3807_))
{
lean_object* v_val_3809_; lean_object* v___y_3811_; lean_object* v_userName_3816_; 
v_val_3809_ = lean_ctor_get(v___x_3807_, 0);
lean_inc(v_val_3809_);
lean_dec_ref_known(v___x_3807_, 1);
v_userName_3816_ = lean_ctor_get(v_val_3809_, 2);
lean_inc(v_userName_3816_);
v___y_3811_ = v_userName_3816_;
goto v___jp_3810_;
v___jp_3810_:
{
lean_object* v___x_3812_; 
v___x_3812_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_3793_, v___y_3811_);
if (!lean_is_scalar(v___x_3812_))
{
lean_object* v_val_3814_; lean_object* v_fvarId_3815_; 
v_val_3814_ = lean_ctor_get(v___x_3812_, 0);
lean_inc(v_val_3814_);
lean_dec_ref_known(v___x_3812_, 1);
v_fvarId_3815_ = lean_ctor_get(v_val_3809_, 1);
lean_inc(v_fvarId_3815_);
lean_dec(v_val_3809_);
v___y_3803_ = v___y_3811_;
v___y_3804_ = v_val_3814_;
v___y_3805_ = v_fvarId_3815_;
goto v___jp_3802_;
}
else
{
lean_object* v___x_3813_; 
lean_dec(v___y_3811_);
lean_dec(v_val_3809_);
v___x_3813_ = lean_box(0);
return v___x_3813_;
}
}
}
else
{
lean_object* v___x_3808_; 
v___x_3808_ = lean_box(0);
return v___x_3808_;
}
v___jp_3795_:
{
uint8_t v___x_3799_; 
v___x_3799_ = l_Lean_instBEqFVarId_beq(v___y_3797_, v___y_3798_);
lean_dec(v___y_3798_);
lean_dec(v___y_3797_);
if (v___x_3799_ == 0)
{
lean_object* v___x_3800_; 
lean_dec(v___y_3796_);
v___x_3800_ = lean_box(0);
return v___x_3800_;
}
else
{
lean_object* v___x_3801_; 
v___x_3801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3801_, 0, v___y_3796_);
return v___x_3801_;
}
}
v___jp_3802_:
{
lean_object* v_fvarId_3806_; 
v_fvarId_3806_ = lean_ctor_get(v___y_3804_, 1);
lean_inc(v_fvarId_3806_);
lean_dec_ref(v___y_3804_);
v___y_3796_ = v___y_3803_;
v___y_3797_ = v___y_3805_;
v___y_3798_ = v_fvarId_3806_;
goto v___jp_3795_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f___boxed(lean_object* v_lctx_3817_, lean_object* v_fvarId_3818_){
_start:
{
lean_object* v_res_3819_; 
v_res_3819_ = l_Lean_LocalContext_getRoundtrippingUserName_x3f(v_lctx_3817_, v_fvarId_3818_);
lean_dec(v_fvarId_3818_);
lean_dec_ref(v_lctx_3817_);
return v_res_3819_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(lean_object* v_h_3820_, lean_object* v_i_3821_){
_start:
{
lean_object* v_fst_3822_; lean_object* v_fst_3823_; uint8_t v___x_3824_; 
v_fst_3822_ = lean_ctor_get(v_h_3820_, 0);
v_fst_3823_ = lean_ctor_get(v_i_3821_, 0);
v___x_3824_ = lean_nat_dec_lt(v_fst_3822_, v_fst_3823_);
return v___x_3824_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___lam__0___boxed(lean_object* v_h_3825_, lean_object* v_i_3826_){
_start:
{
uint8_t v_res_3827_; lean_object* v_r_3828_; 
v_res_3827_ = l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(v_h_3825_, v_i_3826_);
lean_dec_ref(v_i_3826_);
lean_dec_ref(v_h_3825_);
v_r_3828_ = lean_box(v_res_3827_);
return v_r_3828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(size_t v_sz_3829_, size_t v_i_3830_, lean_object* v_bs_3831_){
_start:
{
uint8_t v___x_3832_; 
v___x_3832_ = lean_usize_dec_lt(v_i_3830_, v_sz_3829_);
if (v___x_3832_ == 0)
{
return v_bs_3831_;
}
else
{
lean_object* v_v_3833_; lean_object* v_snd_3834_; lean_object* v___x_3835_; lean_object* v_bs_x27_3836_; size_t v___x_3837_; size_t v___x_3838_; lean_object* v___x_3839_; 
v_v_3833_ = lean_array_uget_borrowed(v_bs_3831_, v_i_3830_);
v_snd_3834_ = lean_ctor_get(v_v_3833_, 1);
lean_inc(v_snd_3834_);
v___x_3835_ = lean_unsigned_to_nat(0u);
v_bs_x27_3836_ = lean_array_uset(v_bs_3831_, v_i_3830_, v___x_3835_);
v___x_3837_ = ((size_t)1ULL);
v___x_3838_ = lean_usize_add(v_i_3830_, v___x_3837_);
v___x_3839_ = lean_array_uset(v_bs_x27_3836_, v_i_3830_, v_snd_3834_);
v_i_3830_ = v___x_3838_;
v_bs_3831_ = v___x_3839_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0___boxed(lean_object* v_sz_3841_, lean_object* v_i_3842_, lean_object* v_bs_3843_){
_start:
{
size_t v_sz_boxed_3844_; size_t v_i_boxed_3845_; lean_object* v_res_3846_; 
v_sz_boxed_3844_ = lean_unbox_usize(v_sz_3841_);
lean_dec(v_sz_3841_);
v_i_boxed_3845_ = lean_unbox_usize(v_i_3842_);
lean_dec(v_i_3842_);
v_res_3846_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(v_sz_boxed_3844_, v_i_boxed_3845_, v_bs_3843_);
return v_res_3846_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(lean_object* v_as_3847_, size_t v_lo_3848_, size_t v_hi_3849_, size_t v_i_3850_, size_t v_k_3851_){
_start:
{
uint8_t v___x_3852_; 
v___x_3852_ = lean_usize_dec_lt(v_k_3851_, v_hi_3849_);
if (v___x_3852_ == 0)
{
uint8_t v___x_3853_; 
v___x_3853_ = lean_usize_dec_eq(v_lo_3848_, v_hi_3849_);
if (v___x_3853_ == 0)
{
lean_object* v_as_3854_; uint8_t v___x_3855_; 
v_as_3854_ = lean_array_uswap(v_as_3847_, v_i_3850_, v_hi_3849_);
v___x_3855_ = lean_usize_dec_le(v_hi_3849_, v_i_3850_);
if (v___x_3855_ == 0)
{
lean_object* v___x_3856_; size_t v___x_3857_; size_t v___x_3858_; 
v___x_3856_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_as_3854_, v_lo_3848_, v_i_3850_, v_lo_3848_, v_lo_3848_);
v___x_3857_ = ((size_t)1ULL);
v___x_3858_ = lean_usize_add(v_i_3850_, v___x_3857_);
v_as_3847_ = v___x_3856_;
v_lo_3848_ = v___x_3858_;
v_i_3850_ = v___x_3858_;
v_k_3851_ = v___x_3858_;
goto _start;
}
else
{
return v_as_3854_;
}
}
else
{
return v_as_3847_;
}
}
else
{
lean_object* v___y_3861_; uint8_t v___x_3873_; 
v___x_3873_ = lean_usize_dec_eq(v_k_3851_, v_lo_3848_);
if (v___x_3873_ == 0)
{
v___y_3861_ = v_as_3847_;
goto v___jp_3860_;
}
else
{
size_t v___x_3874_; size_t v___x_3875_; size_t v___x_3876_; size_t v_mid_3877_; lean_object* v___y_3879_; lean_object* v___y_3885_; lean_object* v___x_3890_; lean_object* v___x_3891_; uint8_t v___x_3892_; 
v___x_3874_ = lean_usize_sub(v_hi_3849_, v_lo_3848_);
v___x_3875_ = ((size_t)1ULL);
v___x_3876_ = lean_usize_shift_right(v___x_3874_, v___x_3875_);
v_mid_3877_ = lean_usize_add(v_lo_3848_, v___x_3876_);
v___x_3890_ = lean_array_uget_borrowed(v_as_3847_, v_mid_3877_);
v___x_3891_ = lean_array_uget_borrowed(v_as_3847_, v_lo_3848_);
v___x_3892_ = l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(v___x_3890_, v___x_3891_);
if (v___x_3892_ == 0)
{
v___y_3885_ = v_as_3847_;
goto v___jp_3884_;
}
else
{
lean_object* v___x_3893_; 
v___x_3893_ = lean_array_uswap(v_as_3847_, v_lo_3848_, v_mid_3877_);
v___y_3885_ = v___x_3893_;
goto v___jp_3884_;
}
v___jp_3878_:
{
lean_object* v___x_3880_; lean_object* v___x_3881_; uint8_t v___x_3882_; 
v___x_3880_ = lean_array_uget_borrowed(v___y_3879_, v_mid_3877_);
v___x_3881_ = lean_array_uget_borrowed(v___y_3879_, v_hi_3849_);
v___x_3882_ = l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(v___x_3880_, v___x_3881_);
if (v___x_3882_ == 0)
{
v___y_3861_ = v___y_3879_;
goto v___jp_3860_;
}
else
{
lean_object* v___x_3883_; 
v___x_3883_ = lean_array_uswap(v___y_3879_, v_mid_3877_, v_hi_3849_);
v___y_3861_ = v___x_3883_;
goto v___jp_3860_;
}
}
v___jp_3884_:
{
lean_object* v___x_3886_; lean_object* v___x_3887_; uint8_t v___x_3888_; 
v___x_3886_ = lean_array_uget_borrowed(v___y_3885_, v_hi_3849_);
v___x_3887_ = lean_array_uget_borrowed(v___y_3885_, v_lo_3848_);
v___x_3888_ = l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(v___x_3886_, v___x_3887_);
if (v___x_3888_ == 0)
{
v___y_3879_ = v___y_3885_;
goto v___jp_3878_;
}
else
{
lean_object* v___x_3889_; 
v___x_3889_ = lean_array_uswap(v___y_3885_, v_lo_3848_, v_hi_3849_);
v___y_3879_ = v___x_3889_;
goto v___jp_3878_;
}
}
}
v___jp_3860_:
{
lean_object* v___x_3862_; lean_object* v___x_3863_; uint8_t v___x_3864_; 
v___x_3862_ = lean_array_uget_borrowed(v___y_3861_, v_k_3851_);
v___x_3863_ = lean_array_uget_borrowed(v___y_3861_, v_hi_3849_);
v___x_3864_ = l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(v___x_3862_, v___x_3863_);
if (v___x_3864_ == 0)
{
size_t v___x_3865_; size_t v___x_3866_; 
v___x_3865_ = ((size_t)1ULL);
v___x_3866_ = lean_usize_add(v_k_3851_, v___x_3865_);
v_as_3847_ = v___y_3861_;
v_k_3851_ = v___x_3866_;
goto _start;
}
else
{
lean_object* v___x_3868_; size_t v___x_3869_; size_t v___x_3870_; size_t v___x_3871_; 
v___x_3868_ = lean_array_uswap(v___y_3861_, v_i_3850_, v_k_3851_);
v___x_3869_ = ((size_t)1ULL);
v___x_3870_ = lean_usize_add(v_i_3850_, v___x_3869_);
v___x_3871_ = lean_usize_add(v_k_3851_, v___x_3869_);
v_as_3847_ = v___x_3868_;
v_i_3850_ = v___x_3870_;
v_k_3851_ = v___x_3871_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___boxed(lean_object* v_as_3894_, lean_object* v_lo_3895_, lean_object* v_hi_3896_, lean_object* v_i_3897_, lean_object* v_k_3898_){
_start:
{
size_t v_lo_boxed_3899_; size_t v_hi_boxed_3900_; size_t v_i_boxed_3901_; size_t v_k_boxed_3902_; lean_object* v_res_3903_; 
v_lo_boxed_3899_ = lean_unbox_usize(v_lo_3895_);
lean_dec(v_lo_3895_);
v_hi_boxed_3900_ = lean_unbox_usize(v_hi_3896_);
lean_dec(v_hi_3896_);
v_i_boxed_3901_ = lean_unbox_usize(v_i_3897_);
lean_dec(v_i_3897_);
v_k_boxed_3902_ = lean_unbox_usize(v_k_3898_);
lean_dec(v_k_3898_);
v_res_3903_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_as_3894_, v_lo_boxed_3899_, v_hi_boxed_3900_, v_i_boxed_3901_, v_k_boxed_3902_);
return v_res_3903_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(lean_object* v_lctx_3904_, size_t v_sz_3905_, size_t v_i_3906_, lean_object* v_bs_3907_){
_start:
{
uint8_t v___x_3908_; 
v___x_3908_ = lean_usize_dec_lt(v_i_3906_, v_sz_3905_);
if (v___x_3908_ == 0)
{
return v_bs_3907_;
}
else
{
lean_object* v_fvarIdToDecl_3909_; lean_object* v_v_3910_; lean_object* v___x_3911_; lean_object* v_bs_x27_3912_; lean_object* v___y_3914_; lean_object* v___x_3919_; 
v_fvarIdToDecl_3909_ = lean_ctor_get(v_lctx_3904_, 0);
v_v_3910_ = lean_array_uget(v_bs_3907_, v_i_3906_);
v___x_3911_ = lean_unsigned_to_nat(0u);
v_bs_x27_3912_ = lean_array_uset(v_bs_3907_, v_i_3906_, v___x_3911_);
v___x_3919_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_3909_, v_v_3910_);
if (!lean_is_scalar(v___x_3919_))
{
lean_object* v_val_3921_; lean_object* v_index_3922_; lean_object* v___x_3923_; 
v_val_3921_ = lean_ctor_get(v___x_3919_, 0);
lean_inc(v_val_3921_);
lean_dec_ref_known(v___x_3919_, 1);
v_index_3922_ = lean_ctor_get(v_val_3921_, 0);
lean_inc(v_index_3922_);
lean_dec(v_val_3921_);
v___x_3923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3923_, 0, v_index_3922_);
lean_ctor_set(v___x_3923_, 1, v_v_3910_);
v___y_3914_ = v___x_3923_;
goto v___jp_3913_;
}
else
{
lean_object* v___x_3920_; 
v___x_3920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3920_, 0, v___x_3911_);
lean_ctor_set(v___x_3920_, 1, v_v_3910_);
v___y_3914_ = v___x_3920_;
goto v___jp_3913_;
}
v___jp_3913_:
{
size_t v___x_3915_; size_t v___x_3916_; lean_object* v___x_3917_; 
v___x_3915_ = ((size_t)1ULL);
v___x_3916_ = lean_usize_add(v_i_3906_, v___x_3915_);
v___x_3917_ = lean_array_uset(v_bs_x27_3912_, v_i_3906_, v___y_3914_);
v_i_3906_ = v___x_3916_;
v_bs_3907_ = v___x_3917_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1___boxed(lean_object* v_lctx_3924_, lean_object* v_sz_3925_, lean_object* v_i_3926_, lean_object* v_bs_3927_){
_start:
{
size_t v_sz_boxed_3928_; size_t v_i_boxed_3929_; lean_object* v_res_3930_; 
v_sz_boxed_3928_ = lean_unbox_usize(v_sz_3925_);
lean_dec(v_sz_3925_);
v_i_boxed_3929_ = lean_unbox_usize(v_i_3926_);
lean_dec(v_i_3926_);
v_res_3930_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(v_lctx_3924_, v_sz_boxed_3928_, v_i_boxed_3929_, v_bs_3927_);
lean_dec_ref(v_lctx_3924_);
return v_res_3930_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder(lean_object* v_lctx_3932_, lean_object* v_hyps_3933_){
_start:
{
lean_object* v___y_3935_; size_t v_sz_3939_; size_t v___x_3940_; lean_object* v_hyps_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; uint8_t v___x_3944_; 
v_sz_3939_ = lean_array_size(v_hyps_3933_);
v___x_3940_ = ((size_t)0ULL);
v_hyps_3941_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(v_lctx_3932_, v_sz_3939_, v___x_3940_, v_hyps_3933_);
v___x_3942_ = lean_array_get_size(v_hyps_3941_);
v___x_3943_ = lean_unsigned_to_nat(0u);
v___x_3944_ = lean_nat_dec_eq(v___x_3942_, v___x_3943_);
if (v___x_3944_ == 0)
{
lean_object* v___f_3945_; lean_object* v___y_3947_; lean_object* v___y_3948_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___y_3959_; uint8_t v___x_3961_; 
v___f_3945_ = ((lean_object*)(l_Lean_LocalContext_sortFVarsByContextOrder___closed__0));
v___x_3956_ = lean_unsigned_to_nat(1u);
v___x_3957_ = lean_nat_sub(v___x_3942_, v___x_3956_);
v___x_3961_ = lean_nat_dec_le(v___x_3943_, v___x_3957_);
if (v___x_3961_ == 0)
{
lean_inc(v___x_3957_);
v___y_3959_ = v___x_3957_;
goto v___jp_3958_;
}
else
{
v___y_3959_ = v___x_3943_;
goto v___jp_3958_;
}
v___jp_3946_:
{
size_t v___x_3949_; lean_object* v___x_3950_; uint8_t v___x_3951_; 
v___x_3949_ = lean_usize_of_nat(v___x_3942_);
v___x_3950_ = lean_usize_to_nat(v___x_3949_);
v___x_3951_ = lean_nat_dec_eq(v___x_3950_, v___x_3942_);
lean_dec(v___x_3950_);
if (v___x_3951_ == 0)
{
lean_object* v___x_3952_; 
v___x_3952_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3945_, v___x_3942_, v_hyps_3941_, v___y_3947_, v___y_3948_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3948_);
v___y_3935_ = v___x_3952_;
goto v___jp_3934_;
}
else
{
size_t v_lo_3953_; size_t v_hi_3954_; lean_object* v___x_3955_; 
v_lo_3953_ = lean_usize_of_nat(v___y_3947_);
lean_dec(v___y_3947_);
v_hi_3954_ = lean_usize_of_nat(v___y_3948_);
lean_dec(v___y_3948_);
v___x_3955_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_hyps_3941_, v_lo_3953_, v_hi_3954_, v_lo_3953_, v_lo_3953_);
v___y_3935_ = v___x_3955_;
goto v___jp_3934_;
}
}
v___jp_3958_:
{
uint8_t v___x_3960_; 
v___x_3960_ = lean_nat_dec_le(v___y_3959_, v___x_3957_);
if (v___x_3960_ == 0)
{
lean_dec(v___x_3957_);
lean_inc(v___y_3959_);
v___y_3947_ = v___y_3959_;
v___y_3948_ = v___y_3959_;
goto v___jp_3946_;
}
else
{
v___y_3947_ = v___y_3959_;
v___y_3948_ = v___x_3957_;
goto v___jp_3946_;
}
}
}
else
{
v___y_3935_ = v_hyps_3941_;
goto v___jp_3934_;
}
v___jp_3934_:
{
size_t v_sz_3936_; size_t v___x_3937_; lean_object* v___x_3938_; 
v_sz_3936_ = lean_array_size(v___y_3935_);
v___x_3937_ = ((size_t)0ULL);
v___x_3938_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(v_sz_3936_, v___x_3937_, v___y_3935_);
return v___x_3938_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___boxed(lean_object* v_lctx_3962_, lean_object* v_hyps_3963_){
_start:
{
lean_object* v_res_3964_; 
v_res_3964_ = l_Lean_LocalContext_sortFVarsByContextOrder(v_lctx_3962_, v_hyps_3963_);
lean_dec_ref(v_lctx_3962_);
return v_res_3964_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(lean_object* v_n_3965_, lean_object* v_as_3966_, size_t v_lo_3967_, size_t v_hi_3968_, size_t v_i_3969_, size_t v_k_3970_, lean_object* v_hli_3971_, lean_object* v_hik_3972_, lean_object* v_hkh_3973_, lean_object* v_hhn_3974_){
_start:
{
lean_object* v___x_3975_; 
v___x_3975_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_as_3966_, v_lo_3967_, v_hi_3968_, v_i_3969_, v_k_3970_);
return v___x_3975_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___boxed(lean_object* v_n_3976_, lean_object* v_as_3977_, lean_object* v_lo_3978_, lean_object* v_hi_3979_, lean_object* v_i_3980_, lean_object* v_k_3981_, lean_object* v_hli_3982_, lean_object* v_hik_3983_, lean_object* v_hkh_3984_, lean_object* v_hhn_3985_){
_start:
{
size_t v_lo_boxed_3986_; size_t v_hi_boxed_3987_; size_t v_i_boxed_3988_; size_t v_k_boxed_3989_; lean_object* v_res_3990_; 
v_lo_boxed_3986_ = lean_unbox_usize(v_lo_3978_);
lean_dec(v_lo_3978_);
v_hi_boxed_3987_ = lean_unbox_usize(v_hi_3979_);
lean_dec(v_hi_3979_);
v_i_boxed_3988_ = lean_unbox_usize(v_i_3980_);
lean_dec(v_i_3980_);
v_k_boxed_3989_ = lean_unbox_usize(v_k_3981_);
lean_dec(v_k_3981_);
v_res_3990_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(v_n_3976_, v_as_3977_, v_lo_boxed_3986_, v_hi_boxed_3987_, v_i_boxed_3988_, v_k_boxed_3989_, v_hli_3982_, v_hik_3983_, v_hkh_3984_, v_hhn_3985_);
lean_dec(v_n_3976_);
return v_res_3990_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(lean_object* v_a_3991_, lean_object* v_x_3992_){
_start:
{
if (!lean_is_scalar(v_x_3992_))
{
lean_object* v_key_3994_; lean_object* v_tail_3995_; uint8_t v___x_3996_; 
v_key_3994_ = lean_ctor_get(v_x_3992_, 0);
v_tail_3995_ = lean_ctor_get(v_x_3992_, 2);
v___x_3996_ = lean_name_eq(v_key_3994_, v_a_3991_);
if (v___x_3996_ == 0)
{
v_x_3992_ = v_tail_3995_;
goto _start;
}
else
{
return v___x_3996_;
}
}
else
{
uint8_t v___x_3993_; 
v___x_3993_ = 0;
return v___x_3993_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg___boxed(lean_object* v_a_3998_, lean_object* v_x_3999_){
_start:
{
uint8_t v_res_4000_; lean_object* v_r_4001_; 
v_res_4000_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_3998_, v_x_3999_);
lean_dec(v_x_3999_);
lean_dec(v_a_3998_);
v_r_4001_ = lean_box(v_res_4000_);
return v_r_4001_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(lean_object* v_a_4002_, lean_object* v_x_4003_){
_start:
{
if (!lean_is_scalar(v_x_4003_))
{
lean_object* v_key_4004_; lean_object* v_value_4005_; lean_object* v_tail_4006_; lean_object* v___x_4008_; uint8_t v_isShared_4009_; uint8_t v_isSharedCheck_4015_; 
v_key_4004_ = lean_ctor_get(v_x_4003_, 0);
v_value_4005_ = lean_ctor_get(v_x_4003_, 1);
v_tail_4006_ = lean_ctor_get(v_x_4003_, 2);
v_isSharedCheck_4015_ = !lean_is_exclusive(v_x_4003_);
if (v_isSharedCheck_4015_ == 0)
{
v___x_4008_ = v_x_4003_;
v_isShared_4009_ = v_isSharedCheck_4015_;
goto v_resetjp_4007_;
}
else
{
lean_inc(v_tail_4006_);
lean_inc(v_value_4005_);
lean_inc(v_key_4004_);
lean_dec(v_x_4003_);
v___x_4008_ = lean_box(0);
v_isShared_4009_ = v_isSharedCheck_4015_;
goto v_resetjp_4007_;
}
v_resetjp_4007_:
{
uint8_t v___x_4010_; 
v___x_4010_ = lean_name_eq(v_key_4004_, v_a_4002_);
if (v___x_4010_ == 0)
{
lean_object* v___x_4011_; lean_object* v___x_4013_; 
v___x_4011_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4002_, v_tail_4006_);
if (v_isShared_4009_ == 0)
{
lean_ctor_set(v___x_4008_, 2, v___x_4011_);
v___x_4013_ = v___x_4008_;
goto v_reusejp_4012_;
}
else
{
lean_object* v_reuseFailAlloc_4014_; 
v_reuseFailAlloc_4014_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4014_, 0, v_key_4004_);
lean_ctor_set(v_reuseFailAlloc_4014_, 1, v_value_4005_);
lean_ctor_set(v_reuseFailAlloc_4014_, 2, v___x_4011_);
v___x_4013_ = v_reuseFailAlloc_4014_;
goto v_reusejp_4012_;
}
v_reusejp_4012_:
{
return v___x_4013_;
}
}
else
{
lean_del_object(v___x_4008_);
lean_dec(v_value_4005_);
lean_dec(v_key_4004_);
return v_tail_4006_;
}
}
}
else
{
return v_x_4003_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg___boxed(lean_object* v_a_4016_, lean_object* v_x_4017_){
_start:
{
lean_object* v_res_4018_; 
v_res_4018_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4016_, v_x_4017_);
lean_dec(v_a_4016_);
return v_res_4018_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(lean_object* v_m_4019_, lean_object* v_a_4020_){
_start:
{
lean_object* v_size_4021_; lean_object* v_buckets_4022_; lean_object* v___x_4023_; uint64_t v___y_4025_; 
v_size_4021_ = lean_ctor_get(v_m_4019_, 0);
v_buckets_4022_ = lean_ctor_get(v_m_4019_, 1);
v___x_4023_ = lean_array_get_size(v_buckets_4022_);
if (lean_obj_tag(v_a_4020_) == 0)
{
uint64_t v___x_4054_; 
v___x_4054_ = 1723ULL;
v___y_4025_ = v___x_4054_;
goto v___jp_4024_;
}
else
{
uint64_t v_hash_4055_; 
v_hash_4055_ = lean_ctor_get_uint64(v_a_4020_, sizeof(void*)*2);
v___y_4025_ = v_hash_4055_;
goto v___jp_4024_;
}
v___jp_4024_:
{
uint64_t v___x_4026_; uint64_t v___x_4027_; uint64_t v_fold_4028_; uint64_t v___x_4029_; uint64_t v___x_4030_; uint64_t v___x_4031_; size_t v___x_4032_; size_t v___x_4033_; size_t v___x_4034_; size_t v___x_4035_; size_t v___x_4036_; lean_object* v_bkt_4037_; uint8_t v___x_4038_; 
v___x_4026_ = 32ULL;
v___x_4027_ = lean_uint64_shift_right(v___y_4025_, v___x_4026_);
v_fold_4028_ = lean_uint64_xor(v___y_4025_, v___x_4027_);
v___x_4029_ = 16ULL;
v___x_4030_ = lean_uint64_shift_right(v_fold_4028_, v___x_4029_);
v___x_4031_ = lean_uint64_xor(v_fold_4028_, v___x_4030_);
v___x_4032_ = lean_uint64_to_usize(v___x_4031_);
v___x_4033_ = lean_usize_of_nat(v___x_4023_);
v___x_4034_ = ((size_t)1ULL);
v___x_4035_ = lean_usize_sub(v___x_4033_, v___x_4034_);
v___x_4036_ = lean_usize_land(v___x_4032_, v___x_4035_);
v_bkt_4037_ = lean_array_uget_borrowed(v_buckets_4022_, v___x_4036_);
v___x_4038_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4020_, v_bkt_4037_);
if (v___x_4038_ == 0)
{
return v_m_4019_;
}
else
{
lean_object* v___x_4040_; uint8_t v_isShared_4041_; uint8_t v_isSharedCheck_4051_; 
lean_inc(v_bkt_4037_);
lean_inc_ref(v_buckets_4022_);
lean_inc(v_size_4021_);
v_isSharedCheck_4051_ = !lean_is_exclusive(v_m_4019_);
if (v_isSharedCheck_4051_ == 0)
{
lean_object* v_unused_4052_; lean_object* v_unused_4053_; 
v_unused_4052_ = lean_ctor_get(v_m_4019_, 1);
lean_dec(v_unused_4052_);
v_unused_4053_ = lean_ctor_get(v_m_4019_, 0);
lean_dec(v_unused_4053_);
v___x_4040_ = v_m_4019_;
v_isShared_4041_ = v_isSharedCheck_4051_;
goto v_resetjp_4039_;
}
else
{
lean_dec(v_m_4019_);
v___x_4040_ = lean_box(0);
v_isShared_4041_ = v_isSharedCheck_4051_;
goto v_resetjp_4039_;
}
v_resetjp_4039_:
{
lean_object* v___x_4042_; lean_object* v_buckets_x27_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4049_; 
v___x_4042_ = lean_box(0);
v_buckets_x27_4043_ = lean_array_uset(v_buckets_4022_, v___x_4036_, v___x_4042_);
v___x_4044_ = lean_unsigned_to_nat(1u);
v___x_4045_ = lean_nat_sub(v_size_4021_, v___x_4044_);
lean_dec(v_size_4021_);
v___x_4046_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4020_, v_bkt_4037_);
v___x_4047_ = lean_array_uset(v_buckets_x27_4043_, v___x_4036_, v___x_4046_);
if (v_isShared_4041_ == 0)
{
lean_ctor_set(v___x_4040_, 1, v___x_4047_);
lean_ctor_set(v___x_4040_, 0, v___x_4045_);
v___x_4049_ = v___x_4040_;
goto v_reusejp_4048_;
}
else
{
lean_object* v_reuseFailAlloc_4050_; 
v_reuseFailAlloc_4050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4050_, 0, v___x_4045_);
lean_ctor_set(v_reuseFailAlloc_4050_, 1, v___x_4047_);
v___x_4049_ = v_reuseFailAlloc_4050_;
goto v_reusejp_4048_;
}
v_reusejp_4048_:
{
return v___x_4049_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg___boxed(lean_object* v_m_4056_, lean_object* v_a_4057_){
_start:
{
lean_object* v_res_4058_; 
v_res_4058_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_m_4056_, v_a_4057_);
lean_dec(v_a_4057_);
return v_res_4058_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(lean_object* v_m_4059_, lean_object* v_a_4060_){
_start:
{
lean_object* v_buckets_4061_; lean_object* v___x_4062_; uint64_t v___y_4064_; 
v_buckets_4061_ = lean_ctor_get(v_m_4059_, 1);
v___x_4062_ = lean_array_get_size(v_buckets_4061_);
if (lean_obj_tag(v_a_4060_) == 0)
{
uint64_t v___x_4078_; 
v___x_4078_ = 1723ULL;
v___y_4064_ = v___x_4078_;
goto v___jp_4063_;
}
else
{
uint64_t v_hash_4079_; 
v_hash_4079_ = lean_ctor_get_uint64(v_a_4060_, sizeof(void*)*2);
v___y_4064_ = v_hash_4079_;
goto v___jp_4063_;
}
v___jp_4063_:
{
uint64_t v___x_4065_; uint64_t v___x_4066_; uint64_t v_fold_4067_; uint64_t v___x_4068_; uint64_t v___x_4069_; uint64_t v___x_4070_; size_t v___x_4071_; size_t v___x_4072_; size_t v___x_4073_; size_t v___x_4074_; size_t v___x_4075_; lean_object* v___x_4076_; uint8_t v___x_4077_; 
v___x_4065_ = 32ULL;
v___x_4066_ = lean_uint64_shift_right(v___y_4064_, v___x_4065_);
v_fold_4067_ = lean_uint64_xor(v___y_4064_, v___x_4066_);
v___x_4068_ = 16ULL;
v___x_4069_ = lean_uint64_shift_right(v_fold_4067_, v___x_4068_);
v___x_4070_ = lean_uint64_xor(v_fold_4067_, v___x_4069_);
v___x_4071_ = lean_uint64_to_usize(v___x_4070_);
v___x_4072_ = lean_usize_of_nat(v___x_4062_);
v___x_4073_ = ((size_t)1ULL);
v___x_4074_ = lean_usize_sub(v___x_4072_, v___x_4073_);
v___x_4075_ = lean_usize_land(v___x_4071_, v___x_4074_);
v___x_4076_ = lean_array_uget_borrowed(v_buckets_4061_, v___x_4075_);
v___x_4077_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4060_, v___x_4076_);
return v___x_4077_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg___boxed(lean_object* v_m_4080_, lean_object* v_a_4081_){
_start:
{
uint8_t v_res_4082_; lean_object* v_r_4083_; 
v_res_4082_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_m_4080_, v_a_4081_);
lean_dec(v_a_4081_);
lean_dec_ref(v_m_4080_);
v_r_4083_ = lean_box(v_res_4082_);
return v_r_4083_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(lean_object* v_start_4084_, lean_object* v_as_4085_, size_t v_i_4086_, size_t v_stop_4087_, lean_object* v_b_4088_){
_start:
{
uint8_t v___x_4089_; 
v___x_4089_ = lean_usize_dec_eq(v_i_4086_, v_stop_4087_);
if (v___x_4089_ == 0)
{
size_t v___x_4090_; size_t v___x_4091_; lean_object* v___x_4092_; 
v___x_4090_ = ((size_t)1ULL);
v___x_4091_ = lean_usize_sub(v_i_4086_, v___x_4090_);
v___x_4092_ = lean_array_uget_borrowed(v_as_4085_, v___x_4091_);
if (!lean_is_scalar(v___x_4092_))
{
lean_object* v_val_4095_; lean_object* v_fst_4096_; lean_object* v_snd_4097_; lean_object* v___y_4099_; lean_object* v___y_4117_; lean_object* v_size_4121_; lean_object* v___x_4122_; uint8_t v___x_4123_; 
v_val_4095_ = lean_ctor_get(v___x_4092_, 0);
v_fst_4096_ = lean_ctor_get(v_b_4088_, 0);
v_snd_4097_ = lean_ctor_get(v_b_4088_, 1);
v_size_4121_ = lean_ctor_get(v_fst_4096_, 0);
v___x_4122_ = lean_unsigned_to_nat(0u);
v___x_4123_ = lean_nat_dec_eq(v_size_4121_, v___x_4122_);
if (v___x_4123_ == 0)
{
lean_object* v_index_4124_; 
v_index_4124_ = lean_ctor_get(v_val_4095_, 0);
lean_inc(v_index_4124_);
v___y_4117_ = v_index_4124_;
goto v___jp_4116_;
}
else
{
uint8_t v_tag_4125_; 
lean_inc(v_snd_4097_);
lean_dec_ref(v_b_4088_);
v_tag_4125_ = 0;
struct lean_results_1 _res = {v_snd_4097_, v_tag_4125_};
return _res;
}
v___jp_4098_:
{
uint8_t v___x_4100_; 
v___x_4100_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_fst_4096_, v___y_4099_);
if (v___x_4100_ == 0)
{
lean_dec(v___y_4099_);
v_i_4086_ = v___x_4091_;
goto _start;
}
else
{
lean_object* v___x_4104_; uint8_t v_isShared_4105_; uint8_t v_isSharedCheck_4113_; 
lean_inc(v_snd_4097_);
lean_inc(v_fst_4096_);
v_isSharedCheck_4113_ = !lean_is_exclusive(v_b_4088_);
if (v_isSharedCheck_4113_ == 0)
{
lean_object* v_unused_4114_; lean_object* v_unused_4115_; 
v_unused_4114_ = lean_ctor_get(v_b_4088_, 1);
lean_dec(v_unused_4114_);
v_unused_4115_ = lean_ctor_get(v_b_4088_, 0);
lean_dec(v_unused_4115_);
v___x_4104_ = v_b_4088_;
v_isShared_4105_ = v_isSharedCheck_4113_;
goto v_resetjp_4103_;
}
else
{
lean_dec(v_b_4088_);
v___x_4104_ = lean_box(0);
v_isShared_4105_ = v_isSharedCheck_4113_;
goto v_resetjp_4103_;
}
v_resetjp_4103_:
{
lean_object* v___x_4106_; lean_object* v___x_4107_; lean_object* v___x_4109_; 
v___x_4106_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_fst_4096_, v___y_4099_);
lean_dec(v___y_4099_);
lean_inc(v_val_4095_);
v___x_4107_ = lean_array_push(v_snd_4097_, v_val_4095_);
if (v_isShared_4105_ == 0)
{
lean_ctor_set(v___x_4104_, 1, v___x_4107_);
lean_ctor_set(v___x_4104_, 0, v___x_4106_);
v___x_4109_ = v___x_4104_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4112_; 
v_reuseFailAlloc_4112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4112_, 0, v___x_4106_);
lean_ctor_set(v_reuseFailAlloc_4112_, 1, v___x_4107_);
v___x_4109_ = v_reuseFailAlloc_4112_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
v_i_4086_ = v___x_4091_;
v_b_4088_ = v___x_4109_;
goto _start;
}
}
}
}
v___jp_4116_:
{
uint8_t v___x_4118_; 
v___x_4118_ = lean_nat_dec_lt(v___y_4117_, v_start_4084_);
lean_dec(v___y_4117_);
if (v___x_4118_ == 0)
{
lean_object* v_userName_4119_; 
v_userName_4119_ = lean_ctor_get(v_val_4095_, 2);
lean_inc(v_userName_4119_);
v___y_4099_ = v_userName_4119_;
goto v___jp_4098_;
}
else
{
uint8_t v_tag_4120_; 
lean_inc(v_snd_4097_);
lean_dec_ref(v_b_4088_);
v_tag_4120_ = 0;
struct lean_results_1 _res = {v_snd_4097_, v_tag_4120_};
return _res;
}
}
}
else
{
v_i_4086_ = v___x_4091_;
goto _start;
}
}
else
{
uint8_t v_tag_4126_; 
v_tag_4126_ = 1;
struct lean_results_1 _res = {v_b_4088_, v_tag_4126_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_start_4127_, lean_object* v_as_4128_, lean_object* v_i_4129_, lean_object* v_stop_4130_, lean_object* v_b_4131_){
_start:
{
size_t v_i_boxed_4132_; size_t v_stop_boxed_4133_; lean_object* v_res_4134_; 
v_i_boxed_4132_ = lean_unbox_usize(v_i_4129_);
lean_dec(v_i_4129_);
v_stop_boxed_4133_ = lean_unbox_usize(v_stop_4130_);
lean_dec(v_stop_4130_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4127_, v_as_4128_, v_i_boxed_4132_, v_stop_boxed_4133_, v_b_4131_);
v_res_4134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4134_, 0, _res.v0);
}
lean_dec_ref(v_as_4128_);
lean_dec(v_start_4127_);
return v_res_4134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(lean_object* v_start_4135_, lean_object* v_x_4136_, lean_object* v_x_4137_){
_start:
{
if (lean_ptr_tag(v_x_4136_) == 0)
{
lean_object* v_cs_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; uint8_t v___x_4141_; 
v_cs_4138_ = lean_ctor_get(v_x_4136_, 0);
v___x_4139_ = lean_array_get_size(v_cs_4138_);
v___x_4140_ = lean_unsigned_to_nat(0u);
v___x_4141_ = lean_nat_dec_lt(v___x_4140_, v___x_4139_);
if (v___x_4141_ == 0)
{
uint8_t v_tag_4142_; 
v_tag_4142_ = 1;
struct lean_results_1 _res = {v_x_4137_, v_tag_4142_};
return _res;
}
else
{
size_t v___x_4143_; size_t v___x_4144_; 
v___x_4143_ = lean_usize_of_nat(v___x_4139_);
v___x_4144_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4135_, v_cs_4138_, v___x_4143_, v___x_4144_, v_x_4137_);
}
}
else
{
lean_object* v_vs_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; uint8_t v___x_4150_; 
v_vs_4147_ = lean_ctor_get(v_x_4136_, 0);
v___x_4148_ = lean_array_get_size(v_vs_4147_);
v___x_4149_ = lean_unsigned_to_nat(0u);
v___x_4150_ = lean_nat_dec_lt(v___x_4149_, v___x_4148_);
if (v___x_4150_ == 0)
{
uint8_t v_tag_4151_; 
v_tag_4151_ = 1;
struct lean_results_1 _res = {v_x_4137_, v_tag_4151_};
return _res;
}
else
{
size_t v___x_4152_; size_t v___x_4153_; 
v___x_4152_ = lean_usize_of_nat(v___x_4148_);
v___x_4153_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4135_, v_vs_4147_, v___x_4152_, v___x_4153_, v_x_4137_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_start_4156_, lean_object* v_as_4157_, size_t v_i_4158_, size_t v_stop_4159_, lean_object* v_b_4160_){
_start:
{
uint8_t v___x_4161_; 
v___x_4161_ = lean_usize_dec_eq(v_i_4158_, v_stop_4159_);
if (v___x_4161_ == 0)
{
size_t v___x_4162_; size_t v___x_4163_; lean_object* v___x_4164_; lean_object* v___y_4165_; uint8_t v___y_4166_; 
v___x_4162_ = ((size_t)1ULL);
v___x_4163_ = lean_usize_sub(v_i_4158_, v___x_4162_);
v___x_4164_ = lean_array_uget_borrowed(v_as_4157_, v___x_4163_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4156_, v___x_4164_, v_b_4160_);
v___y_4165_ = _res.v0;
v___y_4166_ = _res.v1;
}
if (v___y_4166_ == 0)
{
struct lean_results_1 _res = {v___y_4165_, v___y_4166_};
return _res;
}
else
{
v_i_4158_ = v___x_4163_;
v_b_4160_ = v___y_4165_;
goto _start;
}
}
else
{
uint8_t v_tag_4169_; 
v_tag_4169_ = 1;
struct lean_results_1 _res = {v_b_4160_, v_tag_4169_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_start_4170_, lean_object* v_as_4171_, lean_object* v_i_4172_, lean_object* v_stop_4173_, lean_object* v_b_4174_){
_start:
{
size_t v_i_boxed_4175_; size_t v_stop_boxed_4176_; lean_object* v_res_4177_; 
v_i_boxed_4175_ = lean_unbox_usize(v_i_4172_);
lean_dec(v_i_4172_);
v_stop_boxed_4176_ = lean_unbox_usize(v_stop_4173_);
lean_dec(v_stop_4173_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4170_, v_as_4171_, v_i_boxed_4175_, v_stop_boxed_4176_, v_b_4174_);
v_res_4177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4177_, 0, _res.v0);
}
lean_dec_ref(v_as_4171_);
lean_dec(v_start_4170_);
return v_res_4177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg___boxed(lean_object* v_start_4178_, lean_object* v_x_4179_, lean_object* v_x_4180_){
_start:
{
lean_object* v_res_4181_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4178_, v_x_4179_, v_x_4180_);
v_res_4181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4181_, 0, _res.v0);
}
lean_dec_ref(v_x_4179_);
lean_dec(v_start_4178_);
return v_res_4181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(lean_object* v_start_4182_, lean_object* v_t_4183_, lean_object* v_init_4184_){
_start:
{
lean_object* v_root_4185_; lean_object* v_tail_4186_; lean_object* v___x_4187_; lean_object* v___x_4188_; uint8_t v___x_4189_; 
v_root_4185_ = lean_ctor_get(v_t_4183_, 0);
v_tail_4186_ = lean_ctor_get(v_t_4183_, 1);
v___x_4187_ = lean_array_get_size(v_tail_4186_);
v___x_4188_ = lean_unsigned_to_nat(0u);
v___x_4189_ = lean_nat_dec_lt(v___x_4188_, v___x_4187_);
if (v___x_4189_ == 0)
{
return l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4182_, v_root_4185_, v_init_4184_);
}
else
{
size_t v___x_4192_; size_t v___x_4193_; lean_object* v___y_4194_; uint8_t v___y_4195_; 
v___x_4192_ = lean_usize_of_nat(v___x_4187_);
v___x_4193_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4182_, v_tail_4186_, v___x_4192_, v___x_4193_, v_init_4184_);
v___y_4194_ = _res.v0;
v___y_4195_ = _res.v1;
}
if (v___y_4195_ == 0)
{
struct lean_results_1 _res = {v___y_4194_, v___y_4195_};
return _res;
}
else
{
return l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4182_, v_root_4185_, v___y_4194_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg___boxed(lean_object* v_start_4198_, lean_object* v_t_4199_, lean_object* v_init_4200_){
_start:
{
lean_object* v_res_4201_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4198_, v_t_4199_, v_init_4200_);
v_res_4201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4201_, 0, _res.v0);
}
lean_dec_ref(v_t_4199_);
lean_dec(v_start_4198_);
return v_res_4201_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(lean_object* v_start_4202_, lean_object* v_lctx_4203_, lean_object* v_init_4204_){
_start:
{
lean_object* v_decls_4205_; 
v_decls_4205_ = lean_ctor_get(v_lctx_4203_, 1);
return l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4202_, v_decls_4205_, v_init_4204_);
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg___boxed(lean_object* v_start_4208_, lean_object* v_lctx_4209_, lean_object* v_init_4210_){
_start:
{
lean_object* v_res_4211_; 
{
struct lean_results_1 _res = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4208_, v_lctx_4209_, v_init_4210_);
v_res_4211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4211_, 0, _res.v0);
}
lean_dec_ref(v_lctx_4209_);
lean_dec(v_start_4208_);
return v_res_4211_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___redArg(lean_object* v_lctx_4214_, lean_object* v_userNames_4215_, lean_object* v_start_4216_){
_start:
{
lean_object* v___x_4217_; lean_object* v___x_4218_; lean_object* v___y_4219_; uint8_t v___y_4220_; 
v___x_4217_ = ((lean_object*)(l_Lean_LocalContext_findFromUserNames___redArg___closed__0));
v___x_4218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4218_, 0, v_userNames_4215_);
lean_ctor_set(v___x_4218_, 1, v___x_4217_);
{
struct lean_results_1 _res = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4216_, v_lctx_4214_, v___x_4218_);
v___y_4219_ = _res.v0;
v___y_4220_ = _res.v1;
}
if (v___y_4220_ == 0)
{
lean_object* v___x_4221_; 
v___x_4221_ = l_Array_reverse___redArg(v___y_4219_);
return v___x_4221_;
}
else
{
lean_object* v_snd_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; 
v_snd_4222_ = lean_ctor_get(v___y_4219_, 1);
lean_inc(v_snd_4222_);
lean_dec(v___y_4219_);
v___x_4223_ = l_Array_reverse___redArg(v_snd_4222_);
v___x_4224_ = l_Array_reverse___redArg(v___x_4223_);
return v___x_4224_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___redArg___boxed(lean_object* v_lctx_4225_, lean_object* v_userNames_4226_, lean_object* v_start_4227_){
_start:
{
lean_object* v_res_4228_; 
v_res_4228_ = l_Lean_LocalContext_findFromUserNames___redArg(v_lctx_4225_, v_userNames_4226_, v_start_4227_);
lean_dec(v_start_4227_);
lean_dec_ref(v_lctx_4225_);
return v_res_4228_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames(lean_object* v_00_u03b1_4229_, lean_object* v_lctx_4230_, lean_object* v_userNames_4231_, lean_object* v_start_4232_){
_start:
{
lean_object* v___x_4233_; 
v___x_4233_ = l_Lean_LocalContext_findFromUserNames___redArg(v_lctx_4230_, v_userNames_4231_, v_start_4232_);
return v___x_4233_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___boxed(lean_object* v_00_u03b1_4234_, lean_object* v_lctx_4235_, lean_object* v_userNames_4236_, lean_object* v_start_4237_){
_start:
{
lean_object* v_res_4238_; 
v_res_4238_ = l_Lean_LocalContext_findFromUserNames(v_00_u03b1_4234_, v_lctx_4235_, v_userNames_4236_, v_start_4237_);
lean_dec(v_start_4237_);
lean_dec_ref(v_lctx_4235_);
return v_res_4238_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0(lean_object* v_00_u03b2_4239_, lean_object* v_m_4240_, lean_object* v_a_4241_){
_start:
{
uint8_t v___x_4242_; 
v___x_4242_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_m_4240_, v_a_4241_);
return v___x_4242_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___boxed(lean_object* v_00_u03b2_4243_, lean_object* v_m_4244_, lean_object* v_a_4245_){
_start:
{
uint8_t v_res_4246_; lean_object* v_r_4247_; 
v_res_4246_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0(v_00_u03b2_4243_, v_m_4244_, v_a_4245_);
lean_dec(v_a_4245_);
lean_dec_ref(v_m_4244_);
v_r_4247_ = lean_box(v_res_4246_);
return v_r_4247_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1(lean_object* v_00_u03b2_4248_, lean_object* v_m_4249_, lean_object* v_a_4250_){
_start:
{
lean_object* v___x_4251_; 
v___x_4251_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_m_4249_, v_a_4250_);
return v___x_4251_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___boxed(lean_object* v_00_u03b2_4252_, lean_object* v_m_4253_, lean_object* v_a_4254_){
_start:
{
lean_object* v_res_4255_; 
v_res_4255_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1(v_00_u03b2_4252_, v_m_4253_, v_a_4254_);
lean_dec(v_a_4254_);
return v_res_4255_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2(lean_object* v_00_u03b1_4256_, lean_object* v_start_4257_, lean_object* v_lctx_4258_, lean_object* v_init_4259_){
_start:
{
return l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4257_, v_lctx_4258_, v_init_4259_);
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___boxed(lean_object* v_00_u03b1_4262_, lean_object* v_start_4263_, lean_object* v_lctx_4264_, lean_object* v_init_4265_){
_start:
{
lean_object* v_res_4266_; 
{
struct lean_results_1 _res = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2(v_00_u03b1_4262_, v_start_4263_, v_lctx_4264_, v_init_4265_);
v_res_4266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4266_, 0, _res.v0);
}
lean_dec_ref(v_lctx_4264_);
lean_dec(v_start_4263_);
return v_res_4266_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0(lean_object* v_00_u03b2_4267_, lean_object* v_a_4268_, lean_object* v_x_4269_){
_start:
{
uint8_t v___x_4270_; 
v___x_4270_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4268_, v_x_4269_);
return v___x_4270_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4271_, lean_object* v_a_4272_, lean_object* v_x_4273_){
_start:
{
uint8_t v_res_4274_; lean_object* v_r_4275_; 
v_res_4274_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0(v_00_u03b2_4271_, v_a_4272_, v_x_4273_);
lean_dec(v_x_4273_);
lean_dec(v_a_4272_);
v_r_4275_ = lean_box(v_res_4274_);
return v_r_4275_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2(lean_object* v_00_u03b2_4276_, lean_object* v_a_4277_, lean_object* v_x_4278_){
_start:
{
lean_object* v___x_4279_; 
v___x_4279_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4277_, v_x_4278_);
return v___x_4279_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___boxed(lean_object* v_00_u03b2_4280_, lean_object* v_a_4281_, lean_object* v_x_4282_){
_start:
{
lean_object* v_res_4283_; 
v_res_4283_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2(v_00_u03b2_4280_, v_a_4281_, v_x_4282_);
lean_dec(v_a_4281_);
return v_res_4283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4(lean_object* v_00_u03b1_4284_, lean_object* v_start_4285_, lean_object* v_t_4286_, lean_object* v_init_4287_){
_start:
{
return l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4285_, v_t_4286_, v_init_4287_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___boxed(lean_object* v_00_u03b1_4290_, lean_object* v_start_4291_, lean_object* v_t_4292_, lean_object* v_init_4293_){
_start:
{
lean_object* v_res_4294_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4(v_00_u03b1_4290_, v_start_4291_, v_t_4292_, v_init_4293_);
v_res_4294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4294_, 0, _res.v0);
}
lean_dec_ref(v_t_4292_);
lean_dec(v_start_4291_);
return v_res_4294_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5(lean_object* v_00_u03b1_4295_, lean_object* v_start_4296_, lean_object* v_x_4297_, lean_object* v_x_4298_){
_start:
{
return l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4296_, v_x_4297_, v_x_4298_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___boxed(lean_object* v_00_u03b1_4301_, lean_object* v_start_4302_, lean_object* v_x_4303_, lean_object* v_x_4304_){
_start:
{
lean_object* v_res_4305_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5(v_00_u03b1_4301_, v_start_4302_, v_x_4303_, v_x_4304_);
v_res_4305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4305_, 0, _res.v0);
}
lean_dec_ref(v_x_4303_);
lean_dec(v_start_4302_);
return v_res_4305_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6(lean_object* v_00_u03b1_4306_, lean_object* v_start_4307_, lean_object* v_as_4308_, size_t v_i_4309_, size_t v_stop_4310_, lean_object* v_b_4311_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4307_, v_as_4308_, v_i_4309_, v_stop_4310_, v_b_4311_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_4314_, lean_object* v_start_4315_, lean_object* v_as_4316_, lean_object* v_i_4317_, lean_object* v_stop_4318_, lean_object* v_b_4319_){
_start:
{
size_t v_i_boxed_4320_; size_t v_stop_boxed_4321_; lean_object* v_res_4322_; 
v_i_boxed_4320_ = lean_unbox_usize(v_i_4317_);
lean_dec(v_i_4317_);
v_stop_boxed_4321_ = lean_unbox_usize(v_stop_4318_);
lean_dec(v_stop_4318_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6(v_00_u03b1_4314_, v_start_4315_, v_as_4316_, v_i_boxed_4320_, v_stop_boxed_4321_, v_b_4319_);
v_res_4322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4322_, 0, _res.v0);
}
lean_dec_ref(v_as_4316_);
lean_dec(v_start_4315_);
return v_res_4322_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6(lean_object* v_00_u03b1_4323_, lean_object* v_start_4324_, lean_object* v_as_4325_, size_t v_i_4326_, size_t v_stop_4327_, lean_object* v_b_4328_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4324_, v_as_4325_, v_i_4326_, v_stop_4327_, v_b_4328_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___boxed(lean_object* v_00_u03b1_4331_, lean_object* v_start_4332_, lean_object* v_as_4333_, lean_object* v_i_4334_, lean_object* v_stop_4335_, lean_object* v_b_4336_){
_start:
{
size_t v_i_boxed_4337_; size_t v_stop_boxed_4338_; lean_object* v_res_4339_; 
v_i_boxed_4337_ = lean_unbox_usize(v_i_4334_);
lean_dec(v_i_4334_);
v_stop_boxed_4338_ = lean_unbox_usize(v_stop_4335_);
lean_dec(v_stop_4335_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6(v_00_u03b1_4331_, v_start_4332_, v_as_4333_, v_i_boxed_4337_, v_stop_boxed_4338_, v_b_4336_);
v_res_4339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4339_, 0, _res.v0);
}
lean_dec_ref(v_as_4333_);
lean_dec(v_start_4332_);
return v_res_4339_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLCtxOfMonadLift___redArg(lean_object* v_inst_4340_, lean_object* v_inst_4341_){
_start:
{
lean_object* v___x_4342_; 
v___x_4342_ = lean_apply_2(v_inst_4340_, lean_box(0), v_inst_4341_);
return v___x_4342_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLCtxOfMonadLift(lean_object* v_m_4343_, lean_object* v_n_4344_, lean_object* v_inst_4345_, lean_object* v_inst_4346_){
_start:
{
lean_object* v___x_4347_; 
v___x_4347_ = lean_apply_2(v_inst_4345_, lean_box(0), v_inst_4346_);
return v___x_4347_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__0(lean_object* v_toPure_4348_, lean_object* v_d_x3f_4349_, lean_object* v_b_4350_){
_start:
{
if (!lean_is_scalar(v_d_x3f_4349_))
{
lean_object* v_val_4353_; lean_object* v___x_4355_; uint8_t v_isShared_4356_; uint8_t v_isSharedCheck_4368_; 
v_val_4353_ = lean_ctor_get(v_d_x3f_4349_, 0);
v_isSharedCheck_4368_ = !lean_is_exclusive(v_d_x3f_4349_);
if (v_isSharedCheck_4368_ == 0)
{
v___x_4355_ = v_d_x3f_4349_;
v_isShared_4356_ = v_isSharedCheck_4368_;
goto v_resetjp_4354_;
}
else
{
lean_inc(v_val_4353_);
lean_dec(v_d_x3f_4349_);
v___x_4355_ = lean_box(0);
v_isShared_4356_ = v_isSharedCheck_4368_;
goto v_resetjp_4354_;
}
v_resetjp_4354_:
{
uint8_t v___x_4357_; 
v___x_4357_ = l_Lean_LocalDecl_isImplementationDetail(v_val_4353_);
if (v___x_4357_ == 0)
{
lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4361_; 
v___x_4358_ = l_Lean_LocalDecl_toExpr(v_val_4353_);
v___x_4359_ = lean_array_push(v_b_4350_, v___x_4358_);
if (v_isShared_4356_ == 0)
{
lean_ctor_set(v___x_4355_, 0, v___x_4359_);
v___x_4361_ = v___x_4355_;
goto v_reusejp_4360_;
}
else
{
lean_object* v_reuseFailAlloc_4363_; 
v_reuseFailAlloc_4363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4363_, 0, v___x_4359_);
v___x_4361_ = v_reuseFailAlloc_4363_;
goto v_reusejp_4360_;
}
v_reusejp_4360_:
{
lean_object* v___x_4362_; 
v___x_4362_ = lean_apply_2(v_toPure_4348_, lean_box(0), v___x_4361_);
return v___x_4362_;
}
}
else
{
lean_object* v___x_4365_; 
lean_dec(v_val_4353_);
if (v_isShared_4356_ == 0)
{
lean_ctor_set(v___x_4355_, 0, v_b_4350_);
v___x_4365_ = v___x_4355_;
goto v_reusejp_4364_;
}
else
{
lean_object* v_reuseFailAlloc_4367_; 
v_reuseFailAlloc_4367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4367_, 0, v_b_4350_);
v___x_4365_ = v_reuseFailAlloc_4367_;
goto v_reusejp_4364_;
}
v_reusejp_4364_:
{
lean_object* v___x_4366_; 
v___x_4366_ = lean_apply_2(v_toPure_4348_, lean_box(0), v___x_4365_);
return v___x_4366_;
}
}
}
}
else
{
lean_object* v___x_4351_; lean_object* v___x_4352_; 
v___x_4351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4351_, 0, v_b_4350_);
v___x_4352_ = lean_apply_2(v_toPure_4348_, lean_box(0), v___x_4351_);
return v___x_4352_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__1(lean_object* v_toPure_4369_, lean_object* v_____s_4370_){
_start:
{
lean_object* v___x_4371_; 
v___x_4371_ = lean_apply_2(v_toPure_4369_, lean_box(0), v_____s_4370_);
return v___x_4371_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__2(lean_object* v_inst_4372_, lean_object* v_hs_4373_, lean_object* v___f_4374_, lean_object* v_toBind_4375_, lean_object* v___f_4376_, lean_object* v_____do__lift_4377_){
_start:
{
lean_object* v_decls_4378_; lean_object* v___x_4379_; lean_object* v___x_4380_; 
v_decls_4378_ = lean_ctor_get(v_____do__lift_4377_, 1);
v___x_4379_ = l_Lean_PersistentArray_forIn___redArg(v_inst_4372_, v_decls_4378_, v_hs_4373_, v___f_4374_);
v___x_4380_ = lean_apply_4(v_toBind_4375_, lean_box(0), lean_box(0), v___x_4379_, v___f_4376_);
return v___x_4380_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__2___boxed(lean_object* v_inst_4381_, lean_object* v_hs_4382_, lean_object* v___f_4383_, lean_object* v_toBind_4384_, lean_object* v___f_4385_, lean_object* v_____do__lift_4386_){
_start:
{
lean_object* v_res_4387_; 
v_res_4387_ = l_Lean_getLocalHyps___redArg___lam__2(v_inst_4381_, v_hs_4382_, v___f_4383_, v_toBind_4384_, v___f_4385_, v_____do__lift_4386_);
lean_dec_ref(v_____do__lift_4386_);
return v_res_4387_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg(lean_object* v_inst_4390_, lean_object* v_inst_4391_){
_start:
{
lean_object* v_toApplicative_4392_; lean_object* v_toBind_4393_; lean_object* v_toPure_4394_; lean_object* v_hs_4395_; lean_object* v___f_4396_; lean_object* v___f_4397_; lean_object* v___f_4398_; lean_object* v___x_4399_; 
v_toApplicative_4392_ = lean_ctor_get(v_inst_4390_, 0);
v_toBind_4393_ = lean_ctor_get(v_inst_4390_, 1);
lean_inc_n(v_toBind_4393_, 2);
v_toPure_4394_ = lean_ctor_get(v_toApplicative_4392_, 1);
v_hs_4395_ = ((lean_object*)(l_Lean_getLocalHyps___redArg___closed__0));
lean_inc_n(v_toPure_4394_, 2);
v___f_4396_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4396_, 0, v_toPure_4394_);
v___f_4397_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4397_, 0, v_toPure_4394_);
v___f_4398_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_4398_, 0, v_inst_4390_);
lean_closure_set(v___f_4398_, 1, v_hs_4395_);
lean_closure_set(v___f_4398_, 2, v___f_4396_);
lean_closure_set(v___f_4398_, 3, v_toBind_4393_);
lean_closure_set(v___f_4398_, 4, v___f_4397_);
v___x_4399_ = lean_apply_4(v_toBind_4393_, lean_box(0), lean_box(0), v_inst_4391_, v___f_4398_);
return v___x_4399_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps(lean_object* v_m_4400_, lean_object* v_inst_4401_, lean_object* v_inst_4402_){
_start:
{
lean_object* v___x_4403_; 
v___x_4403_ = l_Lean_getLocalHyps___redArg(v_inst_4401_, v_inst_4402_);
return v___x_4403_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_replaceFVarId(lean_object* v_fvarId_4404_, lean_object* v_e_4405_, lean_object* v_d_4406_){
_start:
{
lean_object* v___y_4408_; lean_object* v_fvarId_4440_; 
v_fvarId_4440_ = lean_ctor_get(v_d_4406_, 1);
lean_inc(v_fvarId_4440_);
v___y_4408_ = v_fvarId_4440_;
goto v___jp_4407_;
v___jp_4407_:
{
uint8_t v___x_4409_; 
v___x_4409_ = l_Lean_instBEqFVarId_beq(v___y_4408_, v_fvarId_4404_);
lean_dec(v___y_4408_);
if (v___x_4409_ == 0)
{
if (lean_ptr_tag(v_d_4406_) == 0)
{
lean_object* v_index_4410_; lean_object* v_fvarId_4411_; lean_object* v_userName_4412_; lean_object* v_type_4413_; uint8_t v_bi_4414_; uint8_t v_kind_4415_; lean_object* v___x_4417_; uint8_t v_isShared_4418_; uint8_t v_isSharedCheck_4423_; 
v_index_4410_ = lean_ctor_get(v_d_4406_, 0);
v_fvarId_4411_ = lean_ctor_get(v_d_4406_, 1);
v_userName_4412_ = lean_ctor_get(v_d_4406_, 2);
v_type_4413_ = lean_ctor_get(v_d_4406_, 3);
v_bi_4414_ = lean_ctor_get_uint8(v_d_4406_, sizeof(void*)*4);
v_kind_4415_ = lean_ctor_get_uint8(v_d_4406_, sizeof(void*)*4 + 1);
v_isSharedCheck_4423_ = !lean_is_exclusive(v_d_4406_);
if (v_isSharedCheck_4423_ == 0)
{
v___x_4417_ = v_d_4406_;
v_isShared_4418_ = v_isSharedCheck_4423_;
goto v_resetjp_4416_;
}
else
{
lean_inc(v_type_4413_);
lean_inc(v_userName_4412_);
lean_inc(v_fvarId_4411_);
lean_inc(v_index_4410_);
lean_dec(v_d_4406_);
v___x_4417_ = lean_box(0);
v_isShared_4418_ = v_isSharedCheck_4423_;
goto v_resetjp_4416_;
}
v_resetjp_4416_:
{
lean_object* v___x_4419_; lean_object* v___x_4421_; 
v___x_4419_ = l_Lean_Expr_replaceFVarId(v_type_4413_, v_fvarId_4404_, v_e_4405_);
lean_dec_ref(v_type_4413_);
if (v_isShared_4418_ == 0)
{
lean_ctor_set(v___x_4417_, 3, v___x_4419_);
v___x_4421_ = v___x_4417_;
goto v_reusejp_4420_;
}
else
{
lean_object* v_reuseFailAlloc_4422_; 
v_reuseFailAlloc_4422_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4422_, 0, v_index_4410_);
lean_ctor_set(v_reuseFailAlloc_4422_, 1, v_fvarId_4411_);
lean_ctor_set(v_reuseFailAlloc_4422_, 2, v_userName_4412_);
lean_ctor_set(v_reuseFailAlloc_4422_, 3, v___x_4419_);
lean_ctor_set_uint8(v_reuseFailAlloc_4422_, sizeof(void*)*4, v_bi_4414_);
lean_ctor_set_uint8(v_reuseFailAlloc_4422_, sizeof(void*)*4 + 1, v_kind_4415_);
v___x_4421_ = v_reuseFailAlloc_4422_;
goto v_reusejp_4420_;
}
v_reusejp_4420_:
{
return v___x_4421_;
}
}
}
else
{
lean_object* v_index_4424_; lean_object* v_fvarId_4425_; lean_object* v_userName_4426_; lean_object* v_type_4427_; lean_object* v_value_4428_; uint8_t v_nondep_4429_; uint8_t v_kind_4430_; lean_object* v___x_4432_; uint8_t v_isShared_4433_; uint8_t v_isSharedCheck_4439_; 
v_index_4424_ = lean_ctor_get(v_d_4406_, 0);
v_fvarId_4425_ = lean_ctor_get(v_d_4406_, 1);
v_userName_4426_ = lean_ctor_get(v_d_4406_, 2);
v_type_4427_ = lean_ctor_get(v_d_4406_, 3);
v_value_4428_ = lean_ctor_get(v_d_4406_, 4);
v_nondep_4429_ = lean_ctor_get_uint8(v_d_4406_, sizeof(void*)*5);
v_kind_4430_ = lean_ctor_get_uint8(v_d_4406_, sizeof(void*)*5 + 1);
v_isSharedCheck_4439_ = !lean_is_exclusive(v_d_4406_);
if (v_isSharedCheck_4439_ == 0)
{
v___x_4432_ = v_d_4406_;
v_isShared_4433_ = v_isSharedCheck_4439_;
goto v_resetjp_4431_;
}
else
{
lean_inc(v_value_4428_);
lean_inc(v_type_4427_);
lean_inc(v_userName_4426_);
lean_inc(v_fvarId_4425_);
lean_inc(v_index_4424_);
lean_dec(v_d_4406_);
v___x_4432_ = lean_box(0);
v_isShared_4433_ = v_isSharedCheck_4439_;
goto v_resetjp_4431_;
}
v_resetjp_4431_:
{
lean_object* v___x_4434_; lean_object* v___x_4435_; lean_object* v___x_4437_; 
lean_inc(v_fvarId_4404_);
v___x_4434_ = l_Lean_Expr_replaceFVarId(v_type_4427_, v_fvarId_4404_, v_e_4405_);
lean_dec_ref(v_type_4427_);
v___x_4435_ = l_Lean_Expr_replaceFVarId(v_value_4428_, v_fvarId_4404_, v_e_4405_);
lean_dec_ref(v_value_4428_);
if (v_isShared_4433_ == 0)
{
lean_ctor_set(v___x_4432_, 4, v___x_4435_);
lean_ctor_set(v___x_4432_, 3, v___x_4434_);
v___x_4437_ = v___x_4432_;
goto v_reusejp_4436_;
}
else
{
lean_object* v_reuseFailAlloc_4438_; 
v_reuseFailAlloc_4438_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_4438_, 0, v_index_4424_);
lean_ctor_set(v_reuseFailAlloc_4438_, 1, v_fvarId_4425_);
lean_ctor_set(v_reuseFailAlloc_4438_, 2, v_userName_4426_);
lean_ctor_set(v_reuseFailAlloc_4438_, 3, v___x_4434_);
lean_ctor_set(v_reuseFailAlloc_4438_, 4, v___x_4435_);
lean_ctor_set_uint8(v_reuseFailAlloc_4438_, sizeof(void*)*5, v_nondep_4429_);
lean_ctor_set_uint8(v_reuseFailAlloc_4438_, sizeof(void*)*5 + 1, v_kind_4430_);
v___x_4437_ = v_reuseFailAlloc_4438_;
goto v_reusejp_4436_;
}
v_reusejp_4436_:
{
return v___x_4437_;
}
}
}
}
else
{
lean_dec(v_fvarId_4404_);
return v_d_4406_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_replaceFVarId___boxed(lean_object* v_fvarId_4441_, lean_object* v_e_4442_, lean_object* v_d_4443_){
_start:
{
lean_object* v_res_4444_; 
v_res_4444_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4441_, v_e_4442_, v_d_4443_);
lean_dec_ref(v_e_4442_);
return v_res_4444_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId___lam__0(lean_object* v_fvarId_4445_, lean_object* v_e_4446_, lean_object* v_x_4447_){
_start:
{
lean_object* v___x_4448_; 
v___x_4448_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4445_, v_e_4446_, v_x_4447_);
return v___x_4448_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId___lam__0___boxed(lean_object* v_fvarId_4449_, lean_object* v_e_4450_, lean_object* v_x_4451_){
_start:
{
lean_object* v_res_4452_; 
v_res_4452_ = l_Lean_LocalContext_replaceFVarId___lam__0(v_fvarId_4449_, v_e_4450_, v_x_4451_);
lean_dec_ref(v_e_4450_);
return v_res_4452_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(lean_object* v_fvarId_4453_, lean_object* v_e_4454_, size_t v_sz_4455_, size_t v_i_4456_, lean_object* v_bs_4457_){
_start:
{
uint8_t v___x_4458_; 
v___x_4458_ = lean_usize_dec_lt(v_i_4456_, v_sz_4455_);
if (v___x_4458_ == 0)
{
lean_dec(v_fvarId_4453_);
return v_bs_4457_;
}
else
{
lean_object* v_v_4459_; lean_object* v___x_4460_; lean_object* v_bs_x27_4461_; lean_object* v___y_4463_; 
v_v_4459_ = lean_array_uget(v_bs_4457_, v_i_4456_);
v___x_4460_ = lean_unsigned_to_nat(0u);
v_bs_x27_4461_ = lean_array_uset(v_bs_4457_, v_i_4456_, v___x_4460_);
if (!lean_is_scalar(v_v_4459_))
{
lean_object* v_val_4468_; lean_object* v___x_4470_; uint8_t v_isShared_4471_; uint8_t v_isSharedCheck_4476_; 
v_val_4468_ = lean_ctor_get(v_v_4459_, 0);
v_isSharedCheck_4476_ = !lean_is_exclusive(v_v_4459_);
if (v_isSharedCheck_4476_ == 0)
{
v___x_4470_ = v_v_4459_;
v_isShared_4471_ = v_isSharedCheck_4476_;
goto v_resetjp_4469_;
}
else
{
lean_inc(v_val_4468_);
lean_dec(v_v_4459_);
v___x_4470_ = lean_box(0);
v_isShared_4471_ = v_isSharedCheck_4476_;
goto v_resetjp_4469_;
}
v_resetjp_4469_:
{
lean_object* v___x_4472_; lean_object* v___x_4474_; 
lean_inc(v_fvarId_4453_);
v___x_4472_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4453_, v_e_4454_, v_val_4468_);
if (v_isShared_4471_ == 0)
{
lean_ctor_set(v___x_4470_, 0, v___x_4472_);
v___x_4474_ = v___x_4470_;
goto v_reusejp_4473_;
}
else
{
lean_object* v_reuseFailAlloc_4475_; 
v_reuseFailAlloc_4475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4475_, 0, v___x_4472_);
v___x_4474_ = v_reuseFailAlloc_4475_;
goto v_reusejp_4473_;
}
v_reusejp_4473_:
{
v___y_4463_ = v___x_4474_;
goto v___jp_4462_;
}
}
}
else
{
v___y_4463_ = v_v_4459_;
goto v___jp_4462_;
}
v___jp_4462_:
{
size_t v___x_4464_; size_t v___x_4465_; lean_object* v___x_4466_; 
v___x_4464_ = ((size_t)1ULL);
v___x_4465_ = lean_usize_add(v_i_4456_, v___x_4464_);
v___x_4466_ = lean_array_uset(v_bs_x27_4461_, v_i_4456_, v___y_4463_);
v_i_4456_ = v___x_4465_;
v_bs_4457_ = v___x_4466_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2___boxed(lean_object* v_fvarId_4477_, lean_object* v_e_4478_, lean_object* v_sz_4479_, lean_object* v_i_4480_, lean_object* v_bs_4481_){
_start:
{
size_t v_sz_boxed_4482_; size_t v_i_boxed_4483_; lean_object* v_res_4484_; 
v_sz_boxed_4482_ = lean_unbox_usize(v_sz_4479_);
lean_dec(v_sz_4479_);
v_i_boxed_4483_ = lean_unbox_usize(v_i_4480_);
lean_dec(v_i_4480_);
v_res_4484_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4477_, v_e_4478_, v_sz_boxed_4482_, v_i_boxed_4483_, v_bs_4481_);
lean_dec_ref(v_e_4478_);
return v_res_4484_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1(lean_object* v_fvarId_4485_, lean_object* v_e_4486_, size_t v_sz_4487_, size_t v_i_4488_, lean_object* v_bs_4489_){
_start:
{
uint8_t v___x_4490_; 
v___x_4490_ = lean_usize_dec_lt(v_i_4488_, v_sz_4487_);
if (v___x_4490_ == 0)
{
lean_dec(v_fvarId_4485_);
return v_bs_4489_;
}
else
{
lean_object* v_v_4491_; lean_object* v___x_4492_; lean_object* v_bs_x27_4493_; lean_object* v___y_4495_; 
v_v_4491_ = lean_array_uget(v_bs_4489_, v_i_4488_);
v___x_4492_ = lean_unsigned_to_nat(0u);
v_bs_x27_4493_ = lean_array_uset(v_bs_4489_, v_i_4488_, v___x_4492_);
if (!lean_is_scalar(v_v_4491_))
{
lean_object* v_val_4500_; lean_object* v___x_4502_; uint8_t v_isShared_4503_; uint8_t v_isSharedCheck_4508_; 
v_val_4500_ = lean_ctor_get(v_v_4491_, 0);
v_isSharedCheck_4508_ = !lean_is_exclusive(v_v_4491_);
if (v_isSharedCheck_4508_ == 0)
{
v___x_4502_ = v_v_4491_;
v_isShared_4503_ = v_isSharedCheck_4508_;
goto v_resetjp_4501_;
}
else
{
lean_inc(v_val_4500_);
lean_dec(v_v_4491_);
v___x_4502_ = lean_box(0);
v_isShared_4503_ = v_isSharedCheck_4508_;
goto v_resetjp_4501_;
}
v_resetjp_4501_:
{
lean_object* v___x_4504_; lean_object* v___x_4506_; 
lean_inc(v_fvarId_4485_);
v___x_4504_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4485_, v_e_4486_, v_val_4500_);
if (v_isShared_4503_ == 0)
{
lean_ctor_set(v___x_4502_, 0, v___x_4504_);
v___x_4506_ = v___x_4502_;
goto v_reusejp_4505_;
}
else
{
lean_object* v_reuseFailAlloc_4507_; 
v_reuseFailAlloc_4507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4507_, 0, v___x_4504_);
v___x_4506_ = v_reuseFailAlloc_4507_;
goto v_reusejp_4505_;
}
v_reusejp_4505_:
{
v___y_4495_ = v___x_4506_;
goto v___jp_4494_;
}
}
}
else
{
v___y_4495_ = v_v_4491_;
goto v___jp_4494_;
}
v___jp_4494_:
{
size_t v___x_4496_; size_t v___x_4497_; lean_object* v___x_4498_; lean_object* v___x_4499_; 
v___x_4496_ = ((size_t)1ULL);
v___x_4497_ = lean_usize_add(v_i_4488_, v___x_4496_);
v___x_4498_ = lean_array_uset(v_bs_x27_4493_, v_i_4488_, v___y_4495_);
v___x_4499_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4485_, v_e_4486_, v_sz_4487_, v___x_4497_, v___x_4498_);
return v___x_4499_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1___boxed(lean_object* v_fvarId_4509_, lean_object* v_e_4510_, lean_object* v_sz_4511_, lean_object* v_i_4512_, lean_object* v_bs_4513_){
_start:
{
size_t v_sz_boxed_4514_; size_t v_i_boxed_4515_; lean_object* v_res_4516_; 
v_sz_boxed_4514_ = lean_unbox_usize(v_sz_4511_);
lean_dec(v_sz_4511_);
v_i_boxed_4515_ = lean_unbox_usize(v_i_4512_);
lean_dec(v_i_4512_);
v_res_4516_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1(v_fvarId_4509_, v_e_4510_, v_sz_boxed_4514_, v_i_boxed_4515_, v_bs_4513_);
lean_dec_ref(v_e_4510_);
return v_res_4516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5(lean_object* v_fvarId_4517_, lean_object* v_e_4518_, size_t v_sz_4519_, size_t v_i_4520_, lean_object* v_bs_4521_){
_start:
{
uint8_t v___x_4522_; 
v___x_4522_ = lean_usize_dec_lt(v_i_4520_, v_sz_4519_);
if (v___x_4522_ == 0)
{
lean_dec(v_fvarId_4517_);
return v_bs_4521_;
}
else
{
lean_object* v_v_4523_; lean_object* v___x_4524_; lean_object* v_bs_x27_4525_; lean_object* v___x_4526_; size_t v___x_4527_; size_t v___x_4528_; lean_object* v___x_4529_; 
v_v_4523_ = lean_array_uget(v_bs_4521_, v_i_4520_);
v___x_4524_ = lean_unsigned_to_nat(0u);
v_bs_x27_4525_ = lean_array_uset(v_bs_4521_, v_i_4520_, v___x_4524_);
lean_inc(v_fvarId_4517_);
v___x_4526_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__4(v_fvarId_4517_, v_e_4518_, v_v_4523_);
v___x_4527_ = ((size_t)1ULL);
v___x_4528_ = lean_usize_add(v_i_4520_, v___x_4527_);
v___x_4529_ = lean_array_uset(v_bs_x27_4525_, v_i_4520_, v___x_4526_);
v_i_4520_ = v___x_4528_;
v_bs_4521_ = v___x_4529_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__4(lean_object* v_fvarId_4531_, lean_object* v_e_4532_, lean_object* v_x_4533_){
_start:
{
if (lean_ptr_tag(v_x_4533_) == 0)
{
lean_object* v_cs_4534_; lean_object* v___x_4536_; uint8_t v_isShared_4537_; uint8_t v_isSharedCheck_4544_; 
v_cs_4534_ = lean_ctor_get(v_x_4533_, 0);
v_isSharedCheck_4544_ = !lean_is_exclusive(v_x_4533_);
if (v_isSharedCheck_4544_ == 0)
{
v___x_4536_ = v_x_4533_;
v_isShared_4537_ = v_isSharedCheck_4544_;
goto v_resetjp_4535_;
}
else
{
lean_inc(v_cs_4534_);
lean_dec(v_x_4533_);
v___x_4536_ = lean_box(0);
v_isShared_4537_ = v_isSharedCheck_4544_;
goto v_resetjp_4535_;
}
v_resetjp_4535_:
{
size_t v_sz_4538_; size_t v___x_4539_; lean_object* v___x_4540_; lean_object* v___x_4542_; 
v_sz_4538_ = lean_array_size(v_cs_4534_);
v___x_4539_ = ((size_t)0ULL);
v___x_4540_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5(v_fvarId_4531_, v_e_4532_, v_sz_4538_, v___x_4539_, v_cs_4534_);
if (v_isShared_4537_ == 0)
{
lean_ctor_set(v___x_4536_, 0, v___x_4540_);
v___x_4542_ = v___x_4536_;
goto v_reusejp_4541_;
}
else
{
lean_object* v_reuseFailAlloc_4543_; 
v_reuseFailAlloc_4543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4543_, 0, v___x_4540_);
v___x_4542_ = v_reuseFailAlloc_4543_;
goto v_reusejp_4541_;
}
v_reusejp_4541_:
{
return v___x_4542_;
}
}
}
else
{
lean_object* v_vs_4545_; lean_object* v___x_4547_; uint8_t v_isShared_4548_; uint8_t v_isSharedCheck_4555_; 
v_vs_4545_ = lean_ctor_get(v_x_4533_, 0);
v_isSharedCheck_4555_ = !lean_is_exclusive(v_x_4533_);
if (v_isSharedCheck_4555_ == 0)
{
v___x_4547_ = v_x_4533_;
v_isShared_4548_ = v_isSharedCheck_4555_;
goto v_resetjp_4546_;
}
else
{
lean_inc(v_vs_4545_);
lean_dec(v_x_4533_);
v___x_4547_ = lean_box(0);
v_isShared_4548_ = v_isSharedCheck_4555_;
goto v_resetjp_4546_;
}
v_resetjp_4546_:
{
size_t v_sz_4549_; size_t v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4553_; 
v_sz_4549_ = lean_array_size(v_vs_4545_);
v___x_4550_ = ((size_t)0ULL);
v___x_4551_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4531_, v_e_4532_, v_sz_4549_, v___x_4550_, v_vs_4545_);
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 0, v___x_4551_);
v___x_4553_ = v___x_4547_;
goto v_reusejp_4552_;
}
else
{
lean_object* v_reuseFailAlloc_4554_; 
v_reuseFailAlloc_4554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4554_, 0, v___x_4551_);
v___x_4553_ = v_reuseFailAlloc_4554_;
goto v_reusejp_4552_;
}
v_reusejp_4552_:
{
return v___x_4553_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__4___boxed(lean_object* v_fvarId_4556_, lean_object* v_e_4557_, lean_object* v_x_4558_){
_start:
{
lean_object* v_res_4559_; 
v_res_4559_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__4(v_fvarId_4556_, v_e_4557_, v_x_4558_);
lean_dec_ref(v_e_4557_);
return v_res_4559_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5___boxed(lean_object* v_fvarId_4560_, lean_object* v_e_4561_, lean_object* v_sz_4562_, lean_object* v_i_4563_, lean_object* v_bs_4564_){
_start:
{
size_t v_sz_boxed_4565_; size_t v_i_boxed_4566_; lean_object* v_res_4567_; 
v_sz_boxed_4565_ = lean_unbox_usize(v_sz_4562_);
lean_dec(v_sz_4562_);
v_i_boxed_4566_ = lean_unbox_usize(v_i_4563_);
lean_dec(v_i_4563_);
v_res_4567_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5(v_fvarId_4560_, v_e_4561_, v_sz_boxed_4565_, v_i_boxed_4566_, v_bs_4564_);
lean_dec_ref(v_e_4561_);
return v_res_4567_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2(lean_object* v_fvarId_4568_, lean_object* v_e_4569_, lean_object* v_x_4570_){
_start:
{
if (lean_ptr_tag(v_x_4570_) == 0)
{
lean_object* v_cs_4571_; lean_object* v___x_4573_; uint8_t v_isShared_4574_; uint8_t v_isSharedCheck_4581_; 
v_cs_4571_ = lean_ctor_get(v_x_4570_, 0);
v_isSharedCheck_4581_ = !lean_is_exclusive(v_x_4570_);
if (v_isSharedCheck_4581_ == 0)
{
v___x_4573_ = v_x_4570_;
v_isShared_4574_ = v_isSharedCheck_4581_;
goto v_resetjp_4572_;
}
else
{
lean_inc(v_cs_4571_);
lean_dec(v_x_4570_);
v___x_4573_ = lean_box(0);
v_isShared_4574_ = v_isSharedCheck_4581_;
goto v_resetjp_4572_;
}
v_resetjp_4572_:
{
size_t v_sz_4575_; size_t v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4579_; 
v_sz_4575_ = lean_array_size(v_cs_4571_);
v___x_4576_ = ((size_t)0ULL);
v___x_4577_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5(v_fvarId_4568_, v_e_4569_, v_sz_4575_, v___x_4576_, v_cs_4571_);
if (v_isShared_4574_ == 0)
{
lean_ctor_set(v___x_4573_, 0, v___x_4577_);
v___x_4579_ = v___x_4573_;
goto v_reusejp_4578_;
}
else
{
lean_object* v_reuseFailAlloc_4580_; 
v_reuseFailAlloc_4580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4580_, 0, v___x_4577_);
v___x_4579_ = v_reuseFailAlloc_4580_;
goto v_reusejp_4578_;
}
v_reusejp_4578_:
{
return v___x_4579_;
}
}
}
else
{
lean_object* v_vs_4582_; lean_object* v___x_4584_; uint8_t v_isShared_4585_; uint8_t v_isSharedCheck_4592_; 
v_vs_4582_ = lean_ctor_get(v_x_4570_, 0);
v_isSharedCheck_4592_ = !lean_is_exclusive(v_x_4570_);
if (v_isSharedCheck_4592_ == 0)
{
v___x_4584_ = v_x_4570_;
v_isShared_4585_ = v_isSharedCheck_4592_;
goto v_resetjp_4583_;
}
else
{
lean_inc(v_vs_4582_);
lean_dec(v_x_4570_);
v___x_4584_ = lean_box(0);
v_isShared_4585_ = v_isSharedCheck_4592_;
goto v_resetjp_4583_;
}
v_resetjp_4583_:
{
size_t v_sz_4586_; size_t v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4590_; 
v_sz_4586_ = lean_array_size(v_vs_4582_);
v___x_4587_ = ((size_t)0ULL);
v___x_4588_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4568_, v_e_4569_, v_sz_4586_, v___x_4587_, v_vs_4582_);
if (v_isShared_4585_ == 0)
{
lean_ctor_set(v___x_4584_, 0, v___x_4588_);
v___x_4590_ = v___x_4584_;
goto v_reusejp_4589_;
}
else
{
lean_object* v_reuseFailAlloc_4591_; 
v_reuseFailAlloc_4591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4591_, 0, v___x_4588_);
v___x_4590_ = v_reuseFailAlloc_4591_;
goto v_reusejp_4589_;
}
v_reusejp_4589_:
{
return v___x_4590_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2___boxed(lean_object* v_fvarId_4593_, lean_object* v_e_4594_, lean_object* v_x_4595_){
_start:
{
lean_object* v_res_4596_; 
v_res_4596_ = l_Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2(v_fvarId_4593_, v_e_4594_, v_x_4595_);
lean_dec_ref(v_e_4594_);
return v_res_4596_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0(lean_object* v_f_4597_, lean_object* v_x_4598_){
_start:
{
lean_object* v___x_4599_; 
v___x_4599_ = lean_apply_1(v_f_4597_, v_x_4598_);
return v___x_4599_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg(lean_object* v_f_4600_, lean_object* v_as_4601_, lean_object* v_i_4602_, lean_object* v_acc_4603_){
_start:
{
lean_object* v___x_4604_; uint8_t v___x_4605_; 
v___x_4604_ = lean_array_get_size(v_as_4601_);
v___x_4605_ = lean_nat_dec_eq(v_i_4602_, v___x_4604_);
if (v___x_4605_ == 0)
{
lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v___x_4610_; 
v___x_4606_ = lean_array_fget_borrowed(v_as_4601_, v_i_4602_);
lean_inc(v_f_4600_);
lean_inc(v___x_4606_);
v___x_4607_ = lean_apply_1(v_f_4600_, v___x_4606_);
v___x_4608_ = lean_unsigned_to_nat(1u);
v___x_4609_ = lean_nat_add(v_i_4602_, v___x_4608_);
lean_dec(v_i_4602_);
v___x_4610_ = lean_array_push(v_acc_4603_, v___x_4607_);
v_i_4602_ = v___x_4609_;
v_acc_4603_ = v___x_4610_;
goto _start;
}
else
{
lean_dec(v_i_4602_);
lean_dec(v_f_4600_);
return v_acc_4603_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg___boxed(lean_object* v_f_4612_, lean_object* v_as_4613_, lean_object* v_i_4614_, lean_object* v_acc_4615_){
_start:
{
lean_object* v_res_4616_; 
v_res_4616_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg(v_f_4612_, v_as_4613_, v_i_4614_, v_acc_4615_);
lean_dec_ref(v_as_4613_);
return v_res_4616_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_f_4617_, lean_object* v_as_4618_){
_start:
{
lean_object* v___x_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; 
v___x_4619_ = lean_unsigned_to_nat(0u);
v___x_4620_ = lean_array_get_size(v_as_4618_);
v___x_4621_ = lean_mk_empty_array_with_capacity(v___x_4620_);
v___x_4622_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg(v_f_4617_, v_as_4618_, v___x_4619_, v___x_4621_);
return v___x_4622_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object* v_f_4623_, lean_object* v_as_4624_){
_start:
{
lean_object* v_res_4625_; 
v_res_4625_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg(v_f_4623_, v_as_4624_);
lean_dec_ref(v_as_4624_);
return v_res_4625_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_f_4626_, size_t v_sz_4627_, size_t v_i_4628_, lean_object* v_bs_4629_){
_start:
{
uint8_t v___x_4630_; 
v___x_4630_ = lean_usize_dec_lt(v_i_4628_, v_sz_4627_);
if (v___x_4630_ == 0)
{
lean_dec(v_f_4626_);
return v_bs_4629_;
}
else
{
lean_object* v_v_4631_; lean_object* v___x_4632_; lean_object* v_bs_x27_4633_; lean_object* v___y_4635_; 
v_v_4631_ = lean_array_uget(v_bs_4629_, v_i_4628_);
v___x_4632_ = lean_unsigned_to_nat(0u);
v_bs_x27_4633_ = lean_array_uset(v_bs_4629_, v_i_4628_, v___x_4632_);
switch(lean_obj_tag(v_v_4631_))
{
case 0:
{
lean_object* v_key_4640_; lean_object* v_val_4641_; lean_object* v___x_4643_; uint8_t v_isShared_4644_; uint8_t v_isSharedCheck_4649_; 
v_key_4640_ = lean_ctor_get(v_v_4631_, 0);
v_val_4641_ = lean_ctor_get(v_v_4631_, 1);
v_isSharedCheck_4649_ = !lean_is_exclusive(v_v_4631_);
if (v_isSharedCheck_4649_ == 0)
{
v___x_4643_ = v_v_4631_;
v_isShared_4644_ = v_isSharedCheck_4649_;
goto v_resetjp_4642_;
}
else
{
lean_inc(v_val_4641_);
lean_inc(v_key_4640_);
lean_dec(v_v_4631_);
v___x_4643_ = lean_box(0);
v_isShared_4644_ = v_isSharedCheck_4649_;
goto v_resetjp_4642_;
}
v_resetjp_4642_:
{
lean_object* v___x_4645_; lean_object* v___x_4647_; 
lean_inc(v_f_4626_);
v___x_4645_ = lean_apply_1(v_f_4626_, v_val_4641_);
if (v_isShared_4644_ == 0)
{
lean_ctor_set(v___x_4643_, 1, v___x_4645_);
v___x_4647_ = v___x_4643_;
goto v_reusejp_4646_;
}
else
{
lean_object* v_reuseFailAlloc_4648_; 
v_reuseFailAlloc_4648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4648_, 0, v_key_4640_);
lean_ctor_set(v_reuseFailAlloc_4648_, 1, v___x_4645_);
v___x_4647_ = v_reuseFailAlloc_4648_;
goto v_reusejp_4646_;
}
v_reusejp_4646_:
{
v___y_4635_ = v___x_4647_;
goto v___jp_4634_;
}
}
}
case 1:
{
lean_object* v_node_4650_; lean_object* v___x_4652_; uint8_t v_isShared_4653_; uint8_t v_isSharedCheck_4658_; 
v_node_4650_ = lean_ctor_get(v_v_4631_, 0);
v_isSharedCheck_4658_ = !lean_is_exclusive(v_v_4631_);
if (v_isSharedCheck_4658_ == 0)
{
v___x_4652_ = v_v_4631_;
v_isShared_4653_ = v_isSharedCheck_4658_;
goto v_resetjp_4651_;
}
else
{
lean_inc(v_node_4650_);
lean_dec(v_v_4631_);
v___x_4652_ = lean_box(0);
v_isShared_4653_ = v_isSharedCheck_4658_;
goto v_resetjp_4651_;
}
v_resetjp_4651_:
{
lean_object* v___x_4654_; lean_object* v___x_4656_; 
lean_inc(v_f_4626_);
v___x_4654_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4626_, v_node_4650_);
if (v_isShared_4653_ == 0)
{
lean_ctor_set(v___x_4652_, 0, v___x_4654_);
v___x_4656_ = v___x_4652_;
goto v_reusejp_4655_;
}
else
{
lean_object* v_reuseFailAlloc_4657_; 
v_reuseFailAlloc_4657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4657_, 0, v___x_4654_);
v___x_4656_ = v_reuseFailAlloc_4657_;
goto v_reusejp_4655_;
}
v_reusejp_4655_:
{
v___y_4635_ = v___x_4656_;
goto v___jp_4634_;
}
}
}
case 2:
{
lean_object* v___x_4659_; 
v___x_4659_ = lean_box(2);
v___y_4635_ = v___x_4659_;
goto v___jp_4634_;
}
default: LEAN_UNREACHABLE();
}
v___jp_4634_:
{
size_t v___x_4636_; size_t v___x_4637_; lean_object* v___x_4638_; 
v___x_4636_ = ((size_t)1ULL);
v___x_4637_ = lean_usize_add(v_i_4628_, v___x_4636_);
v___x_4638_ = lean_array_uset(v_bs_x27_4633_, v_i_4628_, v___y_4635_);
v_i_4628_ = v___x_4637_;
v_bs_4629_ = v___x_4638_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(lean_object* v_f_4660_, lean_object* v_n_4661_){
_start:
{
if (lean_ptr_tag(v_n_4661_) == 0)
{
lean_object* v_es_4662_; lean_object* v___x_4664_; uint8_t v_isShared_4665_; uint8_t v_isSharedCheck_4672_; 
v_es_4662_ = lean_ctor_get(v_n_4661_, 0);
v_isSharedCheck_4672_ = !lean_is_exclusive(v_n_4661_);
if (v_isSharedCheck_4672_ == 0)
{
v___x_4664_ = v_n_4661_;
v_isShared_4665_ = v_isSharedCheck_4672_;
goto v_resetjp_4663_;
}
else
{
lean_inc(v_es_4662_);
lean_dec(v_n_4661_);
v___x_4664_ = lean_box(0);
v_isShared_4665_ = v_isSharedCheck_4672_;
goto v_resetjp_4663_;
}
v_resetjp_4663_:
{
size_t v_sz_4666_; size_t v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4670_; 
v_sz_4666_ = lean_array_size(v_es_4662_);
v___x_4667_ = ((size_t)0ULL);
v___x_4668_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4660_, v_sz_4666_, v___x_4667_, v_es_4662_);
if (v_isShared_4665_ == 0)
{
lean_ctor_set(v___x_4664_, 0, v___x_4668_);
v___x_4670_ = v___x_4664_;
goto v_reusejp_4669_;
}
else
{
lean_object* v_reuseFailAlloc_4671_; 
v_reuseFailAlloc_4671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4671_, 0, v___x_4668_);
v___x_4670_ = v_reuseFailAlloc_4671_;
goto v_reusejp_4669_;
}
v_reusejp_4669_:
{
return v___x_4670_;
}
}
}
else
{
lean_object* v_ks_4673_; lean_object* v_vs_4674_; lean_object* v___x_4676_; uint8_t v_isShared_4677_; uint8_t v_isSharedCheck_4682_; 
v_ks_4673_ = lean_ctor_get(v_n_4661_, 0);
v_vs_4674_ = lean_ctor_get(v_n_4661_, 1);
v_isSharedCheck_4682_ = !lean_is_exclusive(v_n_4661_);
if (v_isSharedCheck_4682_ == 0)
{
v___x_4676_ = v_n_4661_;
v_isShared_4677_ = v_isSharedCheck_4682_;
goto v_resetjp_4675_;
}
else
{
lean_inc(v_vs_4674_);
lean_inc(v_ks_4673_);
lean_dec(v_n_4661_);
v___x_4676_ = lean_box(0);
v_isShared_4677_ = v_isSharedCheck_4682_;
goto v_resetjp_4675_;
}
v_resetjp_4675_:
{
lean_object* v_val_4678_; lean_object* v___x_4680_; 
v_val_4678_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg(v_f_4660_, v_vs_4674_);
lean_dec_ref(v_vs_4674_);
if (v_isShared_4677_ == 0)
{
lean_ctor_set(v___x_4676_, 1, v_val_4678_);
v___x_4680_ = v___x_4676_;
goto v_reusejp_4679_;
}
else
{
lean_object* v_reuseFailAlloc_4681_; 
v_reuseFailAlloc_4681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4681_, 0, v_ks_4673_);
lean_ctor_set(v_reuseFailAlloc_4681_, 1, v_val_4678_);
v___x_4680_ = v_reuseFailAlloc_4681_;
goto v_reusejp_4679_;
}
v_reusejp_4679_:
{
return v___x_4680_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_f_4683_, lean_object* v_sz_4684_, lean_object* v_i_4685_, lean_object* v_bs_4686_){
_start:
{
size_t v_sz_boxed_4687_; size_t v_i_boxed_4688_; lean_object* v_res_4689_; 
v_sz_boxed_4687_ = lean_unbox_usize(v_sz_4684_);
lean_dec(v_sz_4684_);
v_i_boxed_4688_ = lean_unbox_usize(v_i_4685_);
lean_dec(v_i_4685_);
v_res_4689_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4683_, v_sz_boxed_4687_, v_i_boxed_4688_, v_bs_4686_);
return v_res_4689_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(lean_object* v_pm_4690_, lean_object* v_f_4691_){
_start:
{
lean_object* v___f_4692_; lean_object* v___x_4693_; 
v___f_4692_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4692_, 0, v_f_4691_);
v___x_4693_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v___f_4692_, v_pm_4690_);
return v___x_4693_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId(lean_object* v_fvarId_4698_, lean_object* v_e_4699_, lean_object* v_lctx_4700_){
_start:
{
lean_object* v_lctx_4701_; lean_object* v_fvarIdToDecl_4702_; lean_object* v_decls_4703_; lean_object* v_auxDeclToFullName_4704_; lean_object* v___x_4706_; uint8_t v_isShared_4707_; uint8_t v_isSharedCheck_4734_; 
v_lctx_4701_ = l_Lean_LocalContext_erase(v_lctx_4700_, v_fvarId_4698_);
v_fvarIdToDecl_4702_ = lean_ctor_get(v_lctx_4701_, 0);
v_decls_4703_ = lean_ctor_get(v_lctx_4701_, 1);
v_auxDeclToFullName_4704_ = lean_ctor_get(v_lctx_4701_, 2);
v_isSharedCheck_4734_ = !lean_is_exclusive(v_lctx_4701_);
if (v_isSharedCheck_4734_ == 0)
{
v___x_4706_ = v_lctx_4701_;
v_isShared_4707_ = v_isSharedCheck_4734_;
goto v_resetjp_4705_;
}
else
{
lean_inc(v_auxDeclToFullName_4704_);
lean_inc(v_decls_4703_);
lean_inc(v_fvarIdToDecl_4702_);
lean_dec(v_lctx_4701_);
v___x_4706_ = lean_box(0);
v_isShared_4707_ = v_isSharedCheck_4734_;
goto v_resetjp_4705_;
}
v_resetjp_4705_:
{
lean_object* v___f_4708_; lean_object* v___x_4709_; lean_object* v___y_4711_; uint8_t v___x_4730_; 
lean_inc_ref(v_e_4699_);
lean_inc(v_fvarId_4698_);
v___f_4708_ = lean_alloc_closure((void*)(l_Lean_LocalContext_replaceFVarId___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4708_, 0, v_fvarId_4698_);
lean_closure_set(v___f_4708_, 1, v_e_4699_);
v___x_4709_ = l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(v_fvarIdToDecl_4702_, v___f_4708_);
v___x_4730_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_decls_4703_);
if (v___x_4730_ == 0)
{
lean_object* v_root_4731_; lean_object* v___x_4732_; 
v_root_4731_ = lean_ctor_get(v_decls_4703_, 0);
lean_inc_ref(v_root_4731_);
lean_inc(v_fvarId_4698_);
v___x_4732_ = l_Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2(v_fvarId_4698_, v_e_4699_, v_root_4731_);
v___y_4711_ = v___x_4732_;
goto v___jp_4710_;
}
else
{
lean_object* v___x_4733_; 
v___x_4733_ = ((lean_object*)(l_Lean_LocalContext_replaceFVarId___closed__1));
v___y_4711_ = v___x_4733_;
goto v___jp_4710_;
}
v___jp_4710_:
{
lean_object* v_tail_4712_; lean_object* v_size_4713_; size_t v_shift_4714_; lean_object* v_tailOff_4715_; lean_object* v___x_4717_; uint8_t v_isShared_4718_; uint8_t v_isSharedCheck_4728_; 
v_tail_4712_ = lean_ctor_get(v_decls_4703_, 1);
v_size_4713_ = lean_ctor_get(v_decls_4703_, 2);
v_shift_4714_ = lean_ctor_get_usize(v_decls_4703_, 4);
v_tailOff_4715_ = lean_ctor_get(v_decls_4703_, 3);
v_isSharedCheck_4728_ = !lean_is_exclusive(v_decls_4703_);
if (v_isSharedCheck_4728_ == 0)
{
lean_object* v_unused_4729_; 
v_unused_4729_ = lean_ctor_get(v_decls_4703_, 0);
lean_dec(v_unused_4729_);
v___x_4717_ = v_decls_4703_;
v_isShared_4718_ = v_isSharedCheck_4728_;
goto v_resetjp_4716_;
}
else
{
lean_inc(v_tailOff_4715_);
lean_inc(v_size_4713_);
lean_inc(v_tail_4712_);
lean_dec(v_decls_4703_);
v___x_4717_ = lean_box(0);
v_isShared_4718_ = v_isSharedCheck_4728_;
goto v_resetjp_4716_;
}
v_resetjp_4716_:
{
size_t v_sz_4719_; size_t v___x_4720_; lean_object* v___x_4721_; lean_object* v___x_4723_; 
v_sz_4719_ = lean_array_size(v_tail_4712_);
v___x_4720_ = ((size_t)0ULL);
v___x_4721_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1(v_fvarId_4698_, v_e_4699_, v_sz_4719_, v___x_4720_, v_tail_4712_);
lean_dec_ref(v_e_4699_);
if (v_isShared_4718_ == 0)
{
lean_ctor_set(v___x_4717_, 1, v___x_4721_);
lean_ctor_set(v___x_4717_, 0, v___y_4711_);
v___x_4723_ = v___x_4717_;
goto v_reusejp_4722_;
}
else
{
lean_object* v_reuseFailAlloc_4727_; 
v_reuseFailAlloc_4727_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_4727_, 0, v___y_4711_);
lean_ctor_set(v_reuseFailAlloc_4727_, 1, v___x_4721_);
lean_ctor_set(v_reuseFailAlloc_4727_, 2, v_size_4713_);
lean_ctor_set(v_reuseFailAlloc_4727_, 3, v_tailOff_4715_);
lean_ctor_set_usize(v_reuseFailAlloc_4727_, 4, v_shift_4714_);
v___x_4723_ = v_reuseFailAlloc_4727_;
goto v_reusejp_4722_;
}
v_reusejp_4722_:
{
lean_object* v___x_4725_; 
if (v_isShared_4707_ == 0)
{
lean_ctor_set(v___x_4706_, 1, v___x_4723_);
lean_ctor_set(v___x_4706_, 0, v___x_4709_);
v___x_4725_ = v___x_4706_;
goto v_reusejp_4724_;
}
else
{
lean_object* v_reuseFailAlloc_4726_; 
v_reuseFailAlloc_4726_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4726_, 0, v___x_4709_);
lean_ctor_set(v_reuseFailAlloc_4726_, 1, v___x_4723_);
lean_ctor_set(v_reuseFailAlloc_4726_, 2, v_auxDeclToFullName_4704_);
v___x_4725_ = v_reuseFailAlloc_4726_;
goto v_reusejp_4724_;
}
v_reusejp_4724_:
{
return v___x_4725_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0(lean_object* v_00_u03b2_4735_, lean_object* v_00_u03c3_4736_, lean_object* v_pm_4737_, lean_object* v_f_4738_){
_start:
{
lean_object* v___x_4739_; 
v___x_4739_ = l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(v_pm_4737_, v_f_4738_);
return v___x_4739_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0___redArg(lean_object* v_pm_4740_, lean_object* v_f_4741_){
_start:
{
lean_object* v___x_4742_; 
v___x_4742_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4741_, v_pm_4740_);
return v___x_4742_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0(lean_object* v_00_u03b2_4743_, lean_object* v_00_u03c3_4744_, lean_object* v_pm_4745_, lean_object* v_f_4746_){
_start:
{
lean_object* v___x_4747_; 
v___x_4747_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4746_, v_pm_4745_);
return v___x_4747_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4748_, lean_object* v_00_u03b2_4749_, lean_object* v_00_u03c3_4750_, lean_object* v_f_4751_, lean_object* v_n_4752_){
_start:
{
lean_object* v___x_4753_; 
v___x_4753_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4751_, v_n_4752_);
return v___x_4753_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_4754_, lean_object* v_00_u03b2_4755_, lean_object* v_00_u03c3_4756_, lean_object* v_f_4757_, size_t v_sz_4758_, size_t v_i_4759_, lean_object* v_bs_4760_){
_start:
{
lean_object* v___x_4761_; 
v___x_4761_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4757_, v_sz_4758_, v_i_4759_, v_bs_4760_);
return v___x_4761_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_4762_, lean_object* v_00_u03b2_4763_, lean_object* v_00_u03c3_4764_, lean_object* v_f_4765_, lean_object* v_sz_4766_, lean_object* v_i_4767_, lean_object* v_bs_4768_){
_start:
{
size_t v_sz_boxed_4769_; size_t v_i_boxed_4770_; lean_object* v_res_4771_; 
v_sz_boxed_4769_ = lean_unbox_usize(v_sz_4766_);
lean_dec(v_sz_4766_);
v_i_boxed_4770_ = lean_unbox_usize(v_i_4767_);
lean_dec(v_i_4767_);
v_res_4771_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(v_00_u03b1_4762_, v_00_u03b2_4763_, v_00_u03c3_4764_, v_f_4765_, v_sz_boxed_4769_, v_i_boxed_4770_, v_bs_4768_);
return v_res_4771_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b1_4772_, lean_object* v_00_u03b2_4773_, lean_object* v_f_4774_, lean_object* v_as_4775_){
_start:
{
lean_object* v___x_4776_; 
v___x_4776_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg(v_f_4774_, v_as_4775_);
return v___x_4776_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03b1_4777_, lean_object* v_00_u03b2_4778_, lean_object* v_f_4779_, lean_object* v_as_4780_){
_start:
{
lean_object* v_res_4781_; 
v_res_4781_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5(v_00_u03b1_4777_, v_00_u03b2_4778_, v_f_4779_, v_as_4780_);
lean_dec_ref(v_as_4780_);
return v_res_4781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9(lean_object* v_00_u03b1_4782_, lean_object* v_00_u03b2_4783_, lean_object* v_f_4784_, lean_object* v_as_4785_, lean_object* v_i_4786_, lean_object* v_acc_4787_, lean_object* v_hle_4788_){
_start:
{
lean_object* v___x_4789_; 
v___x_4789_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg(v_f_4784_, v_as_4785_, v_i_4786_, v_acc_4787_);
return v___x_4789_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___boxed(lean_object* v_00_u03b1_4790_, lean_object* v_00_u03b2_4791_, lean_object* v_f_4792_, lean_object* v_as_4793_, lean_object* v_i_4794_, lean_object* v_acc_4795_, lean_object* v_hle_4796_){
_start:
{
lean_object* v_res_4797_; 
v_res_4797_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9(v_00_u03b1_4790_, v_00_u03b2_4791_, v_f_4792_, v_as_4793_, v_i_4794_, v_acc_4795_, v_hle_4796_);
lean_dec_ref(v_as_4793_);
return v_res_4797_;
}
}
lean_object* runtime_initialize_Init_Data_Nat_Control(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_PersistentArray(uint8_t builtin);
lean_object* runtime_initialize_Lean_Expr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_LocalContext(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Nat_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_PersistentArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedLocalDeclKind_default = _init_l_Lean_instInhabitedLocalDeclKind_default();
l_Lean_instInhabitedLocalDeclKind = _init_l_Lean_instInhabitedLocalDeclKind();
l_Lean_instInhabitedLocalDecl_default = _init_l_Lean_instInhabitedLocalDecl_default();
lean_mark_persistent(l_Lean_instInhabitedLocalDecl_default);
l_Lean_instInhabitedLocalDecl = _init_l_Lean_instInhabitedLocalDecl();
lean_mark_persistent(l_Lean_instInhabitedLocalDecl);
l_Lean_instInhabitedLocalContext_default = _init_l_Lean_instInhabitedLocalContext_default();
lean_mark_persistent(l_Lean_instInhabitedLocalContext_default);
l_Lean_instInhabitedLocalContext = _init_l_Lean_instInhabitedLocalContext();
lean_mark_persistent(l_Lean_instInhabitedLocalContext);
l_Lean_LocalContext_empty = _init_l_Lean_LocalContext_empty();
lean_mark_persistent(l_Lean_LocalContext_empty);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_LocalContext(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Nat_Control(uint8_t builtin);
lean_object* initialize_Lean_Data_PersistentArray(uint8_t builtin);
lean_object* initialize_Lean_Expr(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_LocalContext(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Nat_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_PersistentArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_LocalContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_LocalContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_LocalContext(builtin);
}
#ifdef __cplusplus
}
#endif
