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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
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
lean_object* v_k_1389_; lean_object* v_v_1390_; lean_object* v_l_1391_; lean_object* v_r_1392_; lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_2046_; 
v_k_1389_ = lean_ctor_get(v_t_1388_, 1);
v_v_1390_ = lean_ctor_get(v_t_1388_, 2);
v_l_1391_ = lean_ctor_get(v_t_1388_, 3);
v_r_1392_ = lean_ctor_get(v_t_1388_, 4);
v_isSharedCheck_2046_ = !lean_is_exclusive(v_t_1388_);
if (v_isSharedCheck_2046_ == 0)
{
lean_object* v_unused_2047_; 
v_unused_2047_ = lean_ctor_get(v_t_1388_, 0);
lean_dec(v_unused_2047_);
v___x_1394_ = v_t_1388_;
v_isShared_1395_ = v_isSharedCheck_2046_;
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
v_isShared_1395_ = v_isSharedCheck_2046_;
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
lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1476_; 
lean_inc(v_r_1404_);
lean_inc(v_v_1402_);
lean_inc(v_k_1401_);
lean_inc(v_size_1400_);
v_isSharedCheck_1476_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1476_ == 0)
{
lean_object* v_unused_1477_; lean_object* v_unused_1478_; lean_object* v_unused_1479_; lean_object* v_unused_1480_; lean_object* v_unused_1481_; 
v_unused_1477_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1477_);
v_unused_1478_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1478_);
v_unused_1479_ = lean_ctor_get(v_r_1392_, 2);
lean_dec(v_unused_1479_);
v_unused_1480_ = lean_ctor_get(v_r_1392_, 1);
lean_dec(v_unused_1480_);
v_unused_1481_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1481_);
v___x_1414_ = v_r_1392_;
v_isShared_1415_ = v_isSharedCheck_1476_;
goto v_resetjp_1413_;
}
else
{
lean_dec(v_r_1392_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1476_;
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
lean_del_object(v___x_1394_);
v___x_1458_ = lean_nat_add(v___x_1398_, v_size_1399_);
v___x_1459_ = lean_nat_add(v___x_1458_, v_size_1400_);
lean_dec(v_size_1400_);
v___x_1460_ = lean_nat_add(v___x_1458_, v_size_1416_);
lean_dec(v___x_1458_);
lean_inc_ref(v_impl_1397_);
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
lean_object* v_reuseFailAlloc_1475_; 
v_reuseFailAlloc_1475_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1475_, 0, v___x_1460_);
lean_ctor_set(v_reuseFailAlloc_1475_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1475_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1475_, 3, v_impl_1397_);
lean_ctor_set(v_reuseFailAlloc_1475_, 4, v_l_1403_);
v___x_1462_ = v_reuseFailAlloc_1475_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1469_; 
v_isSharedCheck_1469_ = !lean_is_exclusive(v_impl_1397_);
if (v_isSharedCheck_1469_ == 0)
{
lean_object* v_unused_1470_; lean_object* v_unused_1471_; lean_object* v_unused_1472_; lean_object* v_unused_1473_; lean_object* v_unused_1474_; 
v_unused_1470_ = lean_ctor_get(v_impl_1397_, 4);
lean_dec(v_unused_1470_);
v_unused_1471_ = lean_ctor_get(v_impl_1397_, 3);
lean_dec(v_unused_1471_);
v_unused_1472_ = lean_ctor_get(v_impl_1397_, 2);
lean_dec(v_unused_1472_);
v_unused_1473_ = lean_ctor_get(v_impl_1397_, 1);
lean_dec(v_unused_1473_);
v_unused_1474_ = lean_ctor_get(v_impl_1397_, 0);
lean_dec(v_unused_1474_);
v___x_1464_ = v_impl_1397_;
v_isShared_1465_ = v_isSharedCheck_1469_;
goto v_resetjp_1463_;
}
else
{
lean_dec(v_impl_1397_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1469_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
lean_object* v___x_1467_; 
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 4, v_r_1404_);
lean_ctor_set(v___x_1464_, 3, v___x_1462_);
lean_ctor_set(v___x_1464_, 2, v_v_1402_);
lean_ctor_set(v___x_1464_, 1, v_k_1401_);
lean_ctor_set(v___x_1464_, 0, v___x_1459_);
v___x_1467_ = v___x_1464_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1468_; 
v_reuseFailAlloc_1468_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1468_, 0, v___x_1459_);
lean_ctor_set(v_reuseFailAlloc_1468_, 1, v_k_1401_);
lean_ctor_set(v_reuseFailAlloc_1468_, 2, v_v_1402_);
lean_ctor_set(v_reuseFailAlloc_1468_, 3, v___x_1462_);
lean_ctor_set(v_reuseFailAlloc_1468_, 4, v_r_1404_);
v___x_1467_ = v_reuseFailAlloc_1468_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
return v___x_1467_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1482_; lean_object* v___x_1483_; lean_object* v___x_1485_; 
v_size_1482_ = lean_ctor_get(v_impl_1397_, 0);
v___x_1483_ = lean_nat_add(v___x_1398_, v_size_1482_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 3, v_impl_1397_);
lean_ctor_set(v___x_1394_, 0, v___x_1483_);
v___x_1485_ = v___x_1394_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v___x_1483_);
lean_ctor_set(v_reuseFailAlloc_1486_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1486_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1486_, 3, v_impl_1397_);
lean_ctor_set(v_reuseFailAlloc_1486_, 4, v_r_1392_);
v___x_1485_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
return v___x_1485_;
}
}
}
else
{
if (!lean_is_scalar(v_r_1392_))
{
lean_object* v_l_1487_; 
v_l_1487_ = lean_ctor_get(v_r_1392_, 3);
lean_inc(v_l_1487_);
if (!lean_is_scalar(v_l_1487_))
{
lean_object* v_r_1488_; 
v_r_1488_ = lean_ctor_get(v_r_1392_, 4);
lean_inc(v_r_1488_);
if (!lean_is_scalar(v_r_1488_))
{
lean_object* v_size_1489_; lean_object* v_k_1490_; lean_object* v_v_1491_; lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1504_; 
v_size_1489_ = lean_ctor_get(v_r_1392_, 0);
v_k_1490_ = lean_ctor_get(v_r_1392_, 1);
v_v_1491_ = lean_ctor_get(v_r_1392_, 2);
v_isSharedCheck_1504_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1504_ == 0)
{
lean_object* v_unused_1505_; lean_object* v_unused_1506_; 
v_unused_1505_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1505_);
v_unused_1506_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1506_);
v___x_1493_ = v_r_1392_;
v_isShared_1494_ = v_isSharedCheck_1504_;
goto v_resetjp_1492_;
}
else
{
lean_inc(v_v_1491_);
lean_inc(v_k_1490_);
lean_inc(v_size_1489_);
lean_dec(v_r_1392_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1504_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v_size_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1499_; 
v_size_1495_ = lean_ctor_get(v_l_1487_, 0);
v___x_1496_ = lean_nat_add(v___x_1398_, v_size_1489_);
lean_dec(v_size_1489_);
v___x_1497_ = lean_nat_add(v___x_1398_, v_size_1495_);
if (v_isShared_1494_ == 0)
{
lean_ctor_set(v___x_1493_, 4, v_l_1487_);
lean_ctor_set(v___x_1493_, 3, v_impl_1397_);
lean_ctor_set(v___x_1493_, 2, v_v_1390_);
lean_ctor_set(v___x_1493_, 1, v_k_1389_);
lean_ctor_set(v___x_1493_, 0, v___x_1497_);
v___x_1499_ = v___x_1493_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v___x_1497_);
lean_ctor_set(v_reuseFailAlloc_1503_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1503_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1503_, 3, v_impl_1397_);
lean_ctor_set(v_reuseFailAlloc_1503_, 4, v_l_1487_);
v___x_1499_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
lean_object* v___x_1501_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_r_1488_);
lean_ctor_set(v___x_1394_, 3, v___x_1499_);
lean_ctor_set(v___x_1394_, 2, v_v_1491_);
lean_ctor_set(v___x_1394_, 1, v_k_1490_);
lean_ctor_set(v___x_1394_, 0, v___x_1496_);
v___x_1501_ = v___x_1394_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v___x_1496_);
lean_ctor_set(v_reuseFailAlloc_1502_, 1, v_k_1490_);
lean_ctor_set(v_reuseFailAlloc_1502_, 2, v_v_1491_);
lean_ctor_set(v_reuseFailAlloc_1502_, 3, v___x_1499_);
lean_ctor_set(v_reuseFailAlloc_1502_, 4, v_r_1488_);
v___x_1501_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
return v___x_1501_;
}
}
}
}
else
{
lean_object* v_k_1507_; lean_object* v_v_1508_; lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1531_; 
v_k_1507_ = lean_ctor_get(v_r_1392_, 1);
v_v_1508_ = lean_ctor_get(v_r_1392_, 2);
v_isSharedCheck_1531_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1531_ == 0)
{
lean_object* v_unused_1532_; lean_object* v_unused_1533_; lean_object* v_unused_1534_; 
v_unused_1532_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1532_);
v_unused_1533_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1533_);
v_unused_1534_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1534_);
v___x_1510_ = v_r_1392_;
v_isShared_1511_ = v_isSharedCheck_1531_;
goto v_resetjp_1509_;
}
else
{
lean_inc(v_v_1508_);
lean_inc(v_k_1507_);
lean_dec(v_r_1392_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1531_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
lean_object* v_k_1512_; lean_object* v_v_1513_; lean_object* v___x_1515_; uint8_t v_isShared_1516_; uint8_t v_isSharedCheck_1527_; 
v_k_1512_ = lean_ctor_get(v_l_1487_, 1);
v_v_1513_ = lean_ctor_get(v_l_1487_, 2);
v_isSharedCheck_1527_ = !lean_is_exclusive(v_l_1487_);
if (v_isSharedCheck_1527_ == 0)
{
lean_object* v_unused_1528_; lean_object* v_unused_1529_; lean_object* v_unused_1530_; 
v_unused_1528_ = lean_ctor_get(v_l_1487_, 4);
lean_dec(v_unused_1528_);
v_unused_1529_ = lean_ctor_get(v_l_1487_, 3);
lean_dec(v_unused_1529_);
v_unused_1530_ = lean_ctor_get(v_l_1487_, 0);
lean_dec(v_unused_1530_);
v___x_1515_ = v_l_1487_;
v_isShared_1516_ = v_isSharedCheck_1527_;
goto v_resetjp_1514_;
}
else
{
lean_inc(v_v_1513_);
lean_inc(v_k_1512_);
lean_dec(v_l_1487_);
v___x_1515_ = lean_box(0);
v_isShared_1516_ = v_isSharedCheck_1527_;
goto v_resetjp_1514_;
}
v_resetjp_1514_:
{
lean_object* v___x_1517_; lean_object* v___x_1519_; 
v___x_1517_ = lean_unsigned_to_nat(3u);
if (v_isShared_1516_ == 0)
{
lean_ctor_set(v___x_1515_, 4, v_r_1488_);
lean_ctor_set(v___x_1515_, 3, v_r_1488_);
lean_ctor_set(v___x_1515_, 2, v_v_1390_);
lean_ctor_set(v___x_1515_, 1, v_k_1389_);
lean_ctor_set(v___x_1515_, 0, v___x_1398_);
v___x_1519_ = v___x_1515_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1526_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1526_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1526_, 3, v_r_1488_);
lean_ctor_set(v_reuseFailAlloc_1526_, 4, v_r_1488_);
v___x_1519_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
lean_object* v___x_1521_; 
if (v_isShared_1511_ == 0)
{
lean_ctor_set(v___x_1510_, 3, v_r_1488_);
lean_ctor_set(v___x_1510_, 0, v___x_1398_);
v___x_1521_ = v___x_1510_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1525_; 
v_reuseFailAlloc_1525_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1525_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1525_, 1, v_k_1507_);
lean_ctor_set(v_reuseFailAlloc_1525_, 2, v_v_1508_);
lean_ctor_set(v_reuseFailAlloc_1525_, 3, v_r_1488_);
lean_ctor_set(v_reuseFailAlloc_1525_, 4, v_r_1488_);
v___x_1521_ = v_reuseFailAlloc_1525_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
lean_object* v___x_1523_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1521_);
lean_ctor_set(v___x_1394_, 3, v___x_1519_);
lean_ctor_set(v___x_1394_, 2, v_v_1513_);
lean_ctor_set(v___x_1394_, 1, v_k_1512_);
lean_ctor_set(v___x_1394_, 0, v___x_1517_);
v___x_1523_ = v___x_1394_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v___x_1517_);
lean_ctor_set(v_reuseFailAlloc_1524_, 1, v_k_1512_);
lean_ctor_set(v_reuseFailAlloc_1524_, 2, v_v_1513_);
lean_ctor_set(v_reuseFailAlloc_1524_, 3, v___x_1519_);
lean_ctor_set(v_reuseFailAlloc_1524_, 4, v___x_1521_);
v___x_1523_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
return v___x_1523_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1535_; 
v_r_1535_ = lean_ctor_get(v_r_1392_, 4);
lean_inc(v_r_1535_);
if (!lean_is_scalar(v_r_1535_))
{
lean_object* v_k_1536_; lean_object* v_v_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1548_; 
v_k_1536_ = lean_ctor_get(v_r_1392_, 1);
v_v_1537_ = lean_ctor_get(v_r_1392_, 2);
v_isSharedCheck_1548_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1548_ == 0)
{
lean_object* v_unused_1549_; lean_object* v_unused_1550_; lean_object* v_unused_1551_; 
v_unused_1549_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1549_);
v_unused_1550_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1550_);
v_unused_1551_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1551_);
v___x_1539_ = v_r_1392_;
v_isShared_1540_ = v_isSharedCheck_1548_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_v_1537_);
lean_inc(v_k_1536_);
lean_dec(v_r_1392_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1548_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v___x_1541_; lean_object* v___x_1543_; 
v___x_1541_ = lean_unsigned_to_nat(3u);
if (v_isShared_1540_ == 0)
{
lean_ctor_set(v___x_1539_, 4, v_l_1487_);
lean_ctor_set(v___x_1539_, 2, v_v_1390_);
lean_ctor_set(v___x_1539_, 1, v_k_1389_);
lean_ctor_set(v___x_1539_, 0, v___x_1398_);
v___x_1543_ = v___x_1539_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1547_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1547_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1547_, 3, v_l_1487_);
lean_ctor_set(v_reuseFailAlloc_1547_, 4, v_l_1487_);
v___x_1543_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
lean_object* v___x_1545_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_r_1535_);
lean_ctor_set(v___x_1394_, 3, v___x_1543_);
lean_ctor_set(v___x_1394_, 2, v_v_1537_);
lean_ctor_set(v___x_1394_, 1, v_k_1536_);
lean_ctor_set(v___x_1394_, 0, v___x_1541_);
v___x_1545_ = v___x_1394_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1546_; 
v_reuseFailAlloc_1546_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1546_, 0, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1546_, 1, v_k_1536_);
lean_ctor_set(v_reuseFailAlloc_1546_, 2, v_v_1537_);
lean_ctor_set(v_reuseFailAlloc_1546_, 3, v___x_1543_);
lean_ctor_set(v_reuseFailAlloc_1546_, 4, v_r_1535_);
v___x_1545_ = v_reuseFailAlloc_1546_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
return v___x_1545_;
}
}
}
}
else
{
lean_object* v_size_1552_; lean_object* v_k_1553_; lean_object* v_v_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1565_; 
v_size_1552_ = lean_ctor_get(v_r_1392_, 0);
v_k_1553_ = lean_ctor_get(v_r_1392_, 1);
v_v_1554_ = lean_ctor_get(v_r_1392_, 2);
v_isSharedCheck_1565_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1565_ == 0)
{
lean_object* v_unused_1566_; lean_object* v_unused_1567_; 
v_unused_1566_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1566_);
v_unused_1567_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1567_);
v___x_1556_ = v_r_1392_;
v_isShared_1557_ = v_isSharedCheck_1565_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_v_1554_);
lean_inc(v_k_1553_);
lean_inc(v_size_1552_);
lean_dec(v_r_1392_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1565_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v___x_1559_; 
if (v_isShared_1557_ == 0)
{
lean_ctor_set(v___x_1556_, 3, v_r_1535_);
v___x_1559_ = v___x_1556_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v_size_1552_);
lean_ctor_set(v_reuseFailAlloc_1564_, 1, v_k_1553_);
lean_ctor_set(v_reuseFailAlloc_1564_, 2, v_v_1554_);
lean_ctor_set(v_reuseFailAlloc_1564_, 3, v_r_1535_);
lean_ctor_set(v_reuseFailAlloc_1564_, 4, v_r_1535_);
v___x_1559_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
lean_object* v___x_1560_; lean_object* v___x_1562_; 
v___x_1560_ = lean_unsigned_to_nat(2u);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1559_);
lean_ctor_set(v___x_1394_, 3, v_r_1535_);
lean_ctor_set(v___x_1394_, 0, v___x_1560_);
v___x_1562_ = v___x_1394_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v___x_1560_);
lean_ctor_set(v_reuseFailAlloc_1563_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1563_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1563_, 3, v_r_1535_);
lean_ctor_set(v_reuseFailAlloc_1563_, 4, v___x_1559_);
v___x_1562_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
return v___x_1562_;
}
}
}
}
}
}
else
{
lean_object* v___x_1569_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 3, v_r_1392_);
lean_ctor_set(v___x_1394_, 0, v___x_1398_);
v___x_1569_ = v___x_1394_;
goto v_reusejp_1568_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1570_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1570_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1570_, 3, v_r_1392_);
lean_ctor_set(v_reuseFailAlloc_1570_, 4, v_r_1392_);
v___x_1569_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1568_;
}
v_reusejp_1568_:
{
return v___x_1569_;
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
lean_object* v_size_1571_; lean_object* v_k_1572_; lean_object* v_v_1573_; lean_object* v_l_1574_; lean_object* v_r_1575_; lean_object* v_size_1576_; lean_object* v_k_1577_; lean_object* v_v_1578_; lean_object* v_l_1579_; lean_object* v_r_1580_; lean_object* v___x_1581_; uint8_t v___x_1582_; 
v_size_1571_ = lean_ctor_get(v_l_1391_, 0);
v_k_1572_ = lean_ctor_get(v_l_1391_, 1);
v_v_1573_ = lean_ctor_get(v_l_1391_, 2);
v_l_1574_ = lean_ctor_get(v_l_1391_, 3);
v_r_1575_ = lean_ctor_get(v_l_1391_, 4);
lean_inc(v_r_1575_);
v_size_1576_ = lean_ctor_get(v_r_1392_, 0);
v_k_1577_ = lean_ctor_get(v_r_1392_, 1);
v_v_1578_ = lean_ctor_get(v_r_1392_, 2);
v_l_1579_ = lean_ctor_get(v_r_1392_, 3);
lean_inc(v_l_1579_);
v_r_1580_ = lean_ctor_get(v_r_1392_, 4);
v___x_1581_ = lean_unsigned_to_nat(1u);
v___x_1582_ = lean_nat_dec_lt(v_size_1571_, v_size_1576_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1584_; uint8_t v_isShared_1585_; uint8_t v_isSharedCheck_1718_; 
lean_inc(v_l_1574_);
lean_inc(v_v_1573_);
lean_inc(v_k_1572_);
v_isSharedCheck_1718_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1718_ == 0)
{
lean_object* v_unused_1719_; lean_object* v_unused_1720_; lean_object* v_unused_1721_; lean_object* v_unused_1722_; lean_object* v_unused_1723_; 
v_unused_1719_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1719_);
v_unused_1720_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1720_);
v_unused_1721_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1721_);
v_unused_1722_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1722_);
v_unused_1723_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1723_);
v___x_1584_ = v_l_1391_;
v_isShared_1585_ = v_isSharedCheck_1718_;
goto v_resetjp_1583_;
}
else
{
lean_dec(v_l_1391_);
v___x_1584_ = lean_box(0);
v_isShared_1585_ = v_isSharedCheck_1718_;
goto v_resetjp_1583_;
}
v_resetjp_1583_:
{
lean_object* v___x_1586_; lean_object* v_tree_1587_; 
v___x_1586_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1572_, v_v_1573_, v_l_1574_, v_r_1575_);
v_tree_1587_ = lean_ctor_get(v___x_1586_, 2);
if (!lean_is_scalar(v_tree_1587_))
{
lean_object* v_k_1588_; lean_object* v_v_1589_; lean_object* v_size_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; uint8_t v___x_1593_; 
lean_inc_ref(v_tree_1587_);
v_k_1588_ = lean_ctor_get(v___x_1586_, 0);
lean_inc(v_k_1588_);
v_v_1589_ = lean_ctor_get(v___x_1586_, 1);
lean_inc(v_v_1589_);
lean_dec_ref(v___x_1586_);
v_size_1590_ = lean_ctor_get(v_tree_1587_, 0);
v___x_1591_ = lean_unsigned_to_nat(3u);
v___x_1592_ = lean_nat_mul(v___x_1591_, v_size_1590_);
v___x_1593_ = lean_nat_dec_lt(v___x_1592_, v_size_1576_);
lean_dec(v___x_1592_);
if (v___x_1593_ == 0)
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1597_; 
lean_dec(v_l_1579_);
v___x_1594_ = lean_nat_add(v___x_1581_, v_size_1590_);
v___x_1595_ = lean_nat_add(v___x_1594_, v_size_1576_);
lean_dec(v___x_1594_);
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 4, v_r_1392_);
lean_ctor_set(v___x_1584_, 3, v_tree_1587_);
lean_ctor_set(v___x_1584_, 2, v_v_1589_);
lean_ctor_set(v___x_1584_, 1, v_k_1588_);
lean_ctor_set(v___x_1584_, 0, v___x_1595_);
v___x_1597_ = v___x_1584_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1595_);
lean_ctor_set(v_reuseFailAlloc_1598_, 1, v_k_1588_);
lean_ctor_set(v_reuseFailAlloc_1598_, 2, v_v_1589_);
lean_ctor_set(v_reuseFailAlloc_1598_, 3, v_tree_1587_);
lean_ctor_set(v_reuseFailAlloc_1598_, 4, v_r_1392_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
return v___x_1597_;
}
}
else
{
lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1653_; 
lean_inc(v_r_1580_);
lean_inc(v_v_1578_);
lean_inc(v_k_1577_);
lean_inc(v_size_1576_);
v_isSharedCheck_1653_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1653_ == 0)
{
lean_object* v_unused_1654_; lean_object* v_unused_1655_; lean_object* v_unused_1656_; lean_object* v_unused_1657_; lean_object* v_unused_1658_; 
v_unused_1654_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1654_);
v_unused_1655_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1655_);
v_unused_1656_ = lean_ctor_get(v_r_1392_, 2);
lean_dec(v_unused_1656_);
v_unused_1657_ = lean_ctor_get(v_r_1392_, 1);
lean_dec(v_unused_1657_);
v_unused_1658_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1658_);
v___x_1600_ = v_r_1392_;
v_isShared_1601_ = v_isSharedCheck_1653_;
goto v_resetjp_1599_;
}
else
{
lean_dec(v_r_1392_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1653_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
lean_object* v_size_1602_; lean_object* v_k_1603_; lean_object* v_v_1604_; lean_object* v_l_1605_; lean_object* v_r_1606_; lean_object* v_size_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; uint8_t v___x_1610_; 
v_size_1602_ = lean_ctor_get(v_l_1579_, 0);
v_k_1603_ = lean_ctor_get(v_l_1579_, 1);
v_v_1604_ = lean_ctor_get(v_l_1579_, 2);
v_l_1605_ = lean_ctor_get(v_l_1579_, 3);
v_r_1606_ = lean_ctor_get(v_l_1579_, 4);
v_size_1607_ = lean_ctor_get(v_r_1580_, 0);
v___x_1608_ = lean_unsigned_to_nat(2u);
v___x_1609_ = lean_nat_mul(v___x_1608_, v_size_1607_);
v___x_1610_ = lean_nat_dec_lt(v_size_1602_, v___x_1609_);
lean_dec(v___x_1609_);
if (v___x_1610_ == 0)
{
lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1638_; 
lean_inc(v_r_1606_);
lean_inc(v_l_1605_);
lean_inc(v_v_1604_);
lean_inc(v_k_1603_);
v_isSharedCheck_1638_ = !lean_is_exclusive(v_l_1579_);
if (v_isSharedCheck_1638_ == 0)
{
lean_object* v_unused_1639_; lean_object* v_unused_1640_; lean_object* v_unused_1641_; lean_object* v_unused_1642_; lean_object* v_unused_1643_; 
v_unused_1639_ = lean_ctor_get(v_l_1579_, 4);
lean_dec(v_unused_1639_);
v_unused_1640_ = lean_ctor_get(v_l_1579_, 3);
lean_dec(v_unused_1640_);
v_unused_1641_ = lean_ctor_get(v_l_1579_, 2);
lean_dec(v_unused_1641_);
v_unused_1642_ = lean_ctor_get(v_l_1579_, 1);
lean_dec(v_unused_1642_);
v_unused_1643_ = lean_ctor_get(v_l_1579_, 0);
lean_dec(v_unused_1643_);
v___x_1612_ = v_l_1579_;
v_isShared_1613_ = v_isSharedCheck_1638_;
goto v_resetjp_1611_;
}
else
{
lean_dec(v_l_1579_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1638_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___y_1617_; lean_object* v___y_1618_; lean_object* v___y_1619_; lean_object* v___y_1628_; 
v___x_1614_ = lean_nat_add(v___x_1581_, v_size_1590_);
v___x_1615_ = lean_nat_add(v___x_1614_, v_size_1576_);
lean_dec(v_size_1576_);
if (!lean_is_scalar(v_l_1605_))
{
lean_object* v_size_1636_; 
v_size_1636_ = lean_ctor_get(v_l_1605_, 0);
lean_inc(v_size_1636_);
v___y_1628_ = v_size_1636_;
goto v___jp_1627_;
}
else
{
lean_object* v___x_1637_; 
v___x_1637_ = lean_unsigned_to_nat(0u);
v___y_1628_ = v___x_1637_;
goto v___jp_1627_;
}
v___jp_1616_:
{
lean_object* v___x_1620_; lean_object* v___x_1622_; 
v___x_1620_ = lean_nat_add(v___y_1618_, v___y_1619_);
lean_dec(v___y_1619_);
lean_dec(v___y_1618_);
if (v_isShared_1613_ == 0)
{
lean_ctor_set(v___x_1612_, 4, v_r_1580_);
lean_ctor_set(v___x_1612_, 3, v_r_1606_);
lean_ctor_set(v___x_1612_, 2, v_v_1578_);
lean_ctor_set(v___x_1612_, 1, v_k_1577_);
lean_ctor_set(v___x_1612_, 0, v___x_1620_);
v___x_1622_ = v___x_1612_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v___x_1620_);
lean_ctor_set(v_reuseFailAlloc_1626_, 1, v_k_1577_);
lean_ctor_set(v_reuseFailAlloc_1626_, 2, v_v_1578_);
lean_ctor_set(v_reuseFailAlloc_1626_, 3, v_r_1606_);
lean_ctor_set(v_reuseFailAlloc_1626_, 4, v_r_1580_);
v___x_1622_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
lean_object* v___x_1624_; 
if (v_isShared_1601_ == 0)
{
lean_ctor_set(v___x_1600_, 4, v___x_1622_);
lean_ctor_set(v___x_1600_, 3, v___y_1617_);
lean_ctor_set(v___x_1600_, 2, v_v_1604_);
lean_ctor_set(v___x_1600_, 1, v_k_1603_);
lean_ctor_set(v___x_1600_, 0, v___x_1615_);
v___x_1624_ = v___x_1600_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v___x_1615_);
lean_ctor_set(v_reuseFailAlloc_1625_, 1, v_k_1603_);
lean_ctor_set(v_reuseFailAlloc_1625_, 2, v_v_1604_);
lean_ctor_set(v_reuseFailAlloc_1625_, 3, v___y_1617_);
lean_ctor_set(v_reuseFailAlloc_1625_, 4, v___x_1622_);
v___x_1624_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
return v___x_1624_;
}
}
}
v___jp_1627_:
{
lean_object* v___x_1629_; lean_object* v___x_1631_; 
v___x_1629_ = lean_nat_add(v___x_1614_, v___y_1628_);
lean_dec(v___y_1628_);
lean_dec(v___x_1614_);
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 4, v_l_1605_);
lean_ctor_set(v___x_1584_, 3, v_tree_1587_);
lean_ctor_set(v___x_1584_, 2, v_v_1589_);
lean_ctor_set(v___x_1584_, 1, v_k_1588_);
lean_ctor_set(v___x_1584_, 0, v___x_1629_);
v___x_1631_ = v___x_1584_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v___x_1629_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v_k_1588_);
lean_ctor_set(v_reuseFailAlloc_1635_, 2, v_v_1589_);
lean_ctor_set(v_reuseFailAlloc_1635_, 3, v_tree_1587_);
lean_ctor_set(v_reuseFailAlloc_1635_, 4, v_l_1605_);
v___x_1631_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
lean_object* v___x_1632_; 
v___x_1632_ = lean_nat_add(v___x_1581_, v_size_1607_);
if (!lean_is_scalar(v_r_1606_))
{
lean_object* v_size_1633_; 
v_size_1633_ = lean_ctor_get(v_r_1606_, 0);
lean_inc(v_size_1633_);
v___y_1617_ = v___x_1631_;
v___y_1618_ = v___x_1632_;
v___y_1619_ = v_size_1633_;
goto v___jp_1616_;
}
else
{
lean_object* v___x_1634_; 
v___x_1634_ = lean_unsigned_to_nat(0u);
v___y_1617_ = v___x_1631_;
v___y_1618_ = v___x_1632_;
v___y_1619_ = v___x_1634_;
goto v___jp_1616_;
}
}
}
}
}
else
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1648_; 
v___x_1644_ = lean_nat_add(v___x_1581_, v_size_1590_);
v___x_1645_ = lean_nat_add(v___x_1644_, v_size_1576_);
lean_dec(v_size_1576_);
v___x_1646_ = lean_nat_add(v___x_1644_, v_size_1602_);
lean_dec(v___x_1644_);
if (v_isShared_1601_ == 0)
{
lean_ctor_set(v___x_1600_, 4, v_l_1579_);
lean_ctor_set(v___x_1600_, 3, v_tree_1587_);
lean_ctor_set(v___x_1600_, 2, v_v_1589_);
lean_ctor_set(v___x_1600_, 1, v_k_1588_);
lean_ctor_set(v___x_1600_, 0, v___x_1646_);
v___x_1648_ = v___x_1600_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v___x_1646_);
lean_ctor_set(v_reuseFailAlloc_1652_, 1, v_k_1588_);
lean_ctor_set(v_reuseFailAlloc_1652_, 2, v_v_1589_);
lean_ctor_set(v_reuseFailAlloc_1652_, 3, v_tree_1587_);
lean_ctor_set(v_reuseFailAlloc_1652_, 4, v_l_1579_);
v___x_1648_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
lean_object* v___x_1650_; 
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 4, v_r_1580_);
lean_ctor_set(v___x_1584_, 3, v___x_1648_);
lean_ctor_set(v___x_1584_, 2, v_v_1578_);
lean_ctor_set(v___x_1584_, 1, v_k_1577_);
lean_ctor_set(v___x_1584_, 0, v___x_1645_);
v___x_1650_ = v___x_1584_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1651_; 
v_reuseFailAlloc_1651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1651_, 0, v___x_1645_);
lean_ctor_set(v_reuseFailAlloc_1651_, 1, v_k_1577_);
lean_ctor_set(v_reuseFailAlloc_1651_, 2, v_v_1578_);
lean_ctor_set(v_reuseFailAlloc_1651_, 3, v___x_1648_);
lean_ctor_set(v_reuseFailAlloc_1651_, 4, v_r_1580_);
v___x_1650_ = v_reuseFailAlloc_1651_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
return v___x_1650_;
}
}
}
}
}
}
else
{
lean_object* v___x_1660_; uint8_t v_isShared_1661_; uint8_t v_isSharedCheck_1712_; 
lean_inc(v_r_1580_);
lean_inc(v_v_1578_);
lean_inc(v_k_1577_);
lean_inc(v_size_1576_);
v_isSharedCheck_1712_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1712_ == 0)
{
lean_object* v_unused_1713_; lean_object* v_unused_1714_; lean_object* v_unused_1715_; lean_object* v_unused_1716_; lean_object* v_unused_1717_; 
v_unused_1713_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1713_);
v_unused_1714_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1714_);
v_unused_1715_ = lean_ctor_get(v_r_1392_, 2);
lean_dec(v_unused_1715_);
v_unused_1716_ = lean_ctor_get(v_r_1392_, 1);
lean_dec(v_unused_1716_);
v_unused_1717_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1717_);
v___x_1660_ = v_r_1392_;
v_isShared_1661_ = v_isSharedCheck_1712_;
goto v_resetjp_1659_;
}
else
{
lean_dec(v_r_1392_);
v___x_1660_ = lean_box(0);
v_isShared_1661_ = v_isSharedCheck_1712_;
goto v_resetjp_1659_;
}
v_resetjp_1659_:
{
if (!lean_is_scalar(v_l_1579_))
{
if (!lean_is_scalar(v_r_1580_))
{
lean_object* v_k_1662_; lean_object* v_v_1663_; lean_object* v_size_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1668_; 
lean_inc(v_tree_1587_);
v_k_1662_ = lean_ctor_get(v___x_1586_, 0);
lean_inc(v_k_1662_);
v_v_1663_ = lean_ctor_get(v___x_1586_, 1);
lean_inc(v_v_1663_);
lean_dec_ref(v___x_1586_);
v_size_1664_ = lean_ctor_get(v_l_1579_, 0);
v___x_1665_ = lean_nat_add(v___x_1581_, v_size_1576_);
lean_dec(v_size_1576_);
v___x_1666_ = lean_nat_add(v___x_1581_, v_size_1664_);
if (v_isShared_1661_ == 0)
{
lean_ctor_set(v___x_1660_, 4, v_l_1579_);
lean_ctor_set(v___x_1660_, 3, v_tree_1587_);
lean_ctor_set(v___x_1660_, 2, v_v_1663_);
lean_ctor_set(v___x_1660_, 1, v_k_1662_);
lean_ctor_set(v___x_1660_, 0, v___x_1666_);
v___x_1668_ = v___x_1660_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v___x_1666_);
lean_ctor_set(v_reuseFailAlloc_1672_, 1, v_k_1662_);
lean_ctor_set(v_reuseFailAlloc_1672_, 2, v_v_1663_);
lean_ctor_set(v_reuseFailAlloc_1672_, 3, v_tree_1587_);
lean_ctor_set(v_reuseFailAlloc_1672_, 4, v_l_1579_);
v___x_1668_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
lean_object* v___x_1670_; 
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 4, v_r_1580_);
lean_ctor_set(v___x_1584_, 3, v___x_1668_);
lean_ctor_set(v___x_1584_, 2, v_v_1578_);
lean_ctor_set(v___x_1584_, 1, v_k_1577_);
lean_ctor_set(v___x_1584_, 0, v___x_1665_);
v___x_1670_ = v___x_1584_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1665_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_k_1577_);
lean_ctor_set(v_reuseFailAlloc_1671_, 2, v_v_1578_);
lean_ctor_set(v_reuseFailAlloc_1671_, 3, v___x_1668_);
lean_ctor_set(v_reuseFailAlloc_1671_, 4, v_r_1580_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
else
{
lean_object* v_k_1673_; lean_object* v_v_1674_; lean_object* v_k_1675_; lean_object* v_v_1676_; lean_object* v___x_1678_; uint8_t v_isShared_1679_; uint8_t v_isSharedCheck_1690_; 
lean_dec(v_size_1576_);
v_k_1673_ = lean_ctor_get(v___x_1586_, 0);
lean_inc(v_k_1673_);
v_v_1674_ = lean_ctor_get(v___x_1586_, 1);
lean_inc(v_v_1674_);
lean_dec_ref(v___x_1586_);
v_k_1675_ = lean_ctor_get(v_l_1579_, 1);
v_v_1676_ = lean_ctor_get(v_l_1579_, 2);
v_isSharedCheck_1690_ = !lean_is_exclusive(v_l_1579_);
if (v_isSharedCheck_1690_ == 0)
{
lean_object* v_unused_1691_; lean_object* v_unused_1692_; lean_object* v_unused_1693_; 
v_unused_1691_ = lean_ctor_get(v_l_1579_, 4);
lean_dec(v_unused_1691_);
v_unused_1692_ = lean_ctor_get(v_l_1579_, 3);
lean_dec(v_unused_1692_);
v_unused_1693_ = lean_ctor_get(v_l_1579_, 0);
lean_dec(v_unused_1693_);
v___x_1678_ = v_l_1579_;
v_isShared_1679_ = v_isSharedCheck_1690_;
goto v_resetjp_1677_;
}
else
{
lean_inc(v_v_1676_);
lean_inc(v_k_1675_);
lean_dec(v_l_1579_);
v___x_1678_ = lean_box(0);
v_isShared_1679_ = v_isSharedCheck_1690_;
goto v_resetjp_1677_;
}
v_resetjp_1677_:
{
lean_object* v___x_1680_; lean_object* v___x_1682_; 
v___x_1680_ = lean_unsigned_to_nat(3u);
if (v_isShared_1679_ == 0)
{
lean_ctor_set(v___x_1678_, 4, v_r_1580_);
lean_ctor_set(v___x_1678_, 3, v_r_1580_);
lean_ctor_set(v___x_1678_, 2, v_v_1674_);
lean_ctor_set(v___x_1678_, 1, v_k_1673_);
lean_ctor_set(v___x_1678_, 0, v___x_1581_);
v___x_1682_ = v___x_1678_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1689_, 1, v_k_1673_);
lean_ctor_set(v_reuseFailAlloc_1689_, 2, v_v_1674_);
lean_ctor_set(v_reuseFailAlloc_1689_, 3, v_r_1580_);
lean_ctor_set(v_reuseFailAlloc_1689_, 4, v_r_1580_);
v___x_1682_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
lean_object* v___x_1684_; 
if (v_isShared_1661_ == 0)
{
lean_ctor_set(v___x_1660_, 3, v_r_1580_);
lean_ctor_set(v___x_1660_, 0, v___x_1581_);
v___x_1684_ = v___x_1660_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1688_, 1, v_k_1577_);
lean_ctor_set(v_reuseFailAlloc_1688_, 2, v_v_1578_);
lean_ctor_set(v_reuseFailAlloc_1688_, 3, v_r_1580_);
lean_ctor_set(v_reuseFailAlloc_1688_, 4, v_r_1580_);
v___x_1684_ = v_reuseFailAlloc_1688_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
lean_object* v___x_1686_; 
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 4, v___x_1684_);
lean_ctor_set(v___x_1584_, 3, v___x_1682_);
lean_ctor_set(v___x_1584_, 2, v_v_1676_);
lean_ctor_set(v___x_1584_, 1, v_k_1675_);
lean_ctor_set(v___x_1584_, 0, v___x_1680_);
v___x_1686_ = v___x_1584_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v___x_1680_);
lean_ctor_set(v_reuseFailAlloc_1687_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1687_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1687_, 3, v___x_1682_);
lean_ctor_set(v_reuseFailAlloc_1687_, 4, v___x_1684_);
v___x_1686_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
return v___x_1686_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1580_))
{
lean_object* v_k_1694_; lean_object* v_v_1695_; lean_object* v___x_1696_; lean_object* v___x_1698_; 
lean_dec(v_size_1576_);
v_k_1694_ = lean_ctor_get(v___x_1586_, 0);
lean_inc(v_k_1694_);
v_v_1695_ = lean_ctor_get(v___x_1586_, 1);
lean_inc(v_v_1695_);
lean_dec_ref(v___x_1586_);
v___x_1696_ = lean_unsigned_to_nat(3u);
if (v_isShared_1661_ == 0)
{
lean_ctor_set(v___x_1660_, 4, v_l_1579_);
lean_ctor_set(v___x_1660_, 2, v_v_1695_);
lean_ctor_set(v___x_1660_, 1, v_k_1694_);
lean_ctor_set(v___x_1660_, 0, v___x_1581_);
v___x_1698_ = v___x_1660_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_k_1694_);
lean_ctor_set(v_reuseFailAlloc_1702_, 2, v_v_1695_);
lean_ctor_set(v_reuseFailAlloc_1702_, 3, v_l_1579_);
lean_ctor_set(v_reuseFailAlloc_1702_, 4, v_l_1579_);
v___x_1698_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
lean_object* v___x_1700_; 
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 4, v_r_1580_);
lean_ctor_set(v___x_1584_, 3, v___x_1698_);
lean_ctor_set(v___x_1584_, 2, v_v_1578_);
lean_ctor_set(v___x_1584_, 1, v_k_1577_);
lean_ctor_set(v___x_1584_, 0, v___x_1696_);
v___x_1700_ = v___x_1584_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___x_1696_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_k_1577_);
lean_ctor_set(v_reuseFailAlloc_1701_, 2, v_v_1578_);
lean_ctor_set(v_reuseFailAlloc_1701_, 3, v___x_1698_);
lean_ctor_set(v_reuseFailAlloc_1701_, 4, v_r_1580_);
v___x_1700_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
return v___x_1700_;
}
}
}
else
{
lean_object* v_k_1703_; lean_object* v_v_1704_; lean_object* v___x_1706_; 
v_k_1703_ = lean_ctor_get(v___x_1586_, 0);
lean_inc(v_k_1703_);
v_v_1704_ = lean_ctor_get(v___x_1586_, 1);
lean_inc(v_v_1704_);
lean_dec_ref(v___x_1586_);
if (v_isShared_1661_ == 0)
{
lean_ctor_set(v___x_1660_, 3, v_r_1580_);
v___x_1706_ = v___x_1660_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_size_1576_);
lean_ctor_set(v_reuseFailAlloc_1711_, 1, v_k_1577_);
lean_ctor_set(v_reuseFailAlloc_1711_, 2, v_v_1578_);
lean_ctor_set(v_reuseFailAlloc_1711_, 3, v_r_1580_);
lean_ctor_set(v_reuseFailAlloc_1711_, 4, v_r_1580_);
v___x_1706_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
lean_object* v___x_1707_; lean_object* v___x_1709_; 
v___x_1707_ = lean_unsigned_to_nat(2u);
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 4, v___x_1706_);
lean_ctor_set(v___x_1584_, 3, v_r_1580_);
lean_ctor_set(v___x_1584_, 2, v_v_1704_);
lean_ctor_set(v___x_1584_, 1, v_k_1703_);
lean_ctor_set(v___x_1584_, 0, v___x_1707_);
v___x_1709_ = v___x_1584_;
goto v_reusejp_1708_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v___x_1707_);
lean_ctor_set(v_reuseFailAlloc_1710_, 1, v_k_1703_);
lean_ctor_set(v_reuseFailAlloc_1710_, 2, v_v_1704_);
lean_ctor_set(v_reuseFailAlloc_1710_, 3, v_r_1580_);
lean_ctor_set(v_reuseFailAlloc_1710_, 4, v___x_1706_);
v___x_1709_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1708_;
}
v_reusejp_1708_:
{
return v___x_1709_;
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
lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1876_; 
lean_inc(v_r_1580_);
lean_inc(v_v_1578_);
lean_inc(v_k_1577_);
v_isSharedCheck_1876_ = !lean_is_exclusive(v_r_1392_);
if (v_isSharedCheck_1876_ == 0)
{
lean_object* v_unused_1877_; lean_object* v_unused_1878_; lean_object* v_unused_1879_; lean_object* v_unused_1880_; lean_object* v_unused_1881_; 
v_unused_1877_ = lean_ctor_get(v_r_1392_, 4);
lean_dec(v_unused_1877_);
v_unused_1878_ = lean_ctor_get(v_r_1392_, 3);
lean_dec(v_unused_1878_);
v_unused_1879_ = lean_ctor_get(v_r_1392_, 2);
lean_dec(v_unused_1879_);
v_unused_1880_ = lean_ctor_get(v_r_1392_, 1);
lean_dec(v_unused_1880_);
v_unused_1881_ = lean_ctor_get(v_r_1392_, 0);
lean_dec(v_unused_1881_);
v___x_1725_ = v_r_1392_;
v_isShared_1726_ = v_isSharedCheck_1876_;
goto v_resetjp_1724_;
}
else
{
lean_dec(v_r_1392_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1876_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
lean_object* v___x_1727_; lean_object* v_tree_1728_; 
v___x_1727_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1577_, v_v_1578_, v_l_1579_, v_r_1580_);
v_tree_1728_ = lean_ctor_get(v___x_1727_, 2);
lean_inc(v_tree_1728_);
if (!lean_is_scalar(v_tree_1728_))
{
lean_object* v_k_1729_; lean_object* v_v_1730_; lean_object* v_size_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; uint8_t v___x_1734_; 
v_k_1729_ = lean_ctor_get(v___x_1727_, 0);
lean_inc(v_k_1729_);
v_v_1730_ = lean_ctor_get(v___x_1727_, 1);
lean_inc(v_v_1730_);
lean_dec_ref(v___x_1727_);
v_size_1731_ = lean_ctor_get(v_tree_1728_, 0);
v___x_1732_ = lean_unsigned_to_nat(3u);
v___x_1733_ = lean_nat_mul(v___x_1732_, v_size_1731_);
v___x_1734_ = lean_nat_dec_lt(v___x_1733_, v_size_1571_);
lean_dec(v___x_1733_);
if (v___x_1734_ == 0)
{
lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1738_; 
lean_dec(v_r_1575_);
v___x_1735_ = lean_nat_add(v___x_1581_, v_size_1571_);
v___x_1736_ = lean_nat_add(v___x_1735_, v_size_1731_);
lean_dec(v___x_1735_);
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 4, v_tree_1728_);
lean_ctor_set(v___x_1725_, 3, v_l_1391_);
lean_ctor_set(v___x_1725_, 2, v_v_1730_);
lean_ctor_set(v___x_1725_, 1, v_k_1729_);
lean_ctor_set(v___x_1725_, 0, v___x_1736_);
v___x_1738_ = v___x_1725_;
goto v_reusejp_1737_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v___x_1736_);
lean_ctor_set(v_reuseFailAlloc_1739_, 1, v_k_1729_);
lean_ctor_set(v_reuseFailAlloc_1739_, 2, v_v_1730_);
lean_ctor_set(v_reuseFailAlloc_1739_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1739_, 4, v_tree_1728_);
v___x_1738_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1737_;
}
v_reusejp_1737_:
{
return v___x_1738_;
}
}
else
{
lean_object* v___x_1741_; uint8_t v_isShared_1742_; uint8_t v_isSharedCheck_1805_; 
lean_inc(v_l_1574_);
lean_inc(v_v_1573_);
lean_inc(v_k_1572_);
lean_inc(v_size_1571_);
v_isSharedCheck_1805_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1805_ == 0)
{
lean_object* v_unused_1806_; lean_object* v_unused_1807_; lean_object* v_unused_1808_; lean_object* v_unused_1809_; lean_object* v_unused_1810_; 
v_unused_1806_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1806_);
v_unused_1807_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1807_);
v_unused_1808_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1808_);
v_unused_1809_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1809_);
v_unused_1810_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1810_);
v___x_1741_ = v_l_1391_;
v_isShared_1742_ = v_isSharedCheck_1805_;
goto v_resetjp_1740_;
}
else
{
lean_dec(v_l_1391_);
v___x_1741_ = lean_box(0);
v_isShared_1742_ = v_isSharedCheck_1805_;
goto v_resetjp_1740_;
}
v_resetjp_1740_:
{
lean_object* v_size_1743_; lean_object* v_size_1744_; lean_object* v_k_1745_; lean_object* v_v_1746_; lean_object* v_l_1747_; lean_object* v_r_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; uint8_t v___x_1751_; 
v_size_1743_ = lean_ctor_get(v_l_1574_, 0);
v_size_1744_ = lean_ctor_get(v_r_1575_, 0);
v_k_1745_ = lean_ctor_get(v_r_1575_, 1);
v_v_1746_ = lean_ctor_get(v_r_1575_, 2);
v_l_1747_ = lean_ctor_get(v_r_1575_, 3);
v_r_1748_ = lean_ctor_get(v_r_1575_, 4);
v___x_1749_ = lean_unsigned_to_nat(2u);
v___x_1750_ = lean_nat_mul(v___x_1749_, v_size_1743_);
v___x_1751_ = lean_nat_dec_lt(v_size_1744_, v___x_1750_);
lean_dec(v___x_1750_);
if (v___x_1751_ == 0)
{
lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1789_; 
lean_inc(v_r_1748_);
lean_inc(v_l_1747_);
lean_inc(v_v_1746_);
lean_inc(v_k_1745_);
lean_del_object(v___x_1741_);
v_isSharedCheck_1789_ = !lean_is_exclusive(v_r_1575_);
if (v_isSharedCheck_1789_ == 0)
{
lean_object* v_unused_1790_; lean_object* v_unused_1791_; lean_object* v_unused_1792_; lean_object* v_unused_1793_; lean_object* v_unused_1794_; 
v_unused_1790_ = lean_ctor_get(v_r_1575_, 4);
lean_dec(v_unused_1790_);
v_unused_1791_ = lean_ctor_get(v_r_1575_, 3);
lean_dec(v_unused_1791_);
v_unused_1792_ = lean_ctor_get(v_r_1575_, 2);
lean_dec(v_unused_1792_);
v_unused_1793_ = lean_ctor_get(v_r_1575_, 1);
lean_dec(v_unused_1793_);
v_unused_1794_ = lean_ctor_get(v_r_1575_, 0);
lean_dec(v_unused_1794_);
v___x_1753_ = v_r_1575_;
v_isShared_1754_ = v_isSharedCheck_1789_;
goto v_resetjp_1752_;
}
else
{
lean_dec(v_r_1575_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1789_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___y_1758_; lean_object* v___y_1759_; lean_object* v___y_1760_; lean_object* v___x_1777_; lean_object* v___y_1779_; 
v___x_1755_ = lean_nat_add(v___x_1581_, v_size_1571_);
lean_dec(v_size_1571_);
v___x_1756_ = lean_nat_add(v___x_1755_, v_size_1731_);
lean_dec(v___x_1755_);
v___x_1777_ = lean_nat_add(v___x_1581_, v_size_1743_);
if (!lean_is_scalar(v_l_1747_))
{
lean_object* v_size_1787_; 
v_size_1787_ = lean_ctor_get(v_l_1747_, 0);
lean_inc(v_size_1787_);
v___y_1779_ = v_size_1787_;
goto v___jp_1778_;
}
else
{
lean_object* v___x_1788_; 
v___x_1788_ = lean_unsigned_to_nat(0u);
v___y_1779_ = v___x_1788_;
goto v___jp_1778_;
}
v___jp_1757_:
{
lean_object* v___x_1761_; lean_object* v___x_1763_; 
v___x_1761_ = lean_nat_add(v___y_1758_, v___y_1760_);
lean_dec(v___y_1760_);
lean_dec(v___y_1758_);
lean_inc_ref(v_tree_1728_);
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 4, v_tree_1728_);
lean_ctor_set(v___x_1753_, 3, v_r_1748_);
lean_ctor_set(v___x_1753_, 2, v_v_1730_);
lean_ctor_set(v___x_1753_, 1, v_k_1729_);
lean_ctor_set(v___x_1753_, 0, v___x_1761_);
v___x_1763_ = v___x_1753_;
goto v_reusejp_1762_;
}
else
{
lean_object* v_reuseFailAlloc_1776_; 
v_reuseFailAlloc_1776_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1776_, 0, v___x_1761_);
lean_ctor_set(v_reuseFailAlloc_1776_, 1, v_k_1729_);
lean_ctor_set(v_reuseFailAlloc_1776_, 2, v_v_1730_);
lean_ctor_set(v_reuseFailAlloc_1776_, 3, v_r_1748_);
lean_ctor_set(v_reuseFailAlloc_1776_, 4, v_tree_1728_);
v___x_1763_ = v_reuseFailAlloc_1776_;
goto v_reusejp_1762_;
}
v_reusejp_1762_:
{
lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1770_; 
v_isSharedCheck_1770_ = !lean_is_exclusive(v_tree_1728_);
if (v_isSharedCheck_1770_ == 0)
{
lean_object* v_unused_1771_; lean_object* v_unused_1772_; lean_object* v_unused_1773_; lean_object* v_unused_1774_; lean_object* v_unused_1775_; 
v_unused_1771_ = lean_ctor_get(v_tree_1728_, 4);
lean_dec(v_unused_1771_);
v_unused_1772_ = lean_ctor_get(v_tree_1728_, 3);
lean_dec(v_unused_1772_);
v_unused_1773_ = lean_ctor_get(v_tree_1728_, 2);
lean_dec(v_unused_1773_);
v_unused_1774_ = lean_ctor_get(v_tree_1728_, 1);
lean_dec(v_unused_1774_);
v_unused_1775_ = lean_ctor_get(v_tree_1728_, 0);
lean_dec(v_unused_1775_);
v___x_1765_ = v_tree_1728_;
v_isShared_1766_ = v_isSharedCheck_1770_;
goto v_resetjp_1764_;
}
else
{
lean_dec(v_tree_1728_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1770_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v___x_1768_; 
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 4, v___x_1763_);
lean_ctor_set(v___x_1765_, 3, v___y_1759_);
lean_ctor_set(v___x_1765_, 2, v_v_1746_);
lean_ctor_set(v___x_1765_, 1, v_k_1745_);
lean_ctor_set(v___x_1765_, 0, v___x_1756_);
v___x_1768_ = v___x_1765_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v___x_1756_);
lean_ctor_set(v_reuseFailAlloc_1769_, 1, v_k_1745_);
lean_ctor_set(v_reuseFailAlloc_1769_, 2, v_v_1746_);
lean_ctor_set(v_reuseFailAlloc_1769_, 3, v___y_1759_);
lean_ctor_set(v_reuseFailAlloc_1769_, 4, v___x_1763_);
v___x_1768_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
return v___x_1768_;
}
}
}
}
v___jp_1778_:
{
lean_object* v___x_1780_; lean_object* v___x_1782_; 
v___x_1780_ = lean_nat_add(v___x_1777_, v___y_1779_);
lean_dec(v___y_1779_);
lean_dec(v___x_1777_);
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 4, v_l_1747_);
lean_ctor_set(v___x_1725_, 3, v_l_1574_);
lean_ctor_set(v___x_1725_, 2, v_v_1573_);
lean_ctor_set(v___x_1725_, 1, v_k_1572_);
lean_ctor_set(v___x_1725_, 0, v___x_1780_);
v___x_1782_ = v___x_1725_;
goto v_reusejp_1781_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v___x_1780_);
lean_ctor_set(v_reuseFailAlloc_1786_, 1, v_k_1572_);
lean_ctor_set(v_reuseFailAlloc_1786_, 2, v_v_1573_);
lean_ctor_set(v_reuseFailAlloc_1786_, 3, v_l_1574_);
lean_ctor_set(v_reuseFailAlloc_1786_, 4, v_l_1747_);
v___x_1782_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1781_;
}
v_reusejp_1781_:
{
lean_object* v___x_1783_; 
v___x_1783_ = lean_nat_add(v___x_1581_, v_size_1731_);
if (!lean_is_scalar(v_r_1748_))
{
lean_object* v_size_1784_; 
v_size_1784_ = lean_ctor_get(v_r_1748_, 0);
lean_inc(v_size_1784_);
v___y_1758_ = v___x_1783_;
v___y_1759_ = v___x_1782_;
v___y_1760_ = v_size_1784_;
goto v___jp_1757_;
}
else
{
lean_object* v___x_1785_; 
v___x_1785_ = lean_unsigned_to_nat(0u);
v___y_1758_ = v___x_1783_;
v___y_1759_ = v___x_1782_;
v___y_1760_ = v___x_1785_;
goto v___jp_1757_;
}
}
}
}
}
else
{
lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1800_; 
v___x_1795_ = lean_nat_add(v___x_1581_, v_size_1571_);
lean_dec(v_size_1571_);
v___x_1796_ = lean_nat_add(v___x_1795_, v_size_1731_);
lean_dec(v___x_1795_);
v___x_1797_ = lean_nat_add(v___x_1581_, v_size_1731_);
v___x_1798_ = lean_nat_add(v___x_1797_, v_size_1744_);
lean_dec(v___x_1797_);
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 4, v_tree_1728_);
lean_ctor_set(v___x_1725_, 3, v_r_1575_);
lean_ctor_set(v___x_1725_, 2, v_v_1730_);
lean_ctor_set(v___x_1725_, 1, v_k_1729_);
lean_ctor_set(v___x_1725_, 0, v___x_1798_);
v___x_1800_ = v___x_1725_;
goto v_reusejp_1799_;
}
else
{
lean_object* v_reuseFailAlloc_1804_; 
v_reuseFailAlloc_1804_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1804_, 0, v___x_1798_);
lean_ctor_set(v_reuseFailAlloc_1804_, 1, v_k_1729_);
lean_ctor_set(v_reuseFailAlloc_1804_, 2, v_v_1730_);
lean_ctor_set(v_reuseFailAlloc_1804_, 3, v_r_1575_);
lean_ctor_set(v_reuseFailAlloc_1804_, 4, v_tree_1728_);
v___x_1800_ = v_reuseFailAlloc_1804_;
goto v_reusejp_1799_;
}
v_reusejp_1799_:
{
lean_object* v___x_1802_; 
if (v_isShared_1742_ == 0)
{
lean_ctor_set(v___x_1741_, 4, v___x_1800_);
lean_ctor_set(v___x_1741_, 0, v___x_1796_);
v___x_1802_ = v___x_1741_;
goto v_reusejp_1801_;
}
else
{
lean_object* v_reuseFailAlloc_1803_; 
v_reuseFailAlloc_1803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1803_, 0, v___x_1796_);
lean_ctor_set(v_reuseFailAlloc_1803_, 1, v_k_1572_);
lean_ctor_set(v_reuseFailAlloc_1803_, 2, v_v_1573_);
lean_ctor_set(v_reuseFailAlloc_1803_, 3, v_l_1574_);
lean_ctor_set(v_reuseFailAlloc_1803_, 4, v___x_1800_);
v___x_1802_ = v_reuseFailAlloc_1803_;
goto v_reusejp_1801_;
}
v_reusejp_1801_:
{
return v___x_1802_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_1574_))
{
lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1834_; 
lean_inc_ref(v_l_1574_);
lean_inc(v_v_1573_);
lean_inc(v_k_1572_);
lean_inc(v_size_1571_);
v_isSharedCheck_1834_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1834_ == 0)
{
lean_object* v_unused_1835_; lean_object* v_unused_1836_; lean_object* v_unused_1837_; lean_object* v_unused_1838_; lean_object* v_unused_1839_; 
v_unused_1835_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1835_);
v_unused_1836_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1836_);
v_unused_1837_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1837_);
v_unused_1838_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1838_);
v_unused_1839_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1839_);
v___x_1812_ = v_l_1391_;
v_isShared_1813_ = v_isSharedCheck_1834_;
goto v_resetjp_1811_;
}
else
{
lean_dec(v_l_1391_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1834_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
if (!lean_is_scalar(v_r_1575_))
{
lean_object* v_k_1814_; lean_object* v_v_1815_; lean_object* v_size_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1820_; 
v_k_1814_ = lean_ctor_get(v___x_1727_, 0);
lean_inc(v_k_1814_);
v_v_1815_ = lean_ctor_get(v___x_1727_, 1);
lean_inc(v_v_1815_);
lean_dec_ref(v___x_1727_);
v_size_1816_ = lean_ctor_get(v_r_1575_, 0);
v___x_1817_ = lean_nat_add(v___x_1581_, v_size_1571_);
lean_dec(v_size_1571_);
v___x_1818_ = lean_nat_add(v___x_1581_, v_size_1816_);
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 4, v_tree_1728_);
lean_ctor_set(v___x_1725_, 3, v_r_1575_);
lean_ctor_set(v___x_1725_, 2, v_v_1815_);
lean_ctor_set(v___x_1725_, 1, v_k_1814_);
lean_ctor_set(v___x_1725_, 0, v___x_1818_);
v___x_1820_ = v___x_1725_;
goto v_reusejp_1819_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v___x_1818_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v_k_1814_);
lean_ctor_set(v_reuseFailAlloc_1824_, 2, v_v_1815_);
lean_ctor_set(v_reuseFailAlloc_1824_, 3, v_r_1575_);
lean_ctor_set(v_reuseFailAlloc_1824_, 4, v_tree_1728_);
v___x_1820_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1819_;
}
v_reusejp_1819_:
{
lean_object* v___x_1822_; 
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 4, v___x_1820_);
lean_ctor_set(v___x_1812_, 0, v___x_1817_);
v___x_1822_ = v___x_1812_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v___x_1817_);
lean_ctor_set(v_reuseFailAlloc_1823_, 1, v_k_1572_);
lean_ctor_set(v_reuseFailAlloc_1823_, 2, v_v_1573_);
lean_ctor_set(v_reuseFailAlloc_1823_, 3, v_l_1574_);
lean_ctor_set(v_reuseFailAlloc_1823_, 4, v___x_1820_);
v___x_1822_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
return v___x_1822_;
}
}
}
else
{
lean_object* v_k_1825_; lean_object* v_v_1826_; lean_object* v___x_1827_; lean_object* v___x_1829_; 
lean_dec(v_size_1571_);
v_k_1825_ = lean_ctor_get(v___x_1727_, 0);
lean_inc(v_k_1825_);
v_v_1826_ = lean_ctor_get(v___x_1727_, 1);
lean_inc(v_v_1826_);
lean_dec_ref(v___x_1727_);
v___x_1827_ = lean_unsigned_to_nat(3u);
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 4, v_r_1575_);
lean_ctor_set(v___x_1725_, 3, v_r_1575_);
lean_ctor_set(v___x_1725_, 2, v_v_1826_);
lean_ctor_set(v___x_1725_, 1, v_k_1825_);
lean_ctor_set(v___x_1725_, 0, v___x_1581_);
v___x_1829_ = v___x_1725_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1833_, 1, v_k_1825_);
lean_ctor_set(v_reuseFailAlloc_1833_, 2, v_v_1826_);
lean_ctor_set(v_reuseFailAlloc_1833_, 3, v_r_1575_);
lean_ctor_set(v_reuseFailAlloc_1833_, 4, v_r_1575_);
v___x_1829_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
lean_object* v___x_1831_; 
if (v_isShared_1813_ == 0)
{
lean_ctor_set(v___x_1812_, 4, v___x_1829_);
lean_ctor_set(v___x_1812_, 0, v___x_1827_);
v___x_1831_ = v___x_1812_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1832_; 
v_reuseFailAlloc_1832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1832_, 0, v___x_1827_);
lean_ctor_set(v_reuseFailAlloc_1832_, 1, v_k_1572_);
lean_ctor_set(v_reuseFailAlloc_1832_, 2, v_v_1573_);
lean_ctor_set(v_reuseFailAlloc_1832_, 3, v_l_1574_);
lean_ctor_set(v_reuseFailAlloc_1832_, 4, v___x_1829_);
v___x_1831_ = v_reuseFailAlloc_1832_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
return v___x_1831_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1575_))
{
lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1864_; 
lean_inc(v_l_1574_);
lean_inc(v_v_1573_);
lean_inc(v_k_1572_);
v_isSharedCheck_1864_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1864_ == 0)
{
lean_object* v_unused_1865_; lean_object* v_unused_1866_; lean_object* v_unused_1867_; lean_object* v_unused_1868_; lean_object* v_unused_1869_; 
v_unused_1865_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1865_);
v_unused_1866_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1866_);
v_unused_1867_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1867_);
v_unused_1868_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1868_);
v_unused_1869_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1869_);
v___x_1841_ = v_l_1391_;
v_isShared_1842_ = v_isSharedCheck_1864_;
goto v_resetjp_1840_;
}
else
{
lean_dec(v_l_1391_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1864_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v_k_1843_; lean_object* v_v_1844_; lean_object* v_k_1845_; lean_object* v_v_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1860_; 
v_k_1843_ = lean_ctor_get(v___x_1727_, 0);
lean_inc(v_k_1843_);
v_v_1844_ = lean_ctor_get(v___x_1727_, 1);
lean_inc(v_v_1844_);
lean_dec_ref(v___x_1727_);
v_k_1845_ = lean_ctor_get(v_r_1575_, 1);
v_v_1846_ = lean_ctor_get(v_r_1575_, 2);
v_isSharedCheck_1860_ = !lean_is_exclusive(v_r_1575_);
if (v_isSharedCheck_1860_ == 0)
{
lean_object* v_unused_1861_; lean_object* v_unused_1862_; lean_object* v_unused_1863_; 
v_unused_1861_ = lean_ctor_get(v_r_1575_, 4);
lean_dec(v_unused_1861_);
v_unused_1862_ = lean_ctor_get(v_r_1575_, 3);
lean_dec(v_unused_1862_);
v_unused_1863_ = lean_ctor_get(v_r_1575_, 0);
lean_dec(v_unused_1863_);
v___x_1848_ = v_r_1575_;
v_isShared_1849_ = v_isSharedCheck_1860_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_v_1846_);
lean_inc(v_k_1845_);
lean_dec(v_r_1575_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1860_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___x_1850_; lean_object* v___x_1852_; 
v___x_1850_ = lean_unsigned_to_nat(3u);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 4, v_l_1574_);
lean_ctor_set(v___x_1848_, 3, v_l_1574_);
lean_ctor_set(v___x_1848_, 2, v_v_1573_);
lean_ctor_set(v___x_1848_, 1, v_k_1572_);
lean_ctor_set(v___x_1848_, 0, v___x_1581_);
v___x_1852_ = v___x_1848_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1859_; 
v_reuseFailAlloc_1859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1859_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1859_, 1, v_k_1572_);
lean_ctor_set(v_reuseFailAlloc_1859_, 2, v_v_1573_);
lean_ctor_set(v_reuseFailAlloc_1859_, 3, v_l_1574_);
lean_ctor_set(v_reuseFailAlloc_1859_, 4, v_l_1574_);
v___x_1852_ = v_reuseFailAlloc_1859_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
lean_object* v___x_1854_; 
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 4, v_l_1574_);
lean_ctor_set(v___x_1725_, 3, v_l_1574_);
lean_ctor_set(v___x_1725_, 2, v_v_1844_);
lean_ctor_set(v___x_1725_, 1, v_k_1843_);
lean_ctor_set(v___x_1725_, 0, v___x_1581_);
v___x_1854_ = v___x_1725_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v___x_1581_);
lean_ctor_set(v_reuseFailAlloc_1858_, 1, v_k_1843_);
lean_ctor_set(v_reuseFailAlloc_1858_, 2, v_v_1844_);
lean_ctor_set(v_reuseFailAlloc_1858_, 3, v_l_1574_);
lean_ctor_set(v_reuseFailAlloc_1858_, 4, v_l_1574_);
v___x_1854_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
lean_object* v___x_1856_; 
if (v_isShared_1842_ == 0)
{
lean_ctor_set(v___x_1841_, 4, v___x_1854_);
lean_ctor_set(v___x_1841_, 3, v___x_1852_);
lean_ctor_set(v___x_1841_, 2, v_v_1846_);
lean_ctor_set(v___x_1841_, 1, v_k_1845_);
lean_ctor_set(v___x_1841_, 0, v___x_1850_);
v___x_1856_ = v___x_1841_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v___x_1850_);
lean_ctor_set(v_reuseFailAlloc_1857_, 1, v_k_1845_);
lean_ctor_set(v_reuseFailAlloc_1857_, 2, v_v_1846_);
lean_ctor_set(v_reuseFailAlloc_1857_, 3, v___x_1852_);
lean_ctor_set(v_reuseFailAlloc_1857_, 4, v___x_1854_);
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
else
{
lean_object* v_k_1870_; lean_object* v_v_1871_; lean_object* v___x_1872_; lean_object* v___x_1874_; 
v_k_1870_ = lean_ctor_get(v___x_1727_, 0);
lean_inc(v_k_1870_);
v_v_1871_ = lean_ctor_get(v___x_1727_, 1);
lean_inc(v_v_1871_);
lean_dec_ref(v___x_1727_);
v___x_1872_ = lean_unsigned_to_nat(2u);
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 4, v_r_1575_);
lean_ctor_set(v___x_1725_, 3, v_l_1391_);
lean_ctor_set(v___x_1725_, 2, v_v_1871_);
lean_ctor_set(v___x_1725_, 1, v_k_1870_);
lean_ctor_set(v___x_1725_, 0, v___x_1872_);
v___x_1874_ = v___x_1725_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1872_);
lean_ctor_set(v_reuseFailAlloc_1875_, 1, v_k_1870_);
lean_ctor_set(v_reuseFailAlloc_1875_, 2, v_v_1871_);
lean_ctor_set(v_reuseFailAlloc_1875_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1875_, 4, v_r_1575_);
v___x_1874_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
return v___x_1874_;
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
lean_object* v_impl_1882_; lean_object* v___x_1883_; 
v_impl_1882_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_1387_, v_r_1392_);
v___x_1883_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1882_))
{
if (!lean_is_scalar(v_l_1391_))
{
lean_object* v_size_1884_; lean_object* v_size_1885_; lean_object* v_k_1886_; lean_object* v_v_1887_; lean_object* v_l_1888_; lean_object* v_r_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; uint8_t v___x_1892_; 
v_size_1884_ = lean_ctor_get(v_impl_1882_, 0);
v_size_1885_ = lean_ctor_get(v_l_1391_, 0);
v_k_1886_ = lean_ctor_get(v_l_1391_, 1);
v_v_1887_ = lean_ctor_get(v_l_1391_, 2);
v_l_1888_ = lean_ctor_get(v_l_1391_, 3);
v_r_1889_ = lean_ctor_get(v_l_1391_, 4);
lean_inc(v_r_1889_);
v___x_1890_ = lean_unsigned_to_nat(3u);
v___x_1891_ = lean_nat_mul(v___x_1890_, v_size_1884_);
v___x_1892_ = lean_nat_dec_lt(v___x_1891_, v_size_1885_);
lean_dec(v___x_1891_);
if (v___x_1892_ == 0)
{
lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1896_; 
lean_dec(v_r_1889_);
v___x_1893_ = lean_nat_add(v___x_1883_, v_size_1885_);
v___x_1894_ = lean_nat_add(v___x_1893_, v_size_1884_);
lean_dec(v___x_1893_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_impl_1882_);
lean_ctor_set(v___x_1394_, 0, v___x_1894_);
v___x_1896_ = v___x_1394_;
goto v_reusejp_1895_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v___x_1894_);
lean_ctor_set(v_reuseFailAlloc_1897_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1897_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1897_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1897_, 4, v_impl_1882_);
v___x_1896_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1895_;
}
v_reusejp_1895_:
{
return v___x_1896_;
}
}
else
{
lean_object* v___x_1899_; uint8_t v_isShared_1900_; uint8_t v_isSharedCheck_1963_; 
lean_inc(v_l_1888_);
lean_inc(v_v_1887_);
lean_inc(v_k_1886_);
lean_inc(v_size_1885_);
v_isSharedCheck_1963_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1963_ == 0)
{
lean_object* v_unused_1964_; lean_object* v_unused_1965_; lean_object* v_unused_1966_; lean_object* v_unused_1967_; lean_object* v_unused_1968_; 
v_unused_1964_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1964_);
v_unused_1965_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1965_);
v_unused_1966_ = lean_ctor_get(v_l_1391_, 2);
lean_dec(v_unused_1966_);
v_unused_1967_ = lean_ctor_get(v_l_1391_, 1);
lean_dec(v_unused_1967_);
v_unused_1968_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_1968_);
v___x_1899_ = v_l_1391_;
v_isShared_1900_ = v_isSharedCheck_1963_;
goto v_resetjp_1898_;
}
else
{
lean_dec(v_l_1391_);
v___x_1899_ = lean_box(0);
v_isShared_1900_ = v_isSharedCheck_1963_;
goto v_resetjp_1898_;
}
v_resetjp_1898_:
{
lean_object* v_size_1901_; lean_object* v_size_1902_; lean_object* v_k_1903_; lean_object* v_v_1904_; lean_object* v_l_1905_; lean_object* v_r_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; uint8_t v___x_1909_; 
v_size_1901_ = lean_ctor_get(v_l_1888_, 0);
v_size_1902_ = lean_ctor_get(v_r_1889_, 0);
v_k_1903_ = lean_ctor_get(v_r_1889_, 1);
v_v_1904_ = lean_ctor_get(v_r_1889_, 2);
v_l_1905_ = lean_ctor_get(v_r_1889_, 3);
v_r_1906_ = lean_ctor_get(v_r_1889_, 4);
v___x_1907_ = lean_unsigned_to_nat(2u);
v___x_1908_ = lean_nat_mul(v___x_1907_, v_size_1901_);
v___x_1909_ = lean_nat_dec_lt(v_size_1902_, v___x_1908_);
lean_dec(v___x_1908_);
if (v___x_1909_ == 0)
{
lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1938_; 
lean_inc(v_r_1906_);
lean_inc(v_l_1905_);
lean_inc(v_v_1904_);
lean_inc(v_k_1903_);
v_isSharedCheck_1938_ = !lean_is_exclusive(v_r_1889_);
if (v_isSharedCheck_1938_ == 0)
{
lean_object* v_unused_1939_; lean_object* v_unused_1940_; lean_object* v_unused_1941_; lean_object* v_unused_1942_; lean_object* v_unused_1943_; 
v_unused_1939_ = lean_ctor_get(v_r_1889_, 4);
lean_dec(v_unused_1939_);
v_unused_1940_ = lean_ctor_get(v_r_1889_, 3);
lean_dec(v_unused_1940_);
v_unused_1941_ = lean_ctor_get(v_r_1889_, 2);
lean_dec(v_unused_1941_);
v_unused_1942_ = lean_ctor_get(v_r_1889_, 1);
lean_dec(v_unused_1942_);
v_unused_1943_ = lean_ctor_get(v_r_1889_, 0);
lean_dec(v_unused_1943_);
v___x_1911_ = v_r_1889_;
v_isShared_1912_ = v_isSharedCheck_1938_;
goto v_resetjp_1910_;
}
else
{
lean_dec(v_r_1889_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1938_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___y_1916_; lean_object* v___y_1917_; lean_object* v___y_1918_; lean_object* v___x_1926_; lean_object* v___y_1928_; 
v___x_1913_ = lean_nat_add(v___x_1883_, v_size_1885_);
lean_dec(v_size_1885_);
v___x_1914_ = lean_nat_add(v___x_1913_, v_size_1884_);
lean_dec(v___x_1913_);
v___x_1926_ = lean_nat_add(v___x_1883_, v_size_1901_);
if (!lean_is_scalar(v_l_1905_))
{
lean_object* v_size_1936_; 
v_size_1936_ = lean_ctor_get(v_l_1905_, 0);
lean_inc(v_size_1936_);
v___y_1928_ = v_size_1936_;
goto v___jp_1927_;
}
else
{
lean_object* v___x_1937_; 
v___x_1937_ = lean_unsigned_to_nat(0u);
v___y_1928_ = v___x_1937_;
goto v___jp_1927_;
}
v___jp_1915_:
{
lean_object* v___x_1919_; lean_object* v___x_1921_; 
v___x_1919_ = lean_nat_add(v___y_1916_, v___y_1918_);
lean_dec(v___y_1918_);
lean_dec(v___y_1916_);
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 4, v_impl_1882_);
lean_ctor_set(v___x_1911_, 3, v_r_1906_);
lean_ctor_set(v___x_1911_, 2, v_v_1390_);
lean_ctor_set(v___x_1911_, 1, v_k_1389_);
lean_ctor_set(v___x_1911_, 0, v___x_1919_);
v___x_1921_ = v___x_1911_;
goto v_reusejp_1920_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v___x_1919_);
lean_ctor_set(v_reuseFailAlloc_1925_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1925_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1925_, 3, v_r_1906_);
lean_ctor_set(v_reuseFailAlloc_1925_, 4, v_impl_1882_);
v___x_1921_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1920_;
}
v_reusejp_1920_:
{
lean_object* v___x_1923_; 
if (v_isShared_1900_ == 0)
{
lean_ctor_set(v___x_1899_, 4, v___x_1921_);
lean_ctor_set(v___x_1899_, 3, v___y_1917_);
lean_ctor_set(v___x_1899_, 2, v_v_1904_);
lean_ctor_set(v___x_1899_, 1, v_k_1903_);
lean_ctor_set(v___x_1899_, 0, v___x_1914_);
v___x_1923_ = v___x_1899_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v___x_1914_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v_k_1903_);
lean_ctor_set(v_reuseFailAlloc_1924_, 2, v_v_1904_);
lean_ctor_set(v_reuseFailAlloc_1924_, 3, v___y_1917_);
lean_ctor_set(v_reuseFailAlloc_1924_, 4, v___x_1921_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
}
v___jp_1927_:
{
lean_object* v___x_1929_; lean_object* v___x_1931_; 
v___x_1929_ = lean_nat_add(v___x_1926_, v___y_1928_);
lean_dec(v___y_1928_);
lean_dec(v___x_1926_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_l_1905_);
lean_ctor_set(v___x_1394_, 3, v_l_1888_);
lean_ctor_set(v___x_1394_, 2, v_v_1887_);
lean_ctor_set(v___x_1394_, 1, v_k_1886_);
lean_ctor_set(v___x_1394_, 0, v___x_1929_);
v___x_1931_ = v___x_1394_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v_k_1886_);
lean_ctor_set(v_reuseFailAlloc_1935_, 2, v_v_1887_);
lean_ctor_set(v_reuseFailAlloc_1935_, 3, v_l_1888_);
lean_ctor_set(v_reuseFailAlloc_1935_, 4, v_l_1905_);
v___x_1931_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
lean_object* v___x_1932_; 
v___x_1932_ = lean_nat_add(v___x_1883_, v_size_1884_);
if (!lean_is_scalar(v_r_1906_))
{
lean_object* v_size_1933_; 
v_size_1933_ = lean_ctor_get(v_r_1906_, 0);
lean_inc(v_size_1933_);
v___y_1916_ = v___x_1932_;
v___y_1917_ = v___x_1931_;
v___y_1918_ = v_size_1933_;
goto v___jp_1915_;
}
else
{
lean_object* v___x_1934_; 
v___x_1934_ = lean_unsigned_to_nat(0u);
v___y_1916_ = v___x_1932_;
v___y_1917_ = v___x_1931_;
v___y_1918_ = v___x_1934_;
goto v___jp_1915_;
}
}
}
}
}
else
{
lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1949_; 
lean_del_object(v___x_1394_);
v___x_1944_ = lean_nat_add(v___x_1883_, v_size_1885_);
lean_dec(v_size_1885_);
v___x_1945_ = lean_nat_add(v___x_1944_, v_size_1884_);
lean_dec(v___x_1944_);
v___x_1946_ = lean_nat_add(v___x_1883_, v_size_1884_);
v___x_1947_ = lean_nat_add(v___x_1946_, v_size_1902_);
lean_dec(v___x_1946_);
lean_inc_ref(v_impl_1882_);
if (v_isShared_1900_ == 0)
{
lean_ctor_set(v___x_1899_, 4, v_impl_1882_);
lean_ctor_set(v___x_1899_, 3, v_r_1889_);
lean_ctor_set(v___x_1899_, 2, v_v_1390_);
lean_ctor_set(v___x_1899_, 1, v_k_1389_);
lean_ctor_set(v___x_1899_, 0, v___x_1947_);
v___x_1949_ = v___x_1899_;
goto v_reusejp_1948_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v___x_1947_);
lean_ctor_set(v_reuseFailAlloc_1962_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1962_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1962_, 3, v_r_1889_);
lean_ctor_set(v_reuseFailAlloc_1962_, 4, v_impl_1882_);
v___x_1949_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1948_;
}
v_reusejp_1948_:
{
lean_object* v___x_1951_; uint8_t v_isShared_1952_; uint8_t v_isSharedCheck_1956_; 
v_isSharedCheck_1956_ = !lean_is_exclusive(v_impl_1882_);
if (v_isSharedCheck_1956_ == 0)
{
lean_object* v_unused_1957_; lean_object* v_unused_1958_; lean_object* v_unused_1959_; lean_object* v_unused_1960_; lean_object* v_unused_1961_; 
v_unused_1957_ = lean_ctor_get(v_impl_1882_, 4);
lean_dec(v_unused_1957_);
v_unused_1958_ = lean_ctor_get(v_impl_1882_, 3);
lean_dec(v_unused_1958_);
v_unused_1959_ = lean_ctor_get(v_impl_1882_, 2);
lean_dec(v_unused_1959_);
v_unused_1960_ = lean_ctor_get(v_impl_1882_, 1);
lean_dec(v_unused_1960_);
v_unused_1961_ = lean_ctor_get(v_impl_1882_, 0);
lean_dec(v_unused_1961_);
v___x_1951_ = v_impl_1882_;
v_isShared_1952_ = v_isSharedCheck_1956_;
goto v_resetjp_1950_;
}
else
{
lean_dec(v_impl_1882_);
v___x_1951_ = lean_box(0);
v_isShared_1952_ = v_isSharedCheck_1956_;
goto v_resetjp_1950_;
}
v_resetjp_1950_:
{
lean_object* v___x_1954_; 
if (v_isShared_1952_ == 0)
{
lean_ctor_set(v___x_1951_, 4, v___x_1949_);
lean_ctor_set(v___x_1951_, 3, v_l_1888_);
lean_ctor_set(v___x_1951_, 2, v_v_1887_);
lean_ctor_set(v___x_1951_, 1, v_k_1886_);
lean_ctor_set(v___x_1951_, 0, v___x_1945_);
v___x_1954_ = v___x_1951_;
goto v_reusejp_1953_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v___x_1945_);
lean_ctor_set(v_reuseFailAlloc_1955_, 1, v_k_1886_);
lean_ctor_set(v_reuseFailAlloc_1955_, 2, v_v_1887_);
lean_ctor_set(v_reuseFailAlloc_1955_, 3, v_l_1888_);
lean_ctor_set(v_reuseFailAlloc_1955_, 4, v___x_1949_);
v___x_1954_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1953_;
}
v_reusejp_1953_:
{
return v___x_1954_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1969_; lean_object* v___x_1970_; lean_object* v___x_1972_; 
v_size_1969_ = lean_ctor_get(v_impl_1882_, 0);
v___x_1970_ = lean_nat_add(v___x_1883_, v_size_1969_);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_impl_1882_);
lean_ctor_set(v___x_1394_, 0, v___x_1970_);
v___x_1972_ = v___x_1394_;
goto v_reusejp_1971_;
}
else
{
lean_object* v_reuseFailAlloc_1973_; 
v_reuseFailAlloc_1973_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1973_, 0, v___x_1970_);
lean_ctor_set(v_reuseFailAlloc_1973_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1973_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1973_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_1973_, 4, v_impl_1882_);
v___x_1972_ = v_reuseFailAlloc_1973_;
goto v_reusejp_1971_;
}
v_reusejp_1971_:
{
return v___x_1972_;
}
}
}
else
{
if (!lean_is_scalar(v_l_1391_))
{
lean_object* v_l_1974_; 
v_l_1974_ = lean_ctor_get(v_l_1391_, 3);
if (!lean_is_scalar(v_l_1974_))
{
lean_object* v_r_1975_; 
lean_inc_ref(v_l_1974_);
v_r_1975_ = lean_ctor_get(v_l_1391_, 4);
lean_inc(v_r_1975_);
if (!lean_is_scalar(v_r_1975_))
{
lean_object* v_size_1976_; lean_object* v_k_1977_; lean_object* v_v_1978_; lean_object* v___x_1980_; uint8_t v_isShared_1981_; uint8_t v_isSharedCheck_1991_; 
v_size_1976_ = lean_ctor_get(v_l_1391_, 0);
v_k_1977_ = lean_ctor_get(v_l_1391_, 1);
v_v_1978_ = lean_ctor_get(v_l_1391_, 2);
v_isSharedCheck_1991_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_1991_ == 0)
{
lean_object* v_unused_1992_; lean_object* v_unused_1993_; 
v_unused_1992_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_1992_);
v_unused_1993_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_1993_);
v___x_1980_ = v_l_1391_;
v_isShared_1981_ = v_isSharedCheck_1991_;
goto v_resetjp_1979_;
}
else
{
lean_inc(v_v_1978_);
lean_inc(v_k_1977_);
lean_inc(v_size_1976_);
lean_dec(v_l_1391_);
v___x_1980_ = lean_box(0);
v_isShared_1981_ = v_isSharedCheck_1991_;
goto v_resetjp_1979_;
}
v_resetjp_1979_:
{
lean_object* v_size_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1986_; 
v_size_1982_ = lean_ctor_get(v_r_1975_, 0);
v___x_1983_ = lean_nat_add(v___x_1883_, v_size_1976_);
lean_dec(v_size_1976_);
v___x_1984_ = lean_nat_add(v___x_1883_, v_size_1982_);
if (v_isShared_1981_ == 0)
{
lean_ctor_set(v___x_1980_, 4, v_impl_1882_);
lean_ctor_set(v___x_1980_, 3, v_r_1975_);
lean_ctor_set(v___x_1980_, 2, v_v_1390_);
lean_ctor_set(v___x_1980_, 1, v_k_1389_);
lean_ctor_set(v___x_1980_, 0, v___x_1984_);
v___x_1986_ = v___x_1980_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v___x_1984_);
lean_ctor_set(v_reuseFailAlloc_1990_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_1990_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_1990_, 3, v_r_1975_);
lean_ctor_set(v_reuseFailAlloc_1990_, 4, v_impl_1882_);
v___x_1986_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
lean_object* v___x_1988_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_1986_);
lean_ctor_set(v___x_1394_, 3, v_l_1974_);
lean_ctor_set(v___x_1394_, 2, v_v_1978_);
lean_ctor_set(v___x_1394_, 1, v_k_1977_);
lean_ctor_set(v___x_1394_, 0, v___x_1983_);
v___x_1988_ = v___x_1394_;
goto v_reusejp_1987_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v___x_1983_);
lean_ctor_set(v_reuseFailAlloc_1989_, 1, v_k_1977_);
lean_ctor_set(v_reuseFailAlloc_1989_, 2, v_v_1978_);
lean_ctor_set(v_reuseFailAlloc_1989_, 3, v_l_1974_);
lean_ctor_set(v_reuseFailAlloc_1989_, 4, v___x_1986_);
v___x_1988_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1987_;
}
v_reusejp_1987_:
{
return v___x_1988_;
}
}
}
}
else
{
lean_object* v_k_1994_; lean_object* v_v_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2006_; 
v_k_1994_ = lean_ctor_get(v_l_1391_, 1);
v_v_1995_ = lean_ctor_get(v_l_1391_, 2);
v_isSharedCheck_2006_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_2006_ == 0)
{
lean_object* v_unused_2007_; lean_object* v_unused_2008_; lean_object* v_unused_2009_; 
v_unused_2007_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_2007_);
v_unused_2008_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_2008_);
v_unused_2009_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_2009_);
v___x_1997_ = v_l_1391_;
v_isShared_1998_ = v_isSharedCheck_2006_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_v_1995_);
lean_inc(v_k_1994_);
lean_dec(v_l_1391_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2006_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v___x_1999_; lean_object* v___x_2001_; 
v___x_1999_ = lean_unsigned_to_nat(3u);
if (v_isShared_1998_ == 0)
{
lean_ctor_set(v___x_1997_, 3, v_r_1975_);
lean_ctor_set(v___x_1997_, 2, v_v_1390_);
lean_ctor_set(v___x_1997_, 1, v_k_1389_);
lean_ctor_set(v___x_1997_, 0, v___x_1883_);
v___x_2001_ = v___x_1997_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2005_; 
v_reuseFailAlloc_2005_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2005_, 0, v___x_1883_);
lean_ctor_set(v_reuseFailAlloc_2005_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_2005_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_2005_, 3, v_r_1975_);
lean_ctor_set(v_reuseFailAlloc_2005_, 4, v_r_1975_);
v___x_2001_ = v_reuseFailAlloc_2005_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
lean_object* v___x_2003_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_2001_);
lean_ctor_set(v___x_1394_, 3, v_l_1974_);
lean_ctor_set(v___x_1394_, 2, v_v_1995_);
lean_ctor_set(v___x_1394_, 1, v_k_1994_);
lean_ctor_set(v___x_1394_, 0, v___x_1999_);
v___x_2003_ = v___x_1394_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v___x_1999_);
lean_ctor_set(v_reuseFailAlloc_2004_, 1, v_k_1994_);
lean_ctor_set(v_reuseFailAlloc_2004_, 2, v_v_1995_);
lean_ctor_set(v_reuseFailAlloc_2004_, 3, v_l_1974_);
lean_ctor_set(v_reuseFailAlloc_2004_, 4, v___x_2001_);
v___x_2003_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
return v___x_2003_;
}
}
}
}
}
else
{
lean_object* v_r_2010_; 
v_r_2010_ = lean_ctor_get(v_l_1391_, 4);
lean_inc(v_r_2010_);
if (!lean_is_scalar(v_r_2010_))
{
lean_object* v_k_2011_; lean_object* v_v_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2035_; 
lean_inc(v_l_1974_);
v_k_2011_ = lean_ctor_get(v_l_1391_, 1);
v_v_2012_ = lean_ctor_get(v_l_1391_, 2);
v_isSharedCheck_2035_ = !lean_is_exclusive(v_l_1391_);
if (v_isSharedCheck_2035_ == 0)
{
lean_object* v_unused_2036_; lean_object* v_unused_2037_; lean_object* v_unused_2038_; 
v_unused_2036_ = lean_ctor_get(v_l_1391_, 4);
lean_dec(v_unused_2036_);
v_unused_2037_ = lean_ctor_get(v_l_1391_, 3);
lean_dec(v_unused_2037_);
v_unused_2038_ = lean_ctor_get(v_l_1391_, 0);
lean_dec(v_unused_2038_);
v___x_2014_ = v_l_1391_;
v_isShared_2015_ = v_isSharedCheck_2035_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_v_2012_);
lean_inc(v_k_2011_);
lean_dec(v_l_1391_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2035_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v_k_2016_; lean_object* v_v_2017_; lean_object* v___x_2019_; uint8_t v_isShared_2020_; uint8_t v_isSharedCheck_2031_; 
v_k_2016_ = lean_ctor_get(v_r_2010_, 1);
v_v_2017_ = lean_ctor_get(v_r_2010_, 2);
v_isSharedCheck_2031_ = !lean_is_exclusive(v_r_2010_);
if (v_isSharedCheck_2031_ == 0)
{
lean_object* v_unused_2032_; lean_object* v_unused_2033_; lean_object* v_unused_2034_; 
v_unused_2032_ = lean_ctor_get(v_r_2010_, 4);
lean_dec(v_unused_2032_);
v_unused_2033_ = lean_ctor_get(v_r_2010_, 3);
lean_dec(v_unused_2033_);
v_unused_2034_ = lean_ctor_get(v_r_2010_, 0);
lean_dec(v_unused_2034_);
v___x_2019_ = v_r_2010_;
v_isShared_2020_ = v_isSharedCheck_2031_;
goto v_resetjp_2018_;
}
else
{
lean_inc(v_v_2017_);
lean_inc(v_k_2016_);
lean_dec(v_r_2010_);
v___x_2019_ = lean_box(0);
v_isShared_2020_ = v_isSharedCheck_2031_;
goto v_resetjp_2018_;
}
v_resetjp_2018_:
{
lean_object* v___x_2021_; lean_object* v___x_2023_; 
v___x_2021_ = lean_unsigned_to_nat(3u);
if (v_isShared_2020_ == 0)
{
lean_ctor_set(v___x_2019_, 4, v_l_1974_);
lean_ctor_set(v___x_2019_, 3, v_l_1974_);
lean_ctor_set(v___x_2019_, 2, v_v_2012_);
lean_ctor_set(v___x_2019_, 1, v_k_2011_);
lean_ctor_set(v___x_2019_, 0, v___x_1883_);
v___x_2023_ = v___x_2019_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2030_; 
v_reuseFailAlloc_2030_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2030_, 0, v___x_1883_);
lean_ctor_set(v_reuseFailAlloc_2030_, 1, v_k_2011_);
lean_ctor_set(v_reuseFailAlloc_2030_, 2, v_v_2012_);
lean_ctor_set(v_reuseFailAlloc_2030_, 3, v_l_1974_);
lean_ctor_set(v_reuseFailAlloc_2030_, 4, v_l_1974_);
v___x_2023_ = v_reuseFailAlloc_2030_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
lean_object* v___x_2025_; 
if (v_isShared_2015_ == 0)
{
lean_ctor_set(v___x_2014_, 4, v_l_1974_);
lean_ctor_set(v___x_2014_, 2, v_v_1390_);
lean_ctor_set(v___x_2014_, 1, v_k_1389_);
lean_ctor_set(v___x_2014_, 0, v___x_1883_);
v___x_2025_ = v___x_2014_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v___x_1883_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_2029_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_2029_, 3, v_l_1974_);
lean_ctor_set(v_reuseFailAlloc_2029_, 4, v_l_1974_);
v___x_2025_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
lean_object* v___x_2027_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v___x_2025_);
lean_ctor_set(v___x_1394_, 3, v___x_2023_);
lean_ctor_set(v___x_1394_, 2, v_v_2017_);
lean_ctor_set(v___x_1394_, 1, v_k_2016_);
lean_ctor_set(v___x_1394_, 0, v___x_2021_);
v___x_2027_ = v___x_1394_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v___x_2021_);
lean_ctor_set(v_reuseFailAlloc_2028_, 1, v_k_2016_);
lean_ctor_set(v_reuseFailAlloc_2028_, 2, v_v_2017_);
lean_ctor_set(v_reuseFailAlloc_2028_, 3, v___x_2023_);
lean_ctor_set(v_reuseFailAlloc_2028_, 4, v___x_2025_);
v___x_2027_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
return v___x_2027_;
}
}
}
}
}
}
else
{
lean_object* v___x_2039_; lean_object* v___x_2041_; 
v___x_2039_ = lean_unsigned_to_nat(2u);
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_r_2010_);
lean_ctor_set(v___x_1394_, 0, v___x_2039_);
v___x_2041_ = v___x_1394_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2042_; 
v_reuseFailAlloc_2042_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2042_, 0, v___x_2039_);
lean_ctor_set(v_reuseFailAlloc_2042_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_2042_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_2042_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_2042_, 4, v_r_2010_);
v___x_2041_ = v_reuseFailAlloc_2042_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
return v___x_2041_;
}
}
}
}
else
{
lean_object* v___x_2044_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 4, v_l_1391_);
lean_ctor_set(v___x_1394_, 0, v___x_1883_);
v___x_2044_ = v___x_1394_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2045_; 
v_reuseFailAlloc_2045_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2045_, 0, v___x_1883_);
lean_ctor_set(v_reuseFailAlloc_2045_, 1, v_k_1389_);
lean_ctor_set(v_reuseFailAlloc_2045_, 2, v_v_1390_);
lean_ctor_set(v_reuseFailAlloc_2045_, 3, v_l_1391_);
lean_ctor_set(v_reuseFailAlloc_2045_, 4, v_l_1391_);
v___x_2044_ = v_reuseFailAlloc_2045_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
return v___x_2044_;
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg___boxed(lean_object* v_k_2048_, lean_object* v_t_2049_){
_start:
{
lean_object* v_res_2050_; 
v_res_2050_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_2048_, v_t_2049_);
lean_dec(v_k_2048_);
return v_res_2050_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(lean_object* v_xs_2051_, lean_object* v_v_2052_, lean_object* v_i_2053_){
_start:
{
lean_object* v___x_2054_; uint8_t v___x_2055_; 
v___x_2054_ = lean_array_get_size(v_xs_2051_);
v___x_2055_ = lean_nat_dec_lt(v_i_2053_, v___x_2054_);
if (v___x_2055_ == 0)
{
lean_object* v___x_2056_; 
lean_dec(v_i_2053_);
v___x_2056_ = lean_box(0);
return v___x_2056_;
}
else
{
lean_object* v___x_2057_; uint8_t v___x_2058_; 
v___x_2057_ = lean_array_fget_borrowed(v_xs_2051_, v_i_2053_);
v___x_2058_ = l_Lean_instBEqFVarId_beq(v___x_2057_, v_v_2052_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2059_ = lean_unsigned_to_nat(1u);
v___x_2060_ = lean_nat_add(v_i_2053_, v___x_2059_);
lean_dec(v_i_2053_);
v_i_2053_ = v___x_2060_;
goto _start;
}
else
{
lean_object* v___x_2062_; 
v___x_2062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2062_, 0, v_i_2053_);
return v___x_2062_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_xs_2063_, lean_object* v_v_2064_, lean_object* v_i_2065_){
_start:
{
lean_object* v_res_2066_; 
v_res_2066_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(v_xs_2063_, v_v_2064_, v_i_2065_);
lean_dec(v_v_2064_);
lean_dec_ref(v_xs_2063_);
return v_res_2066_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(lean_object* v_xs_2067_, lean_object* v_v_2068_){
_start:
{
lean_object* v___x_2069_; lean_object* v___x_2070_; 
v___x_2069_ = lean_unsigned_to_nat(0u);
v___x_2070_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(v_xs_2067_, v_v_2068_, v___x_2069_);
return v___x_2070_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1___boxed(lean_object* v_xs_2071_, lean_object* v_v_2072_){
_start:
{
lean_object* v_res_2073_; 
v_res_2073_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(v_xs_2071_, v_v_2072_);
lean_dec(v_v_2072_);
lean_dec_ref(v_xs_2071_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(lean_object* v_x_2074_, size_t v_x_2075_, lean_object* v_x_2076_){
_start:
{
if (lean_ptr_tag(v_x_2074_) == 0)
{
lean_object* v_es_2077_; lean_object* v___x_2078_; size_t v___x_2079_; size_t v___x_2080_; lean_object* v_j_2081_; lean_object* v_entry_2082_; 
v_es_2077_ = lean_ctor_get(v_x_2074_, 0);
v___x_2078_ = lean_box(2);
v___x_2079_ = ((size_t)31ULL);
v___x_2080_ = lean_usize_land(v_x_2075_, v___x_2079_);
v_j_2081_ = lean_usize_to_nat(v___x_2080_);
v_entry_2082_ = lean_array_get(v___x_2078_, v_es_2077_, v_j_2081_);
switch(lean_obj_tag(v_entry_2082_))
{
case 0:
{
lean_object* v_key_2083_; uint8_t v___x_2084_; 
v_key_2083_ = lean_ctor_get(v_entry_2082_, 0);
lean_inc(v_key_2083_);
lean_dec_ref_known(v_entry_2082_, 2);
v___x_2084_ = l_Lean_instBEqFVarId_beq(v_x_2076_, v_key_2083_);
lean_dec(v_key_2083_);
if (v___x_2084_ == 0)
{
lean_dec(v_j_2081_);
return v_x_2074_;
}
else
{
lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2092_; 
lean_inc_ref(v_es_2077_);
v_isSharedCheck_2092_ = !lean_is_exclusive(v_x_2074_);
if (v_isSharedCheck_2092_ == 0)
{
lean_object* v_unused_2093_; 
v_unused_2093_ = lean_ctor_get(v_x_2074_, 0);
lean_dec(v_unused_2093_);
v___x_2086_ = v_x_2074_;
v_isShared_2087_ = v_isSharedCheck_2092_;
goto v_resetjp_2085_;
}
else
{
lean_dec(v_x_2074_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2092_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
lean_object* v___x_2088_; lean_object* v___x_2090_; 
v___x_2088_ = lean_array_set(v_es_2077_, v_j_2081_, v___x_2078_);
lean_dec(v_j_2081_);
if (v_isShared_2087_ == 0)
{
lean_ctor_set(v___x_2086_, 0, v___x_2088_);
v___x_2090_ = v___x_2086_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v___x_2088_);
v___x_2090_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
return v___x_2090_;
}
}
}
}
case 1:
{
lean_object* v___x_2095_; uint8_t v_isShared_2096_; uint8_t v_isSharedCheck_2128_; 
lean_inc_ref(v_es_2077_);
v_isSharedCheck_2128_ = !lean_is_exclusive(v_x_2074_);
if (v_isSharedCheck_2128_ == 0)
{
lean_object* v_unused_2129_; 
v_unused_2129_ = lean_ctor_get(v_x_2074_, 0);
lean_dec(v_unused_2129_);
v___x_2095_ = v_x_2074_;
v_isShared_2096_ = v_isSharedCheck_2128_;
goto v_resetjp_2094_;
}
else
{
lean_dec(v_x_2074_);
v___x_2095_ = lean_box(0);
v_isShared_2096_ = v_isSharedCheck_2128_;
goto v_resetjp_2094_;
}
v_resetjp_2094_:
{
lean_object* v_node_2097_; lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2127_; 
v_node_2097_ = lean_ctor_get(v_entry_2082_, 0);
v_isSharedCheck_2127_ = !lean_is_exclusive(v_entry_2082_);
if (v_isSharedCheck_2127_ == 0)
{
v___x_2099_ = v_entry_2082_;
v_isShared_2100_ = v_isSharedCheck_2127_;
goto v_resetjp_2098_;
}
else
{
lean_inc(v_node_2097_);
lean_dec(v_entry_2082_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2127_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
size_t v___x_2101_; lean_object* v_entries_2102_; size_t v___x_2103_; lean_object* v_newNode_2104_; lean_object* v___x_2105_; 
v___x_2101_ = ((size_t)5ULL);
v_entries_2102_ = lean_array_set(v_es_2077_, v_j_2081_, v___x_2078_);
v___x_2103_ = lean_usize_shift_right(v_x_2075_, v___x_2101_);
v_newNode_2104_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_node_2097_, v___x_2103_, v_x_2076_);
lean_inc_ref(v_newNode_2104_);
v___x_2105_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_2104_);
if (!lean_is_scalar(v___x_2105_))
{
lean_object* v_val_2113_; lean_object* v_fst_2114_; lean_object* v_snd_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2126_; 
lean_dec_ref(v_newNode_2104_);
lean_del_object(v___x_2099_);
v_val_2113_ = lean_ctor_get(v___x_2105_, 0);
lean_inc(v_val_2113_);
lean_dec_ref_known(v___x_2105_, 1);
v_fst_2114_ = lean_ctor_get(v_val_2113_, 0);
v_snd_2115_ = lean_ctor_get(v_val_2113_, 1);
v_isSharedCheck_2126_ = !lean_is_exclusive(v_val_2113_);
if (v_isSharedCheck_2126_ == 0)
{
v___x_2117_ = v_val_2113_;
v_isShared_2118_ = v_isSharedCheck_2126_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_snd_2115_);
lean_inc(v_fst_2114_);
lean_dec(v_val_2113_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2126_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2120_; 
if (v_isShared_2118_ == 0)
{
v___x_2120_ = v___x_2117_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2125_; 
v_reuseFailAlloc_2125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2125_, 0, v_fst_2114_);
lean_ctor_set(v_reuseFailAlloc_2125_, 1, v_snd_2115_);
v___x_2120_ = v_reuseFailAlloc_2125_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
lean_object* v___x_2121_; lean_object* v___x_2123_; 
v___x_2121_ = lean_array_set(v_entries_2102_, v_j_2081_, v___x_2120_);
lean_dec(v_j_2081_);
if (v_isShared_2096_ == 0)
{
lean_ctor_set(v___x_2095_, 0, v___x_2121_);
v___x_2123_ = v___x_2095_;
goto v_reusejp_2122_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2121_);
v___x_2123_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2122_;
}
v_reusejp_2122_:
{
return v___x_2123_;
}
}
}
}
else
{
lean_object* v___x_2107_; 
if (v_isShared_2100_ == 0)
{
lean_ctor_set(v___x_2099_, 0, v_newNode_2104_);
v___x_2107_ = v___x_2099_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v_newNode_2104_);
v___x_2107_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
lean_object* v___x_2108_; lean_object* v___x_2110_; 
v___x_2108_ = lean_array_set(v_entries_2102_, v_j_2081_, v___x_2107_);
lean_dec(v_j_2081_);
if (v_isShared_2096_ == 0)
{
lean_ctor_set(v___x_2095_, 0, v___x_2108_);
v___x_2110_ = v___x_2095_;
goto v_reusejp_2109_;
}
else
{
lean_object* v_reuseFailAlloc_2111_; 
v_reuseFailAlloc_2111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2111_, 0, v___x_2108_);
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
case 2:
{
lean_dec(v_j_2081_);
return v_x_2074_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2130_; lean_object* v_vs_2131_; lean_object* v___x_2133_; uint8_t v_isShared_2134_; uint8_t v_isSharedCheck_2145_; 
v_ks_2130_ = lean_ctor_get(v_x_2074_, 0);
v_vs_2131_ = lean_ctor_get(v_x_2074_, 1);
v_isSharedCheck_2145_ = !lean_is_exclusive(v_x_2074_);
if (v_isSharedCheck_2145_ == 0)
{
v___x_2133_ = v_x_2074_;
v_isShared_2134_ = v_isSharedCheck_2145_;
goto v_resetjp_2132_;
}
else
{
lean_inc(v_vs_2131_);
lean_inc(v_ks_2130_);
lean_dec(v_x_2074_);
v___x_2133_ = lean_box(0);
v_isShared_2134_ = v_isSharedCheck_2145_;
goto v_resetjp_2132_;
}
v_resetjp_2132_:
{
lean_object* v___x_2135_; 
v___x_2135_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(v_ks_2130_, v_x_2076_);
if (!lean_is_scalar(v___x_2135_))
{
lean_object* v_val_2139_; lean_object* v_keys_x27_2140_; lean_object* v_vals_x27_2141_; lean_object* v___x_2143_; 
v_val_2139_ = lean_ctor_get(v___x_2135_, 0);
lean_inc_n(v_val_2139_, 2);
lean_dec_ref_known(v___x_2135_, 1);
v_keys_x27_2140_ = l_Array_eraseIdx___redArg(v_ks_2130_, v_val_2139_);
v_vals_x27_2141_ = l_Array_eraseIdx___redArg(v_vs_2131_, v_val_2139_);
if (v_isShared_2134_ == 0)
{
lean_ctor_set(v___x_2133_, 1, v_vals_x27_2141_);
lean_ctor_set(v___x_2133_, 0, v_keys_x27_2140_);
v___x_2143_ = v___x_2133_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v_keys_x27_2140_);
lean_ctor_set(v_reuseFailAlloc_2144_, 1, v_vals_x27_2141_);
v___x_2143_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
return v___x_2143_;
}
}
else
{
lean_object* v___x_2137_; 
if (v_isShared_2134_ == 0)
{
v___x_2137_ = v___x_2133_;
goto v_reusejp_2136_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v_ks_2130_);
lean_ctor_set(v_reuseFailAlloc_2138_, 1, v_vs_2131_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg___boxed(lean_object* v_x_2146_, lean_object* v_x_2147_, lean_object* v_x_2148_){
_start:
{
size_t v_x_2640__boxed_2149_; lean_object* v_res_2150_; 
v_x_2640__boxed_2149_ = lean_unbox_usize(v_x_2147_);
lean_dec(v_x_2147_);
v_res_2150_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2146_, v_x_2640__boxed_2149_, v_x_2148_);
lean_dec(v_x_2148_);
return v_res_2150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(lean_object* v_x_2151_, lean_object* v_x_2152_){
_start:
{
uint64_t v___x_2153_; size_t v_h_2154_; lean_object* v___x_2155_; 
v___x_2153_ = l_Lean_instHashableFVarId_hash(v_x_2152_);
v_h_2154_ = lean_uint64_to_usize(v___x_2153_);
v___x_2155_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2151_, v_h_2154_, v_x_2152_);
return v___x_2155_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg___boxed(lean_object* v_x_2156_, lean_object* v_x_2157_){
_start:
{
lean_object* v_res_2158_; 
v_res_2158_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_x_2156_, v_x_2157_);
lean_dec(v_x_2157_);
return v_res_2158_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase(lean_object* v_lctx_2159_, lean_object* v_fvarId_2160_){
_start:
{
lean_object* v_fvarIdToDecl_2161_; lean_object* v_decls_2162_; lean_object* v_auxDeclToFullName_2163_; lean_object* v___x_2164_; 
v_fvarIdToDecl_2161_ = lean_ctor_get(v_lctx_2159_, 0);
v_decls_2162_ = lean_ctor_get(v_lctx_2159_, 1);
v_auxDeclToFullName_2163_ = lean_ctor_get(v_lctx_2159_, 2);
v___x_2164_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_2161_, v_fvarId_2160_);
if (!lean_is_scalar(v___x_2164_))
{
lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2184_; 
lean_inc(v_auxDeclToFullName_2163_);
lean_inc_ref(v_decls_2162_);
lean_inc_ref(v_fvarIdToDecl_2161_);
v_isSharedCheck_2184_ = !lean_is_exclusive(v_lctx_2159_);
if (v_isSharedCheck_2184_ == 0)
{
lean_object* v_unused_2185_; lean_object* v_unused_2186_; lean_object* v_unused_2187_; 
v_unused_2185_ = lean_ctor_get(v_lctx_2159_, 2);
lean_dec(v_unused_2185_);
v_unused_2186_ = lean_ctor_get(v_lctx_2159_, 1);
lean_dec(v_unused_2186_);
v_unused_2187_ = lean_ctor_get(v_lctx_2159_, 0);
lean_dec(v_unused_2187_);
v___x_2166_ = v_lctx_2159_;
v_isShared_2167_ = v_isSharedCheck_2184_;
goto v_resetjp_2165_;
}
else
{
lean_dec(v_lctx_2159_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2184_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
lean_object* v_val_2168_; lean_object* v___x_2169_; lean_object* v___y_2171_; lean_object* v_index_2183_; 
v_val_2168_ = lean_ctor_get(v___x_2164_, 0);
lean_inc(v_val_2168_);
lean_dec_ref_known(v___x_2164_, 1);
v___x_2169_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_fvarIdToDecl_2161_, v_fvarId_2160_);
v_index_2183_ = lean_ctor_get(v_val_2168_, 0);
lean_inc(v_index_2183_);
v___y_2171_ = v_index_2183_;
goto v___jp_2170_;
v___jp_2170_:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; uint8_t v___x_2175_; 
v___x_2172_ = lean_box(0);
v___x_2173_ = l_Lean_PersistentArray_set___redArg(v_decls_2162_, v___y_2171_, v___x_2172_);
lean_dec(v___y_2171_);
v___x_2174_ = l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(v___x_2173_);
v___x_2175_ = l_Lean_LocalDecl_isAuxDecl(v_val_2168_);
lean_dec(v_val_2168_);
if (v___x_2175_ == 0)
{
lean_object* v___x_2177_; 
if (v_isShared_2167_ == 0)
{
lean_ctor_set(v___x_2166_, 1, v___x_2174_);
lean_ctor_set(v___x_2166_, 0, v___x_2169_);
v___x_2177_ = v___x_2166_;
goto v_reusejp_2176_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v___x_2169_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v___x_2174_);
lean_ctor_set(v_reuseFailAlloc_2178_, 2, v_auxDeclToFullName_2163_);
v___x_2177_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2176_;
}
v_reusejp_2176_:
{
return v___x_2177_;
}
}
else
{
lean_object* v___x_2179_; lean_object* v___x_2181_; 
v___x_2179_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_fvarId_2160_, v_auxDeclToFullName_2163_);
if (v_isShared_2167_ == 0)
{
lean_ctor_set(v___x_2166_, 2, v___x_2179_);
lean_ctor_set(v___x_2166_, 1, v___x_2174_);
lean_ctor_set(v___x_2166_, 0, v___x_2169_);
v___x_2181_ = v___x_2166_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2182_; 
v_reuseFailAlloc_2182_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2182_, 0, v___x_2169_);
lean_ctor_set(v_reuseFailAlloc_2182_, 1, v___x_2174_);
lean_ctor_set(v_reuseFailAlloc_2182_, 2, v___x_2179_);
v___x_2181_ = v_reuseFailAlloc_2182_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
return v___x_2181_;
}
}
}
}
}
else
{
return v_lctx_2159_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase___boxed(lean_object* v_lctx_2188_, lean_object* v_fvarId_2189_){
_start:
{
lean_object* v_res_2190_; 
v_res_2190_ = l_Lean_LocalContext_erase(v_lctx_2188_, v_fvarId_2189_);
lean_dec(v_fvarId_2189_);
return v_res_2190_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(lean_object* v_00_u03b2_2191_, lean_object* v_x_2192_, lean_object* v_x_2193_){
_start:
{
lean_object* v___x_2194_; 
v___x_2194_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_x_2192_, v_x_2193_);
return v___x_2194_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___boxed(lean_object* v_00_u03b2_2195_, lean_object* v_x_2196_, lean_object* v_x_2197_){
_start:
{
lean_object* v_res_2198_; 
v_res_2198_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(v_00_u03b2_2195_, v_x_2196_, v_x_2197_);
lean_dec(v_x_2197_);
return v_res_2198_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(lean_object* v_00_u03b2_2199_, lean_object* v_k_2200_, lean_object* v_t_2201_, lean_object* v_h_2202_){
_start:
{
lean_object* v___x_2203_; 
v___x_2203_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_2200_, v_t_2201_);
return v___x_2203_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___boxed(lean_object* v_00_u03b2_2204_, lean_object* v_k_2205_, lean_object* v_t_2206_, lean_object* v_h_2207_){
_start:
{
lean_object* v_res_2208_; 
v_res_2208_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(v_00_u03b2_2204_, v_k_2205_, v_t_2206_, v_h_2207_);
lean_dec(v_k_2205_);
return v_res_2208_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(lean_object* v_00_u03b2_2209_, lean_object* v_x_2210_, size_t v_x_2211_, lean_object* v_x_2212_){
_start:
{
lean_object* v___x_2213_; 
v___x_2213_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2210_, v_x_2211_, v_x_2212_);
return v___x_2213_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2214_, lean_object* v_x_2215_, lean_object* v_x_2216_, lean_object* v_x_2217_){
_start:
{
size_t v_x_2862__boxed_2218_; lean_object* v_res_2219_; 
v_x_2862__boxed_2218_ = lean_unbox_usize(v_x_2216_);
lean_dec(v_x_2216_);
v_res_2219_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(v_00_u03b2_2214_, v_x_2215_, v_x_2862__boxed_2218_, v_x_2217_);
lean_dec(v_x_2217_);
return v_res_2219_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_pop(lean_object* v_lctx_2220_){
_start:
{
lean_object* v_decls_2221_; lean_object* v_fvarIdToDecl_2222_; lean_object* v_auxDeclToFullName_2223_; lean_object* v_size_2224_; lean_object* v___x_2225_; uint8_t v___x_2226_; 
v_decls_2221_ = lean_ctor_get(v_lctx_2220_, 1);
v_fvarIdToDecl_2222_ = lean_ctor_get(v_lctx_2220_, 0);
v_auxDeclToFullName_2223_ = lean_ctor_get(v_lctx_2220_, 2);
v_size_2224_ = lean_ctor_get(v_decls_2221_, 2);
v___x_2225_ = lean_unsigned_to_nat(0u);
v___x_2226_ = lean_nat_dec_eq(v_size_2224_, v___x_2225_);
if (v___x_2226_ == 0)
{
lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2227_ = lean_box(0);
v___x_2228_ = lean_unsigned_to_nat(1u);
v___x_2229_ = lean_nat_sub(v_size_2224_, v___x_2228_);
v___x_2230_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2227_, v_decls_2221_, v___x_2229_);
lean_dec(v___x_2229_);
if (!lean_is_scalar(v___x_2230_))
{
lean_object* v___x_2232_; uint8_t v_isShared_2233_; uint8_t v_isSharedCheck_2249_; 
lean_inc(v_auxDeclToFullName_2223_);
lean_inc_ref(v_fvarIdToDecl_2222_);
lean_inc_ref(v_decls_2221_);
v_isSharedCheck_2249_ = !lean_is_exclusive(v_lctx_2220_);
if (v_isSharedCheck_2249_ == 0)
{
lean_object* v_unused_2250_; lean_object* v_unused_2251_; lean_object* v_unused_2252_; 
v_unused_2250_ = lean_ctor_get(v_lctx_2220_, 2);
lean_dec(v_unused_2250_);
v_unused_2251_ = lean_ctor_get(v_lctx_2220_, 1);
lean_dec(v_unused_2251_);
v_unused_2252_ = lean_ctor_get(v_lctx_2220_, 0);
lean_dec(v_unused_2252_);
v___x_2232_ = v_lctx_2220_;
v_isShared_2233_ = v_isSharedCheck_2249_;
goto v_resetjp_2231_;
}
else
{
lean_dec(v_lctx_2220_);
v___x_2232_ = lean_box(0);
v_isShared_2233_ = v_isSharedCheck_2249_;
goto v_resetjp_2231_;
}
v_resetjp_2231_:
{
lean_object* v_val_2234_; lean_object* v___y_2236_; lean_object* v_fvarId_2248_; 
v_val_2234_ = lean_ctor_get(v___x_2230_, 0);
lean_inc(v_val_2234_);
lean_dec_ref_known(v___x_2230_, 1);
v_fvarId_2248_ = lean_ctor_get(v_val_2234_, 1);
lean_inc(v_fvarId_2248_);
v___y_2236_ = v_fvarId_2248_;
goto v___jp_2235_;
v___jp_2235_:
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; uint8_t v___x_2240_; 
v___x_2237_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_fvarIdToDecl_2222_, v___y_2236_);
v___x_2238_ = l_Lean_PersistentArray_pop___redArg(v_decls_2221_);
v___x_2239_ = l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(v___x_2238_);
v___x_2240_ = l_Lean_LocalDecl_isAuxDecl(v_val_2234_);
lean_dec(v_val_2234_);
if (v___x_2240_ == 0)
{
lean_object* v___x_2242_; 
lean_dec(v___y_2236_);
if (v_isShared_2233_ == 0)
{
lean_ctor_set(v___x_2232_, 1, v___x_2239_);
lean_ctor_set(v___x_2232_, 0, v___x_2237_);
v___x_2242_ = v___x_2232_;
goto v_reusejp_2241_;
}
else
{
lean_object* v_reuseFailAlloc_2243_; 
v_reuseFailAlloc_2243_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2243_, 0, v___x_2237_);
lean_ctor_set(v_reuseFailAlloc_2243_, 1, v___x_2239_);
lean_ctor_set(v_reuseFailAlloc_2243_, 2, v_auxDeclToFullName_2223_);
v___x_2242_ = v_reuseFailAlloc_2243_;
goto v_reusejp_2241_;
}
v_reusejp_2241_:
{
return v___x_2242_;
}
}
else
{
lean_object* v___x_2244_; lean_object* v___x_2246_; 
v___x_2244_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v___y_2236_, v_auxDeclToFullName_2223_);
lean_dec(v___y_2236_);
if (v_isShared_2233_ == 0)
{
lean_ctor_set(v___x_2232_, 2, v___x_2244_);
lean_ctor_set(v___x_2232_, 1, v___x_2239_);
lean_ctor_set(v___x_2232_, 0, v___x_2237_);
v___x_2246_ = v___x_2232_;
goto v_reusejp_2245_;
}
else
{
lean_object* v_reuseFailAlloc_2247_; 
v_reuseFailAlloc_2247_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2247_, 0, v___x_2237_);
lean_ctor_set(v_reuseFailAlloc_2247_, 1, v___x_2239_);
lean_ctor_set(v_reuseFailAlloc_2247_, 2, v___x_2244_);
v___x_2246_ = v_reuseFailAlloc_2247_;
goto v_reusejp_2245_;
}
v_reusejp_2245_:
{
return v___x_2246_;
}
}
}
}
}
else
{
return v_lctx_2220_;
}
}
else
{
return v_lctx_2220_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(lean_object* v_userName_2253_, lean_object* v_as_2254_, lean_object* v_i_2255_){
_start:
{
lean_object* v_zero_2256_; uint8_t v_isZero_2257_; 
v_zero_2256_ = lean_unsigned_to_nat(0u);
v_isZero_2257_ = lean_nat_dec_eq(v_i_2255_, v_zero_2256_);
if (v_isZero_2257_ == 1)
{
lean_object* v___x_2258_; 
lean_dec(v_i_2255_);
v___x_2258_ = lean_box(0);
return v___x_2258_;
}
else
{
lean_object* v_one_2259_; lean_object* v_n_2260_; lean_object* v___x_2261_; lean_object* v___y_2263_; 
v_one_2259_ = lean_unsigned_to_nat(1u);
v_n_2260_ = lean_nat_sub(v_i_2255_, v_one_2259_);
lean_dec(v_i_2255_);
v___x_2261_ = lean_array_fget_borrowed(v_as_2254_, v_n_2260_);
if (!lean_is_scalar(v___x_2261_))
{
lean_object* v_val_2267_; lean_object* v_userName_2268_; 
v_val_2267_ = lean_ctor_get(v___x_2261_, 0);
v_userName_2268_ = lean_ctor_get(v_val_2267_, 2);
v___y_2263_ = v_userName_2268_;
goto v___jp_2262_;
}
else
{
v_i_2255_ = v_n_2260_;
goto _start;
}
v___jp_2262_:
{
uint8_t v___x_2264_; 
v___x_2264_ = lean_name_eq(v___y_2263_, v_userName_2253_);
if (v___x_2264_ == 0)
{
v_i_2255_ = v_n_2260_;
goto _start;
}
else
{
lean_dec(v_n_2260_);
lean_inc(v___x_2261_);
return v___x_2261_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_userName_2269_, lean_object* v_as_2270_, lean_object* v_i_2271_){
_start:
{
lean_object* v_res_2272_; 
v_res_2272_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2269_, v_as_2270_, v_i_2271_);
lean_dec_ref(v_as_2270_);
lean_dec(v_userName_2269_);
return v_res_2272_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(lean_object* v_userName_2273_, lean_object* v_as_2274_, lean_object* v_i_2275_){
_start:
{
lean_object* v_zero_2276_; uint8_t v_isZero_2277_; 
v_zero_2276_ = lean_unsigned_to_nat(0u);
v_isZero_2277_ = lean_nat_dec_eq(v_i_2275_, v_zero_2276_);
if (v_isZero_2277_ == 1)
{
lean_object* v___x_2278_; 
lean_dec(v_i_2275_);
v___x_2278_ = lean_box(0);
return v___x_2278_;
}
else
{
lean_object* v_one_2279_; lean_object* v_n_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v_one_2279_ = lean_unsigned_to_nat(1u);
v_n_2280_ = lean_nat_sub(v_i_2275_, v_one_2279_);
lean_dec(v_i_2275_);
v___x_2281_ = lean_array_fget_borrowed(v_as_2274_, v_n_2280_);
v___x_2282_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2273_, v___x_2281_);
if (!lean_is_scalar(v___x_2282_))
{
lean_dec(v_n_2280_);
return v___x_2282_;
}
else
{
v_i_2275_ = v_n_2280_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(lean_object* v_userName_2284_, lean_object* v_x_2285_){
_start:
{
if (lean_ptr_tag(v_x_2285_) == 0)
{
lean_object* v_cs_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; 
v_cs_2286_ = lean_ctor_get(v_x_2285_, 0);
v___x_2287_ = lean_array_get_size(v_cs_2286_);
v___x_2288_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2284_, v_cs_2286_, v___x_2287_);
return v___x_2288_;
}
else
{
lean_object* v_vs_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; 
v_vs_2289_ = lean_ctor_get(v_x_2285_, 0);
v___x_2290_ = lean_array_get_size(v_vs_2289_);
v___x_2291_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2284_, v_vs_2289_, v___x_2290_);
return v___x_2291_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1___boxed(lean_object* v_userName_2292_, lean_object* v_x_2293_){
_start:
{
lean_object* v_res_2294_; 
v_res_2294_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2292_, v_x_2293_);
lean_dec_ref(v_x_2293_);
lean_dec(v_userName_2292_);
return v_res_2294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_userName_2295_, lean_object* v_as_2296_, lean_object* v_i_2297_){
_start:
{
lean_object* v_res_2298_; 
v_res_2298_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2295_, v_as_2296_, v_i_2297_);
lean_dec_ref(v_as_2296_);
lean_dec(v_userName_2295_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(lean_object* v_userName_2299_, lean_object* v_t_2300_){
_start:
{
lean_object* v_root_2301_; lean_object* v_tail_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; 
v_root_2301_ = lean_ctor_get(v_t_2300_, 0);
v_tail_2302_ = lean_ctor_get(v_t_2300_, 1);
v___x_2303_ = lean_array_get_size(v_tail_2302_);
v___x_2304_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2299_, v_tail_2302_, v___x_2303_);
if (!lean_is_scalar(v___x_2304_))
{
return v___x_2304_;
}
else
{
lean_object* v___x_2305_; 
v___x_2305_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2299_, v_root_2301_);
return v___x_2305_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0___boxed(lean_object* v_userName_2306_, lean_object* v_t_2307_){
_start:
{
lean_object* v_res_2308_; 
v_res_2308_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(v_userName_2306_, v_t_2307_);
lean_dec_ref(v_t_2307_);
lean_dec(v_userName_2306_);
return v_res_2308_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f(lean_object* v_lctx_2309_, lean_object* v_userName_2310_){
_start:
{
lean_object* v_decls_2311_; lean_object* v___x_2312_; 
v_decls_2311_ = lean_ctor_get(v_lctx_2309_, 1);
v___x_2312_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(v_userName_2310_, v_decls_2311_);
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f___boxed(lean_object* v_lctx_2313_, lean_object* v_userName_2314_){
_start:
{
lean_object* v_res_2315_; 
v_res_2315_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2313_, v_userName_2314_);
lean_dec(v_userName_2314_);
lean_dec_ref(v_lctx_2313_);
return v_res_2315_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(lean_object* v_userName_2316_, lean_object* v_as_2317_, lean_object* v_i_2318_, lean_object* v_a_2319_){
_start:
{
lean_object* v___x_2320_; 
v___x_2320_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2316_, v_as_2317_, v_i_2318_);
return v___x_2320_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___boxed(lean_object* v_userName_2321_, lean_object* v_as_2322_, lean_object* v_i_2323_, lean_object* v_a_2324_){
_start:
{
lean_object* v_res_2325_; 
v_res_2325_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(v_userName_2321_, v_as_2322_, v_i_2323_, v_a_2324_);
lean_dec_ref(v_as_2322_);
lean_dec(v_userName_2321_);
return v_res_2325_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(lean_object* v_userName_2326_, lean_object* v_as_2327_, lean_object* v_i_2328_, lean_object* v_a_2329_){
_start:
{
lean_object* v___x_2330_; 
v___x_2330_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2326_, v_as_2327_, v_i_2328_);
return v___x_2330_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___boxed(lean_object* v_userName_2331_, lean_object* v_as_2332_, lean_object* v_i_2333_, lean_object* v_a_2334_){
_start:
{
lean_object* v_res_2335_; 
v_res_2335_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(v_userName_2331_, v_as_2332_, v_i_2333_, v_a_2334_);
lean_dec_ref(v_as_2332_);
lean_dec(v_userName_2331_);
return v_res_2335_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21(lean_object* v_lctx_2339_, lean_object* v_userName_2340_){
_start:
{
lean_object* v___x_2341_; 
v___x_2341_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2339_, v_userName_2340_);
if (!lean_is_scalar(v___x_2341_))
{
lean_object* v_val_2354_; 
lean_dec(v_userName_2340_);
v_val_2354_ = lean_ctor_get(v___x_2341_, 0);
lean_inc(v_val_2354_);
lean_dec_ref_known(v___x_2341_, 1);
return v_val_2354_;
}
else
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; uint8_t v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; 
v___x_2342_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_2343_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__0));
v___x_2344_ = lean_unsigned_to_nat(419u);
v___x_2345_ = lean_unsigned_to_nat(17u);
v___x_2346_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__1));
v___x_2347_ = 1;
v___x_2348_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_userName_2340_, v___x_2347_);
v___x_2349_ = lean_string_append(v___x_2346_, v___x_2348_);
lean_dec_ref(v___x_2348_);
v___x_2350_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__2));
v___x_2351_ = lean_string_append(v___x_2349_, v___x_2350_);
v___x_2352_ = l_mkPanicMessageWithDecl(v___x_2342_, v___x_2343_, v___x_2344_, v___x_2345_, v___x_2351_);
lean_dec_ref(v___x_2351_);
v___x_2353_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_2352_);
return v___x_2353_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21___boxed(lean_object* v_lctx_2355_, lean_object* v_userName_2356_){
_start:
{
lean_object* v_res_2357_; 
v_res_2357_ = l_Lean_LocalContext_getFromUserName_x21(v_lctx_2355_, v_userName_2356_);
lean_dec_ref(v_lctx_2355_);
return v_res_2357_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_usesUserName(lean_object* v_lctx_2358_, lean_object* v_userName_2359_){
_start:
{
lean_object* v___x_2360_; 
v___x_2360_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2358_, v_userName_2359_);
if (!lean_is_scalar(v___x_2360_))
{
uint8_t v___x_2362_; 
lean_dec_ref_known(v___x_2360_, 1);
v___x_2362_ = 1;
return v___x_2362_;
}
else
{
uint8_t v___x_2361_; 
v___x_2361_ = 0;
return v___x_2361_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_usesUserName___boxed(lean_object* v_lctx_2363_, lean_object* v_userName_2364_){
_start:
{
uint8_t v_res_2365_; lean_object* v_r_2366_; 
v_res_2365_ = l_Lean_LocalContext_usesUserName(v_lctx_2363_, v_userName_2364_);
lean_dec(v_userName_2364_);
lean_dec_ref(v_lctx_2363_);
v_r_2366_ = lean_box(v_res_2365_);
return v_r_2366_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(lean_object* v_lctx_2367_, lean_object* v_suggestion_2368_, lean_object* v_i_2369_){
_start:
{
lean_object* v_curr_2370_; uint8_t v___x_2371_; 
lean_inc(v_i_2369_);
lean_inc(v_suggestion_2368_);
v_curr_2370_ = lean_name_append_index_after(v_suggestion_2368_, v_i_2369_);
v___x_2371_ = l_Lean_LocalContext_usesUserName(v_lctx_2367_, v_curr_2370_);
if (v___x_2371_ == 0)
{
lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; 
lean_dec(v_suggestion_2368_);
v___x_2372_ = lean_unsigned_to_nat(1u);
v___x_2373_ = lean_nat_add(v_i_2369_, v___x_2372_);
lean_dec(v_i_2369_);
v___x_2374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2374_, 0, v_curr_2370_);
lean_ctor_set(v___x_2374_, 1, v___x_2373_);
return v___x_2374_;
}
else
{
lean_object* v___x_2375_; lean_object* v___x_2376_; 
lean_dec(v_curr_2370_);
v___x_2375_ = lean_unsigned_to_nat(1u);
v___x_2376_ = lean_nat_add(v_i_2369_, v___x_2375_);
lean_dec(v_i_2369_);
v_i_2369_ = v___x_2376_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux___boxed(lean_object* v_lctx_2378_, lean_object* v_suggestion_2379_, lean_object* v_i_2380_){
_start:
{
lean_object* v_res_2381_; 
v_res_2381_ = l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(v_lctx_2378_, v_suggestion_2379_, v_i_2380_);
lean_dec_ref(v_lctx_2378_);
return v_res_2381_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName(lean_object* v_lctx_2382_, lean_object* v_suggestion_2383_){
_start:
{
lean_object* v_suggestion_2384_; uint8_t v___x_2385_; 
v_suggestion_2384_ = l_Lean_Name_eraseMacroScopes(v_suggestion_2383_);
v___x_2385_ = l_Lean_LocalContext_usesUserName(v_lctx_2382_, v_suggestion_2384_);
if (v___x_2385_ == 0)
{
return v_suggestion_2384_;
}
else
{
lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v_fst_2388_; 
v___x_2386_ = lean_unsigned_to_nat(1u);
v___x_2387_ = l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(v_lctx_2382_, v_suggestion_2384_, v___x_2386_);
v_fst_2388_ = lean_ctor_get(v___x_2387_, 0);
lean_inc(v_fst_2388_);
lean_dec_ref(v___x_2387_);
return v_fst_2388_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName___boxed(lean_object* v_lctx_2389_, lean_object* v_suggestion_2390_){
_start:
{
lean_object* v_res_2391_; 
v_res_2391_ = l_Lean_LocalContext_getUnusedName(v_lctx_2389_, v_suggestion_2390_);
lean_dec(v_suggestion_2390_);
lean_dec_ref(v_lctx_2389_);
return v_res_2391_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl(lean_object* v_lctx_2392_){
_start:
{
lean_object* v_decls_2393_; lean_object* v_size_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; uint8_t v___x_2398_; 
v_decls_2393_ = lean_ctor_get(v_lctx_2392_, 1);
v_size_2394_ = lean_ctor_get(v_decls_2393_, 2);
v___x_2395_ = lean_box(0);
v___x_2396_ = lean_unsigned_to_nat(1u);
v___x_2397_ = lean_nat_sub(v_size_2394_, v___x_2396_);
v___x_2398_ = lean_nat_dec_lt(v___x_2397_, v_size_2394_);
if (v___x_2398_ == 0)
{
lean_object* v___x_2399_; 
lean_dec(v___x_2397_);
v___x_2399_ = l_outOfBounds___redArg(v___x_2395_);
return v___x_2399_;
}
else
{
lean_object* v___x_2400_; 
v___x_2400_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2395_, v_decls_2393_, v___x_2397_);
lean_dec(v___x_2397_);
return v___x_2400_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl___boxed(lean_object* v_lctx_2401_){
_start:
{
lean_object* v_res_2402_; 
v_res_2402_ = l_Lean_LocalContext_lastDecl(v_lctx_2401_);
lean_dec_ref(v_lctx_2401_);
return v_res_2402_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName(lean_object* v_lctx_2403_, lean_object* v_fvarId_2404_, lean_object* v_userName_2405_){
_start:
{
lean_object* v_fvarIdToDecl_2406_; lean_object* v_decls_2407_; lean_object* v_auxDeclToFullName_2408_; lean_object* v_decl_2409_; lean_object* v___x_2411_; uint8_t v_isShared_2412_; uint8_t v_isSharedCheck_2427_; 
v_fvarIdToDecl_2406_ = lean_ctor_get(v_lctx_2403_, 0);
lean_inc_ref(v_fvarIdToDecl_2406_);
v_decls_2407_ = lean_ctor_get(v_lctx_2403_, 1);
lean_inc_ref(v_decls_2407_);
v_auxDeclToFullName_2408_ = lean_ctor_get(v_lctx_2403_, 2);
lean_inc(v_auxDeclToFullName_2408_);
v_decl_2409_ = l_Lean_LocalContext_get_x21(v_lctx_2403_, v_fvarId_2404_);
v_isSharedCheck_2427_ = !lean_is_exclusive(v_lctx_2403_);
if (v_isSharedCheck_2427_ == 0)
{
lean_object* v_unused_2428_; lean_object* v_unused_2429_; lean_object* v_unused_2430_; 
v_unused_2428_ = lean_ctor_get(v_lctx_2403_, 2);
lean_dec(v_unused_2428_);
v_unused_2429_ = lean_ctor_get(v_lctx_2403_, 1);
lean_dec(v_unused_2429_);
v_unused_2430_ = lean_ctor_get(v_lctx_2403_, 0);
lean_dec(v_unused_2430_);
v___x_2411_ = v_lctx_2403_;
v_isShared_2412_ = v_isSharedCheck_2427_;
goto v_resetjp_2410_;
}
else
{
lean_dec(v_lctx_2403_);
v___x_2411_ = lean_box(0);
v_isShared_2412_ = v_isSharedCheck_2427_;
goto v_resetjp_2410_;
}
v_resetjp_2410_:
{
lean_object* v_decl_2413_; lean_object* v___y_2415_; lean_object* v___y_2416_; lean_object* v___y_2423_; lean_object* v_fvarId_2426_; 
v_decl_2413_ = l_Lean_LocalDecl_setUserName(v_decl_2409_, v_userName_2405_);
v_fvarId_2426_ = lean_ctor_get(v_decl_2413_, 1);
lean_inc(v_fvarId_2426_);
v___y_2423_ = v_fvarId_2426_;
goto v___jp_2422_;
v___jp_2414_:
{
lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2420_; 
v___x_2417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2417_, 0, v_decl_2413_);
v___x_2418_ = l_Lean_PersistentArray_set___redArg(v_decls_2407_, v___y_2416_, v___x_2417_);
lean_dec(v___y_2416_);
if (v_isShared_2412_ == 0)
{
lean_ctor_set(v___x_2411_, 1, v___x_2418_);
lean_ctor_set(v___x_2411_, 0, v___y_2415_);
v___x_2420_ = v___x_2411_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2421_; 
v_reuseFailAlloc_2421_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2421_, 0, v___y_2415_);
lean_ctor_set(v_reuseFailAlloc_2421_, 1, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2421_, 2, v_auxDeclToFullName_2408_);
v___x_2420_ = v_reuseFailAlloc_2421_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
return v___x_2420_;
}
}
v___jp_2422_:
{
lean_object* v___x_2424_; lean_object* v_index_2425_; 
lean_inc_ref(v_decl_2413_);
v___x_2424_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2406_, v___y_2423_, v_decl_2413_);
v_index_2425_ = lean_ctor_get(v_decl_2413_, 0);
lean_inc(v_index_2425_);
v___y_2415_ = v___x_2424_;
v___y_2416_ = v_index_2425_;
goto v___jp_2414_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName___boxed(lean_object* v_lctx_2431_, lean_object* v_fvarId_2432_, lean_object* v_userName_2433_){
_start:
{
lean_object* v_res_2434_; 
v_res_2434_ = l_Lean_LocalContext_setUserName(v_lctx_2431_, v_fvarId_2432_, v_userName_2433_);
lean_dec(v_fvarId_2432_);
return v_res_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName(lean_object* v_lctx_2435_, lean_object* v_fromName_2436_, lean_object* v_toName_2437_){
_start:
{
lean_object* v_fvarIdToDecl_2438_; lean_object* v_decls_2439_; lean_object* v_auxDeclToFullName_2440_; lean_object* v___x_2441_; 
v_fvarIdToDecl_2438_ = lean_ctor_get(v_lctx_2435_, 0);
v_decls_2439_ = lean_ctor_get(v_lctx_2435_, 1);
v_auxDeclToFullName_2440_ = lean_ctor_get(v_lctx_2435_, 2);
v___x_2441_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2435_, v_fromName_2436_);
if (!lean_is_scalar(v___x_2441_))
{
lean_object* v___x_2443_; uint8_t v_isShared_2444_; uint8_t v_isSharedCheck_2466_; 
lean_inc(v_auxDeclToFullName_2440_);
lean_inc_ref(v_decls_2439_);
lean_inc_ref(v_fvarIdToDecl_2438_);
v_isSharedCheck_2466_ = !lean_is_exclusive(v_lctx_2435_);
if (v_isSharedCheck_2466_ == 0)
{
lean_object* v_unused_2467_; lean_object* v_unused_2468_; lean_object* v_unused_2469_; 
v_unused_2467_ = lean_ctor_get(v_lctx_2435_, 2);
lean_dec(v_unused_2467_);
v_unused_2468_ = lean_ctor_get(v_lctx_2435_, 1);
lean_dec(v_unused_2468_);
v_unused_2469_ = lean_ctor_get(v_lctx_2435_, 0);
lean_dec(v_unused_2469_);
v___x_2443_ = v_lctx_2435_;
v_isShared_2444_ = v_isSharedCheck_2466_;
goto v_resetjp_2442_;
}
else
{
lean_dec(v_lctx_2435_);
v___x_2443_ = lean_box(0);
v_isShared_2444_ = v_isSharedCheck_2466_;
goto v_resetjp_2442_;
}
v_resetjp_2442_:
{
lean_object* v_val_2445_; lean_object* v___x_2447_; uint8_t v_isShared_2448_; uint8_t v_isSharedCheck_2465_; 
v_val_2445_ = lean_ctor_get(v___x_2441_, 0);
v_isSharedCheck_2465_ = !lean_is_exclusive(v___x_2441_);
if (v_isSharedCheck_2465_ == 0)
{
v___x_2447_ = v___x_2441_;
v_isShared_2448_ = v_isSharedCheck_2465_;
goto v_resetjp_2446_;
}
else
{
lean_inc(v_val_2445_);
lean_dec(v___x_2441_);
v___x_2447_ = lean_box(0);
v_isShared_2448_ = v_isSharedCheck_2465_;
goto v_resetjp_2446_;
}
v_resetjp_2446_:
{
lean_object* v_decl_2449_; lean_object* v___y_2451_; lean_object* v___y_2452_; lean_object* v___y_2461_; lean_object* v_fvarId_2464_; 
v_decl_2449_ = l_Lean_LocalDecl_setUserName(v_val_2445_, v_toName_2437_);
v_fvarId_2464_ = lean_ctor_get(v_decl_2449_, 1);
lean_inc(v_fvarId_2464_);
v___y_2461_ = v_fvarId_2464_;
goto v___jp_2460_;
v___jp_2450_:
{
lean_object* v___x_2454_; 
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 0, v_decl_2449_);
v___x_2454_ = v___x_2447_;
goto v_reusejp_2453_;
}
else
{
lean_object* v_reuseFailAlloc_2459_; 
v_reuseFailAlloc_2459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2459_, 0, v_decl_2449_);
v___x_2454_ = v_reuseFailAlloc_2459_;
goto v_reusejp_2453_;
}
v_reusejp_2453_:
{
lean_object* v___x_2455_; lean_object* v___x_2457_; 
v___x_2455_ = l_Lean_PersistentArray_set___redArg(v_decls_2439_, v___y_2452_, v___x_2454_);
lean_dec(v___y_2452_);
if (v_isShared_2444_ == 0)
{
lean_ctor_set(v___x_2443_, 1, v___x_2455_);
lean_ctor_set(v___x_2443_, 0, v___y_2451_);
v___x_2457_ = v___x_2443_;
goto v_reusejp_2456_;
}
else
{
lean_object* v_reuseFailAlloc_2458_; 
v_reuseFailAlloc_2458_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2458_, 0, v___y_2451_);
lean_ctor_set(v_reuseFailAlloc_2458_, 1, v___x_2455_);
lean_ctor_set(v_reuseFailAlloc_2458_, 2, v_auxDeclToFullName_2440_);
v___x_2457_ = v_reuseFailAlloc_2458_;
goto v_reusejp_2456_;
}
v_reusejp_2456_:
{
return v___x_2457_;
}
}
}
v___jp_2460_:
{
lean_object* v___x_2462_; lean_object* v_index_2463_; 
lean_inc_ref(v_decl_2449_);
v___x_2462_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2438_, v___y_2461_, v_decl_2449_);
v_index_2463_ = lean_ctor_get(v_decl_2449_, 0);
lean_inc(v_index_2463_);
v___y_2451_ = v___x_2462_;
v___y_2452_ = v_index_2463_;
goto v___jp_2450_;
}
}
}
}
else
{
lean_dec(v_toName_2437_);
return v_lctx_2435_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName___boxed(lean_object* v_lctx_2470_, lean_object* v_fromName_2471_, lean_object* v_toName_2472_){
_start:
{
lean_object* v_res_2473_; 
v_res_2473_ = l_Lean_LocalContext_renameUserName(v_lctx_2470_, v_fromName_2471_, v_toName_2472_);
lean_dec(v_fromName_2471_);
return v_res_2473_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl(lean_object* v_lctx_2476_, lean_object* v_fvarId_2477_, lean_object* v_f_2478_){
_start:
{
lean_object* v_fvarIdToDecl_2479_; lean_object* v_decls_2480_; lean_object* v_auxDeclToFullName_2481_; lean_object* v___x_2482_; 
v_fvarIdToDecl_2479_ = lean_ctor_get(v_lctx_2476_, 0);
v_decls_2480_ = lean_ctor_get(v_lctx_2476_, 1);
v_auxDeclToFullName_2481_ = lean_ctor_get(v_lctx_2476_, 2);
v___x_2482_ = lean_local_ctx_find(v_lctx_2476_, v_fvarId_2477_);
if (!lean_is_scalar(v___x_2482_))
{
lean_object* v___x_2484_; uint8_t v_isShared_2485_; uint8_t v_isSharedCheck_2509_; 
lean_inc(v_auxDeclToFullName_2481_);
lean_inc_ref(v_decls_2480_);
lean_inc_ref(v_fvarIdToDecl_2479_);
v_isSharedCheck_2509_ = !lean_is_exclusive(v_lctx_2476_);
if (v_isSharedCheck_2509_ == 0)
{
lean_object* v_unused_2510_; lean_object* v_unused_2511_; lean_object* v_unused_2512_; 
v_unused_2510_ = lean_ctor_get(v_lctx_2476_, 2);
lean_dec(v_unused_2510_);
v_unused_2511_ = lean_ctor_get(v_lctx_2476_, 1);
lean_dec(v_unused_2511_);
v_unused_2512_ = lean_ctor_get(v_lctx_2476_, 0);
lean_dec(v_unused_2512_);
v___x_2484_ = v_lctx_2476_;
v_isShared_2485_ = v_isSharedCheck_2509_;
goto v_resetjp_2483_;
}
else
{
lean_dec(v_lctx_2476_);
v___x_2484_ = lean_box(0);
v_isShared_2485_ = v_isSharedCheck_2509_;
goto v_resetjp_2483_;
}
v_resetjp_2483_:
{
lean_object* v_val_2486_; lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2508_; 
v_val_2486_ = lean_ctor_get(v___x_2482_, 0);
v_isSharedCheck_2508_ = !lean_is_exclusive(v___x_2482_);
if (v_isSharedCheck_2508_ == 0)
{
v___x_2488_ = v___x_2482_;
v_isShared_2489_ = v_isSharedCheck_2508_;
goto v_resetjp_2487_;
}
else
{
lean_inc(v_val_2486_);
lean_dec(v___x_2482_);
v___x_2488_ = lean_box(0);
v_isShared_2489_ = v_isSharedCheck_2508_;
goto v_resetjp_2487_;
}
v_resetjp_2487_:
{
lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v_decl_2492_; lean_object* v___y_2494_; lean_object* v___y_2495_; lean_object* v___y_2504_; lean_object* v_fvarId_2507_; 
v___x_2490_ = ((lean_object*)(l_Lean_LocalContext_modifyLocalDecl___closed__0));
v___x_2491_ = ((lean_object*)(l_Lean_LocalContext_modifyLocalDecl___closed__1));
v_decl_2492_ = lean_apply_1(v_f_2478_, v_val_2486_);
v_fvarId_2507_ = lean_ctor_get(v_decl_2492_, 1);
lean_inc(v_fvarId_2507_);
v___y_2504_ = v_fvarId_2507_;
goto v___jp_2503_;
v___jp_2493_:
{
lean_object* v___x_2497_; 
if (v_isShared_2489_ == 0)
{
lean_ctor_set(v___x_2488_, 0, v_decl_2492_);
v___x_2497_ = v___x_2488_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v_decl_2492_);
v___x_2497_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2496_;
}
v_reusejp_2496_:
{
lean_object* v___x_2498_; lean_object* v___x_2500_; 
v___x_2498_ = l_Lean_PersistentArray_set___redArg(v_decls_2480_, v___y_2495_, v___x_2497_);
lean_dec(v___y_2495_);
if (v_isShared_2485_ == 0)
{
lean_ctor_set(v___x_2484_, 1, v___x_2498_);
lean_ctor_set(v___x_2484_, 0, v___y_2494_);
v___x_2500_ = v___x_2484_;
goto v_reusejp_2499_;
}
else
{
lean_object* v_reuseFailAlloc_2501_; 
v_reuseFailAlloc_2501_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2501_, 0, v___y_2494_);
lean_ctor_set(v_reuseFailAlloc_2501_, 1, v___x_2498_);
lean_ctor_set(v_reuseFailAlloc_2501_, 2, v_auxDeclToFullName_2481_);
v___x_2500_ = v_reuseFailAlloc_2501_;
goto v_reusejp_2499_;
}
v_reusejp_2499_:
{
return v___x_2500_;
}
}
}
v___jp_2503_:
{
lean_object* v___x_2505_; lean_object* v_index_2506_; 
lean_inc_ref(v_decl_2492_);
v___x_2505_ = l_Lean_PersistentHashMap_insert___redArg(v___x_2490_, v___x_2491_, v_fvarIdToDecl_2479_, v___y_2504_, v_decl_2492_);
v_index_2506_ = lean_ctor_get(v_decl_2492_, 0);
lean_inc(v_index_2506_);
v___y_2494_ = v___x_2505_;
v___y_2495_ = v_index_2506_;
goto v___jp_2493_;
}
}
}
}
else
{
lean_dec_ref(v_f_2478_);
return v_lctx_2476_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl___boxed(lean_object* v_lctx_2513_, lean_object* v_fvarId_2514_, lean_object* v_f_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l_Lean_LocalContext_modifyLocalDecl(v_lctx_2513_, v_fvarId_2514_, v_f_2515_);
lean_dec(v_fvarId_2514_);
return v_res_2516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(lean_object* v_f_2517_, lean_object* v_as_2518_, size_t v_i_2519_, size_t v_stop_2520_, lean_object* v_b_2521_){
_start:
{
lean_object* v___y_2523_; uint8_t v___x_2527_; 
v___x_2527_ = lean_usize_dec_eq(v_i_2519_, v_stop_2520_);
if (v___x_2527_ == 0)
{
lean_object* v___x_2528_; 
v___x_2528_ = lean_array_uget(v_as_2518_, v_i_2519_);
if (!lean_is_scalar(v___x_2528_))
{
lean_object* v_val_2529_; lean_object* v___x_2531_; uint8_t v_isShared_2532_; uint8_t v_isSharedCheck_2556_; 
v_val_2529_ = lean_ctor_get(v___x_2528_, 0);
v_isSharedCheck_2556_ = !lean_is_exclusive(v___x_2528_);
if (v_isSharedCheck_2556_ == 0)
{
v___x_2531_ = v___x_2528_;
v_isShared_2532_ = v_isSharedCheck_2556_;
goto v_resetjp_2530_;
}
else
{
lean_inc(v_val_2529_);
lean_dec(v___x_2528_);
v___x_2531_ = lean_box(0);
v_isShared_2532_ = v_isSharedCheck_2556_;
goto v_resetjp_2530_;
}
v_resetjp_2530_:
{
lean_object* v_fvarIdToDecl_2533_; lean_object* v_decls_2534_; lean_object* v_auxDeclToFullName_2535_; lean_object* v___x_2537_; uint8_t v_isShared_2538_; uint8_t v_isSharedCheck_2555_; 
v_fvarIdToDecl_2533_ = lean_ctor_get(v_b_2521_, 0);
v_decls_2534_ = lean_ctor_get(v_b_2521_, 1);
v_auxDeclToFullName_2535_ = lean_ctor_get(v_b_2521_, 2);
v_isSharedCheck_2555_ = !lean_is_exclusive(v_b_2521_);
if (v_isSharedCheck_2555_ == 0)
{
v___x_2537_ = v_b_2521_;
v_isShared_2538_ = v_isSharedCheck_2555_;
goto v_resetjp_2536_;
}
else
{
lean_inc(v_auxDeclToFullName_2535_);
lean_inc(v_decls_2534_);
lean_inc(v_fvarIdToDecl_2533_);
lean_dec(v_b_2521_);
v___x_2537_ = lean_box(0);
v_isShared_2538_ = v_isSharedCheck_2555_;
goto v_resetjp_2536_;
}
v_resetjp_2536_:
{
lean_object* v_decl_2539_; lean_object* v___y_2541_; lean_object* v___y_2542_; lean_object* v___y_2551_; lean_object* v_fvarId_2554_; 
lean_inc_ref(v_f_2517_);
v_decl_2539_ = lean_apply_1(v_f_2517_, v_val_2529_);
v_fvarId_2554_ = lean_ctor_get(v_decl_2539_, 1);
lean_inc(v_fvarId_2554_);
v___y_2551_ = v_fvarId_2554_;
goto v___jp_2550_;
v___jp_2540_:
{
lean_object* v___x_2544_; 
if (v_isShared_2532_ == 0)
{
lean_ctor_set(v___x_2531_, 0, v_decl_2539_);
v___x_2544_ = v___x_2531_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2549_; 
v_reuseFailAlloc_2549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2549_, 0, v_decl_2539_);
v___x_2544_ = v_reuseFailAlloc_2549_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
lean_object* v___x_2545_; lean_object* v___x_2547_; 
v___x_2545_ = l_Lean_PersistentArray_set___redArg(v_decls_2534_, v___y_2542_, v___x_2544_);
lean_dec(v___y_2542_);
if (v_isShared_2538_ == 0)
{
lean_ctor_set(v___x_2537_, 1, v___x_2545_);
lean_ctor_set(v___x_2537_, 0, v___y_2541_);
v___x_2547_ = v___x_2537_;
goto v_reusejp_2546_;
}
else
{
lean_object* v_reuseFailAlloc_2548_; 
v_reuseFailAlloc_2548_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2548_, 0, v___y_2541_);
lean_ctor_set(v_reuseFailAlloc_2548_, 1, v___x_2545_);
lean_ctor_set(v_reuseFailAlloc_2548_, 2, v_auxDeclToFullName_2535_);
v___x_2547_ = v_reuseFailAlloc_2548_;
goto v_reusejp_2546_;
}
v_reusejp_2546_:
{
v___y_2523_ = v___x_2547_;
goto v___jp_2522_;
}
}
}
v___jp_2550_:
{
lean_object* v___x_2552_; lean_object* v_index_2553_; 
lean_inc_ref(v_decl_2539_);
v___x_2552_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2533_, v___y_2551_, v_decl_2539_);
v_index_2553_ = lean_ctor_get(v_decl_2539_, 0);
lean_inc(v_index_2553_);
v___y_2541_ = v___x_2552_;
v___y_2542_ = v_index_2553_;
goto v___jp_2540_;
}
}
}
}
else
{
v___y_2523_ = v_b_2521_;
goto v___jp_2522_;
}
}
else
{
lean_dec_ref(v_f_2517_);
return v_b_2521_;
}
v___jp_2522_:
{
size_t v___x_2524_; size_t v___x_2525_; 
v___x_2524_ = ((size_t)1ULL);
v___x_2525_ = lean_usize_add(v_i_2519_, v___x_2524_);
v_i_2519_ = v___x_2525_;
v_b_2521_ = v___y_2523_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1___boxed(lean_object* v_f_2557_, lean_object* v_as_2558_, lean_object* v_i_2559_, lean_object* v_stop_2560_, lean_object* v_b_2561_){
_start:
{
size_t v_i_boxed_2562_; size_t v_stop_boxed_2563_; lean_object* v_res_2564_; 
v_i_boxed_2562_ = lean_unbox_usize(v_i_2559_);
lean_dec(v_i_2559_);
v_stop_boxed_2563_ = lean_unbox_usize(v_stop_2560_);
lean_dec(v_stop_2560_);
v_res_2564_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2557_, v_as_2558_, v_i_boxed_2562_, v_stop_boxed_2563_, v_b_2561_);
lean_dec_ref(v_as_2558_);
return v_res_2564_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(lean_object* v_f_2565_, lean_object* v_x_2566_, lean_object* v_x_2567_){
_start:
{
if (lean_ptr_tag(v_x_2566_) == 0)
{
lean_object* v_cs_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; uint8_t v___x_2571_; 
v_cs_2568_ = lean_ctor_get(v_x_2566_, 0);
v___x_2569_ = lean_unsigned_to_nat(0u);
v___x_2570_ = lean_array_get_size(v_cs_2568_);
v___x_2571_ = lean_nat_dec_lt(v___x_2569_, v___x_2570_);
if (v___x_2571_ == 0)
{
lean_dec_ref(v_f_2565_);
return v_x_2567_;
}
else
{
size_t v___x_2572_; size_t v___x_2573_; lean_object* v___x_2574_; 
v___x_2572_ = ((size_t)0ULL);
v___x_2573_ = lean_usize_of_nat(v___x_2570_);
v___x_2574_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2565_, v_cs_2568_, v___x_2572_, v___x_2573_, v_x_2567_);
return v___x_2574_;
}
}
else
{
lean_object* v_vs_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; uint8_t v___x_2578_; 
v_vs_2575_ = lean_ctor_get(v_x_2566_, 0);
v___x_2576_ = lean_unsigned_to_nat(0u);
v___x_2577_ = lean_array_get_size(v_vs_2575_);
v___x_2578_ = lean_nat_dec_lt(v___x_2576_, v___x_2577_);
if (v___x_2578_ == 0)
{
lean_dec_ref(v_f_2565_);
return v_x_2567_;
}
else
{
size_t v___x_2579_; size_t v___x_2580_; lean_object* v___x_2581_; 
v___x_2579_ = ((size_t)0ULL);
v___x_2580_ = lean_usize_of_nat(v___x_2577_);
v___x_2581_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2565_, v_vs_2575_, v___x_2579_, v___x_2580_, v_x_2567_);
return v___x_2581_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(lean_object* v_f_2582_, lean_object* v_as_2583_, size_t v_i_2584_, size_t v_stop_2585_, lean_object* v_b_2586_){
_start:
{
uint8_t v___x_2587_; 
v___x_2587_ = lean_usize_dec_eq(v_i_2584_, v_stop_2585_);
if (v___x_2587_ == 0)
{
lean_object* v___x_2588_; lean_object* v___x_2589_; size_t v___x_2590_; size_t v___x_2591_; 
v___x_2588_ = lean_array_uget_borrowed(v_as_2583_, v_i_2584_);
lean_inc_ref(v_f_2582_);
v___x_2589_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2582_, v___x_2588_, v_b_2586_);
v___x_2590_ = ((size_t)1ULL);
v___x_2591_ = lean_usize_add(v_i_2584_, v___x_2590_);
v_i_2584_ = v___x_2591_;
v_b_2586_ = v___x_2589_;
goto _start;
}
else
{
lean_dec_ref(v_f_2582_);
return v_b_2586_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1___boxed(lean_object* v_f_2593_, lean_object* v_as_2594_, lean_object* v_i_2595_, lean_object* v_stop_2596_, lean_object* v_b_2597_){
_start:
{
size_t v_i_boxed_2598_; size_t v_stop_boxed_2599_; lean_object* v_res_2600_; 
v_i_boxed_2598_ = lean_unbox_usize(v_i_2595_);
lean_dec(v_i_2595_);
v_stop_boxed_2599_ = lean_unbox_usize(v_stop_2596_);
lean_dec(v_stop_2596_);
v_res_2600_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2593_, v_as_2594_, v_i_boxed_2598_, v_stop_boxed_2599_, v_b_2597_);
lean_dec_ref(v_as_2594_);
return v_res_2600_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2___boxed(lean_object* v_f_2601_, lean_object* v_x_2602_, lean_object* v_x_2603_){
_start:
{
lean_object* v_res_2604_; 
v_res_2604_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2601_, v_x_2602_, v_x_2603_);
lean_dec_ref(v_x_2602_);
return v_res_2604_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(lean_object* v_f_2605_, lean_object* v_x_2606_, size_t v_x_2607_, size_t v_x_2608_, lean_object* v_x_2609_){
_start:
{
if (lean_ptr_tag(v_x_2606_) == 0)
{
lean_object* v_cs_2610_; lean_object* v___x_2611_; size_t v___x_2612_; lean_object* v_j_2613_; lean_object* v___x_2614_; size_t v___x_2615_; size_t v___x_2616_; size_t v___x_2617_; size_t v___x_2618_; size_t v___x_2619_; size_t v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; uint8_t v___x_2625_; 
v_cs_2610_ = lean_ctor_get(v_x_2606_, 0);
v___x_2611_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_2612_ = lean_usize_shift_right(v_x_2607_, v_x_2608_);
v_j_2613_ = lean_usize_to_nat(v___x_2612_);
v___x_2614_ = lean_array_get_borrowed(v___x_2611_, v_cs_2610_, v_j_2613_);
v___x_2615_ = ((size_t)1ULL);
v___x_2616_ = lean_usize_shift_left(v___x_2615_, v_x_2608_);
v___x_2617_ = lean_usize_sub(v___x_2616_, v___x_2615_);
v___x_2618_ = lean_usize_land(v_x_2607_, v___x_2617_);
v___x_2619_ = ((size_t)5ULL);
v___x_2620_ = lean_usize_sub(v_x_2608_, v___x_2619_);
lean_inc_ref(v_f_2605_);
v___x_2621_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2605_, v___x_2614_, v___x_2618_, v___x_2620_, v_x_2609_);
v___x_2622_ = lean_unsigned_to_nat(1u);
v___x_2623_ = lean_nat_add(v_j_2613_, v___x_2622_);
lean_dec(v_j_2613_);
v___x_2624_ = lean_array_get_size(v_cs_2610_);
v___x_2625_ = lean_nat_dec_lt(v___x_2623_, v___x_2624_);
if (v___x_2625_ == 0)
{
lean_dec(v___x_2623_);
lean_dec_ref(v_f_2605_);
return v___x_2621_;
}
else
{
size_t v___x_2626_; size_t v___x_2627_; lean_object* v___x_2628_; 
v___x_2626_ = lean_usize_of_nat(v___x_2623_);
lean_dec(v___x_2623_);
v___x_2627_ = lean_usize_of_nat(v___x_2624_);
v___x_2628_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2605_, v_cs_2610_, v___x_2626_, v___x_2627_, v___x_2621_);
return v___x_2628_;
}
}
else
{
lean_object* v_vs_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; uint8_t v___x_2632_; 
v_vs_2629_ = lean_ctor_get(v_x_2606_, 0);
v___x_2630_ = lean_usize_to_nat(v_x_2607_);
v___x_2631_ = lean_array_get_size(v_vs_2629_);
v___x_2632_ = lean_nat_dec_lt(v___x_2630_, v___x_2631_);
if (v___x_2632_ == 0)
{
lean_dec(v___x_2630_);
lean_dec_ref(v_f_2605_);
return v_x_2609_;
}
else
{
size_t v___x_2633_; size_t v___x_2634_; lean_object* v___x_2635_; 
v___x_2633_ = lean_usize_of_nat(v___x_2630_);
lean_dec(v___x_2630_);
v___x_2634_ = lean_usize_of_nat(v___x_2631_);
v___x_2635_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2605_, v_vs_2629_, v___x_2633_, v___x_2634_, v_x_2609_);
return v___x_2635_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0___boxed(lean_object* v_f_2636_, lean_object* v_x_2637_, lean_object* v_x_2638_, lean_object* v_x_2639_, lean_object* v_x_2640_){
_start:
{
size_t v_x_1046__boxed_2641_; size_t v_x_1047__boxed_2642_; lean_object* v_res_2643_; 
v_x_1046__boxed_2641_ = lean_unbox_usize(v_x_2638_);
lean_dec(v_x_2638_);
v_x_1047__boxed_2642_ = lean_unbox_usize(v_x_2639_);
lean_dec(v_x_2639_);
v_res_2643_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2636_, v_x_2637_, v_x_1046__boxed_2641_, v_x_1047__boxed_2642_, v_x_2640_);
lean_dec_ref(v_x_2637_);
return v_res_2643_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(lean_object* v_f_2644_, lean_object* v_t_2645_, lean_object* v_init_2646_, lean_object* v_start_2647_){
_start:
{
lean_object* v___x_2648_; uint8_t v___x_2649_; 
v___x_2648_ = lean_unsigned_to_nat(0u);
v___x_2649_ = lean_nat_dec_eq(v_start_2647_, v___x_2648_);
if (v___x_2649_ == 0)
{
lean_object* v_root_2650_; lean_object* v_tail_2651_; size_t v_shift_2652_; lean_object* v_tailOff_2653_; uint8_t v___x_2654_; 
v_root_2650_ = lean_ctor_get(v_t_2645_, 0);
v_tail_2651_ = lean_ctor_get(v_t_2645_, 1);
v_shift_2652_ = lean_ctor_get_usize(v_t_2645_, 4);
v_tailOff_2653_ = lean_ctor_get(v_t_2645_, 3);
v___x_2654_ = lean_nat_dec_le(v_tailOff_2653_, v_start_2647_);
if (v___x_2654_ == 0)
{
size_t v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; uint8_t v___x_2658_; 
v___x_2655_ = lean_usize_of_nat(v_start_2647_);
lean_inc_ref(v_f_2644_);
v___x_2656_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2644_, v_root_2650_, v___x_2655_, v_shift_2652_, v_init_2646_);
v___x_2657_ = lean_array_get_size(v_tail_2651_);
v___x_2658_ = lean_nat_dec_lt(v___x_2648_, v___x_2657_);
if (v___x_2658_ == 0)
{
lean_dec_ref(v_f_2644_);
return v___x_2656_;
}
else
{
size_t v___x_2659_; size_t v___x_2660_; lean_object* v___x_2661_; 
v___x_2659_ = ((size_t)0ULL);
v___x_2660_ = lean_usize_of_nat(v___x_2657_);
v___x_2661_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2644_, v_tail_2651_, v___x_2659_, v___x_2660_, v___x_2656_);
return v___x_2661_;
}
}
else
{
lean_object* v___x_2662_; lean_object* v___x_2663_; uint8_t v___x_2664_; 
v___x_2662_ = lean_nat_sub(v_start_2647_, v_tailOff_2653_);
v___x_2663_ = lean_array_get_size(v_tail_2651_);
v___x_2664_ = lean_nat_dec_lt(v___x_2662_, v___x_2663_);
if (v___x_2664_ == 0)
{
lean_dec(v___x_2662_);
lean_dec_ref(v_f_2644_);
return v_init_2646_;
}
else
{
size_t v___x_2665_; size_t v___x_2666_; lean_object* v___x_2667_; 
v___x_2665_ = lean_usize_of_nat(v___x_2662_);
lean_dec(v___x_2662_);
v___x_2666_ = lean_usize_of_nat(v___x_2663_);
v___x_2667_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2644_, v_tail_2651_, v___x_2665_, v___x_2666_, v_init_2646_);
return v___x_2667_;
}
}
}
else
{
lean_object* v_root_2668_; lean_object* v_tail_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; uint8_t v___x_2672_; 
v_root_2668_ = lean_ctor_get(v_t_2645_, 0);
v_tail_2669_ = lean_ctor_get(v_t_2645_, 1);
lean_inc_ref(v_f_2644_);
v___x_2670_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2644_, v_root_2668_, v_init_2646_);
v___x_2671_ = lean_array_get_size(v_tail_2669_);
v___x_2672_ = lean_nat_dec_lt(v___x_2648_, v___x_2671_);
if (v___x_2672_ == 0)
{
lean_dec_ref(v_f_2644_);
return v___x_2670_;
}
else
{
size_t v___x_2673_; size_t v___x_2674_; lean_object* v___x_2675_; 
v___x_2673_ = ((size_t)0ULL);
v___x_2674_ = lean_usize_of_nat(v___x_2671_);
v___x_2675_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2644_, v_tail_2669_, v___x_2673_, v___x_2674_, v___x_2670_);
return v___x_2675_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0___boxed(lean_object* v_f_2676_, lean_object* v_t_2677_, lean_object* v_init_2678_, lean_object* v_start_2679_){
_start:
{
lean_object* v_res_2680_; 
v_res_2680_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(v_f_2676_, v_t_2677_, v_init_2678_, v_start_2679_);
lean_dec(v_start_2679_);
lean_dec_ref(v_t_2677_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecls(lean_object* v_lctx_2681_, lean_object* v_f_2682_){
_start:
{
lean_object* v_decls_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; 
v_decls_2683_ = lean_ctor_get(v_lctx_2681_, 1);
lean_inc_ref(v_decls_2683_);
v___x_2684_ = lean_unsigned_to_nat(0u);
v___x_2685_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(v_f_2682_, v_decls_2683_, v_lctx_2681_, v___x_2684_);
lean_dec_ref(v_decls_2683_);
return v___x_2685_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind(lean_object* v_lctx_2686_, lean_object* v_fvarId_2687_, uint8_t v_kind_2688_){
_start:
{
lean_object* v_fvarIdToDecl_2689_; lean_object* v_decls_2690_; lean_object* v_auxDeclToFullName_2691_; lean_object* v___x_2692_; 
v_fvarIdToDecl_2689_ = lean_ctor_get(v_lctx_2686_, 0);
v_decls_2690_ = lean_ctor_get(v_lctx_2686_, 1);
v_auxDeclToFullName_2691_ = lean_ctor_get(v_lctx_2686_, 2);
v___x_2692_ = lean_local_ctx_find(v_lctx_2686_, v_fvarId_2687_);
if (!lean_is_scalar(v___x_2692_))
{
lean_object* v___x_2694_; uint8_t v_isShared_2695_; uint8_t v_isSharedCheck_2717_; 
lean_inc(v_auxDeclToFullName_2691_);
lean_inc_ref(v_decls_2690_);
lean_inc_ref(v_fvarIdToDecl_2689_);
v_isSharedCheck_2717_ = !lean_is_exclusive(v_lctx_2686_);
if (v_isSharedCheck_2717_ == 0)
{
lean_object* v_unused_2718_; lean_object* v_unused_2719_; lean_object* v_unused_2720_; 
v_unused_2718_ = lean_ctor_get(v_lctx_2686_, 2);
lean_dec(v_unused_2718_);
v_unused_2719_ = lean_ctor_get(v_lctx_2686_, 1);
lean_dec(v_unused_2719_);
v_unused_2720_ = lean_ctor_get(v_lctx_2686_, 0);
lean_dec(v_unused_2720_);
v___x_2694_ = v_lctx_2686_;
v_isShared_2695_ = v_isSharedCheck_2717_;
goto v_resetjp_2693_;
}
else
{
lean_dec(v_lctx_2686_);
v___x_2694_ = lean_box(0);
v_isShared_2695_ = v_isSharedCheck_2717_;
goto v_resetjp_2693_;
}
v_resetjp_2693_:
{
lean_object* v_val_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2716_; 
v_val_2696_ = lean_ctor_get(v___x_2692_, 0);
v_isSharedCheck_2716_ = !lean_is_exclusive(v___x_2692_);
if (v_isSharedCheck_2716_ == 0)
{
v___x_2698_ = v___x_2692_;
v_isShared_2699_ = v_isSharedCheck_2716_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_val_2696_);
lean_dec(v___x_2692_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2716_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v_decl_2700_; lean_object* v___y_2702_; lean_object* v___y_2703_; lean_object* v___y_2712_; lean_object* v_fvarId_2715_; 
v_decl_2700_ = l_Lean_LocalDecl_setKind(v_val_2696_, v_kind_2688_);
v_fvarId_2715_ = lean_ctor_get(v_decl_2700_, 1);
lean_inc(v_fvarId_2715_);
v___y_2712_ = v_fvarId_2715_;
goto v___jp_2711_;
v___jp_2701_:
{
lean_object* v___x_2705_; 
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 0, v_decl_2700_);
v___x_2705_ = v___x_2698_;
goto v_reusejp_2704_;
}
else
{
lean_object* v_reuseFailAlloc_2710_; 
v_reuseFailAlloc_2710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2710_, 0, v_decl_2700_);
v___x_2705_ = v_reuseFailAlloc_2710_;
goto v_reusejp_2704_;
}
v_reusejp_2704_:
{
lean_object* v___x_2706_; lean_object* v___x_2708_; 
v___x_2706_ = l_Lean_PersistentArray_set___redArg(v_decls_2690_, v___y_2703_, v___x_2705_);
lean_dec(v___y_2703_);
if (v_isShared_2695_ == 0)
{
lean_ctor_set(v___x_2694_, 1, v___x_2706_);
lean_ctor_set(v___x_2694_, 0, v___y_2702_);
v___x_2708_ = v___x_2694_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v___y_2702_);
lean_ctor_set(v_reuseFailAlloc_2709_, 1, v___x_2706_);
lean_ctor_set(v_reuseFailAlloc_2709_, 2, v_auxDeclToFullName_2691_);
v___x_2708_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
return v___x_2708_;
}
}
}
v___jp_2711_:
{
lean_object* v___x_2713_; lean_object* v_index_2714_; 
lean_inc_ref(v_decl_2700_);
v___x_2713_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2689_, v___y_2712_, v_decl_2700_);
v_index_2714_ = lean_ctor_get(v_decl_2700_, 0);
lean_inc(v_index_2714_);
v___y_2702_ = v___x_2713_;
v___y_2703_ = v_index_2714_;
goto v___jp_2701_;
}
}
}
}
else
{
return v_lctx_2686_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind___boxed(lean_object* v_lctx_2721_, lean_object* v_fvarId_2722_, lean_object* v_kind_2723_){
_start:
{
uint8_t v_kind_boxed_2724_; lean_object* v_res_2725_; 
v_kind_boxed_2724_ = lean_unbox(v_kind_2723_);
v_res_2725_ = l_Lean_LocalContext_setKind(v_lctx_2721_, v_fvarId_2722_, v_kind_boxed_2724_);
lean_dec(v_fvarId_2722_);
return v_res_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo(lean_object* v_lctx_2726_, lean_object* v_fvarId_2727_, uint8_t v_bi_2728_){
_start:
{
lean_object* v_fvarIdToDecl_2729_; lean_object* v_decls_2730_; lean_object* v_auxDeclToFullName_2731_; lean_object* v___x_2732_; 
v_fvarIdToDecl_2729_ = lean_ctor_get(v_lctx_2726_, 0);
v_decls_2730_ = lean_ctor_get(v_lctx_2726_, 1);
v_auxDeclToFullName_2731_ = lean_ctor_get(v_lctx_2726_, 2);
v___x_2732_ = lean_local_ctx_find(v_lctx_2726_, v_fvarId_2727_);
if (!lean_is_scalar(v___x_2732_))
{
lean_object* v___x_2734_; uint8_t v_isShared_2735_; uint8_t v_isSharedCheck_2757_; 
lean_inc(v_auxDeclToFullName_2731_);
lean_inc_ref(v_decls_2730_);
lean_inc_ref(v_fvarIdToDecl_2729_);
v_isSharedCheck_2757_ = !lean_is_exclusive(v_lctx_2726_);
if (v_isSharedCheck_2757_ == 0)
{
lean_object* v_unused_2758_; lean_object* v_unused_2759_; lean_object* v_unused_2760_; 
v_unused_2758_ = lean_ctor_get(v_lctx_2726_, 2);
lean_dec(v_unused_2758_);
v_unused_2759_ = lean_ctor_get(v_lctx_2726_, 1);
lean_dec(v_unused_2759_);
v_unused_2760_ = lean_ctor_get(v_lctx_2726_, 0);
lean_dec(v_unused_2760_);
v___x_2734_ = v_lctx_2726_;
v_isShared_2735_ = v_isSharedCheck_2757_;
goto v_resetjp_2733_;
}
else
{
lean_dec(v_lctx_2726_);
v___x_2734_ = lean_box(0);
v_isShared_2735_ = v_isSharedCheck_2757_;
goto v_resetjp_2733_;
}
v_resetjp_2733_:
{
lean_object* v_val_2736_; lean_object* v___x_2738_; uint8_t v_isShared_2739_; uint8_t v_isSharedCheck_2756_; 
v_val_2736_ = lean_ctor_get(v___x_2732_, 0);
v_isSharedCheck_2756_ = !lean_is_exclusive(v___x_2732_);
if (v_isSharedCheck_2756_ == 0)
{
v___x_2738_ = v___x_2732_;
v_isShared_2739_ = v_isSharedCheck_2756_;
goto v_resetjp_2737_;
}
else
{
lean_inc(v_val_2736_);
lean_dec(v___x_2732_);
v___x_2738_ = lean_box(0);
v_isShared_2739_ = v_isSharedCheck_2756_;
goto v_resetjp_2737_;
}
v_resetjp_2737_:
{
lean_object* v_decl_2740_; lean_object* v___y_2742_; lean_object* v___y_2743_; lean_object* v___y_2752_; lean_object* v_fvarId_2755_; 
v_decl_2740_ = l_Lean_LocalDecl_setBinderInfo(v_val_2736_, v_bi_2728_);
v_fvarId_2755_ = lean_ctor_get(v_decl_2740_, 1);
lean_inc(v_fvarId_2755_);
v___y_2752_ = v_fvarId_2755_;
goto v___jp_2751_;
v___jp_2741_:
{
lean_object* v___x_2745_; 
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 0, v_decl_2740_);
v___x_2745_ = v___x_2738_;
goto v_reusejp_2744_;
}
else
{
lean_object* v_reuseFailAlloc_2750_; 
v_reuseFailAlloc_2750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2750_, 0, v_decl_2740_);
v___x_2745_ = v_reuseFailAlloc_2750_;
goto v_reusejp_2744_;
}
v_reusejp_2744_:
{
lean_object* v___x_2746_; lean_object* v___x_2748_; 
v___x_2746_ = l_Lean_PersistentArray_set___redArg(v_decls_2730_, v___y_2743_, v___x_2745_);
lean_dec(v___y_2743_);
if (v_isShared_2735_ == 0)
{
lean_ctor_set(v___x_2734_, 1, v___x_2746_);
lean_ctor_set(v___x_2734_, 0, v___y_2742_);
v___x_2748_ = v___x_2734_;
goto v_reusejp_2747_;
}
else
{
lean_object* v_reuseFailAlloc_2749_; 
v_reuseFailAlloc_2749_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2749_, 0, v___y_2742_);
lean_ctor_set(v_reuseFailAlloc_2749_, 1, v___x_2746_);
lean_ctor_set(v_reuseFailAlloc_2749_, 2, v_auxDeclToFullName_2731_);
v___x_2748_ = v_reuseFailAlloc_2749_;
goto v_reusejp_2747_;
}
v_reusejp_2747_:
{
return v___x_2748_;
}
}
}
v___jp_2751_:
{
lean_object* v___x_2753_; lean_object* v_index_2754_; 
lean_inc_ref(v_decl_2740_);
v___x_2753_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2729_, v___y_2752_, v_decl_2740_);
v_index_2754_ = lean_ctor_get(v_decl_2740_, 0);
lean_inc(v_index_2754_);
v___y_2742_ = v___x_2753_;
v___y_2743_ = v_index_2754_;
goto v___jp_2741_;
}
}
}
}
else
{
return v_lctx_2726_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo___boxed(lean_object* v_lctx_2761_, lean_object* v_fvarId_2762_, lean_object* v_bi_2763_){
_start:
{
uint8_t v_bi_boxed_2764_; lean_object* v_res_2765_; 
v_bi_boxed_2764_ = lean_unbox(v_bi_2763_);
v_res_2765_ = l_Lean_LocalContext_setBinderInfo(v_lctx_2761_, v_fvarId_2762_, v_bi_boxed_2764_);
lean_dec(v_fvarId_2762_);
return v_res_2765_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType(lean_object* v_lctx_2766_, lean_object* v_fvarId_2767_, lean_object* v_type_2768_){
_start:
{
lean_object* v_fvarIdToDecl_2769_; lean_object* v_decls_2770_; lean_object* v_auxDeclToFullName_2771_; lean_object* v___x_2772_; 
v_fvarIdToDecl_2769_ = lean_ctor_get(v_lctx_2766_, 0);
v_decls_2770_ = lean_ctor_get(v_lctx_2766_, 1);
v_auxDeclToFullName_2771_ = lean_ctor_get(v_lctx_2766_, 2);
v___x_2772_ = lean_local_ctx_find(v_lctx_2766_, v_fvarId_2767_);
if (!lean_is_scalar(v___x_2772_))
{
lean_object* v___x_2774_; uint8_t v_isShared_2775_; uint8_t v_isSharedCheck_2797_; 
lean_inc(v_auxDeclToFullName_2771_);
lean_inc_ref(v_decls_2770_);
lean_inc_ref(v_fvarIdToDecl_2769_);
v_isSharedCheck_2797_ = !lean_is_exclusive(v_lctx_2766_);
if (v_isSharedCheck_2797_ == 0)
{
lean_object* v_unused_2798_; lean_object* v_unused_2799_; lean_object* v_unused_2800_; 
v_unused_2798_ = lean_ctor_get(v_lctx_2766_, 2);
lean_dec(v_unused_2798_);
v_unused_2799_ = lean_ctor_get(v_lctx_2766_, 1);
lean_dec(v_unused_2799_);
v_unused_2800_ = lean_ctor_get(v_lctx_2766_, 0);
lean_dec(v_unused_2800_);
v___x_2774_ = v_lctx_2766_;
v_isShared_2775_ = v_isSharedCheck_2797_;
goto v_resetjp_2773_;
}
else
{
lean_dec(v_lctx_2766_);
v___x_2774_ = lean_box(0);
v_isShared_2775_ = v_isSharedCheck_2797_;
goto v_resetjp_2773_;
}
v_resetjp_2773_:
{
lean_object* v_val_2776_; lean_object* v___x_2778_; uint8_t v_isShared_2779_; uint8_t v_isSharedCheck_2796_; 
v_val_2776_ = lean_ctor_get(v___x_2772_, 0);
v_isSharedCheck_2796_ = !lean_is_exclusive(v___x_2772_);
if (v_isSharedCheck_2796_ == 0)
{
v___x_2778_ = v___x_2772_;
v_isShared_2779_ = v_isSharedCheck_2796_;
goto v_resetjp_2777_;
}
else
{
lean_inc(v_val_2776_);
lean_dec(v___x_2772_);
v___x_2778_ = lean_box(0);
v_isShared_2779_ = v_isSharedCheck_2796_;
goto v_resetjp_2777_;
}
v_resetjp_2777_:
{
lean_object* v_decl_2780_; lean_object* v___y_2782_; lean_object* v___y_2783_; lean_object* v___y_2792_; lean_object* v_fvarId_2795_; 
v_decl_2780_ = l_Lean_LocalDecl_setType(v_val_2776_, v_type_2768_);
v_fvarId_2795_ = lean_ctor_get(v_decl_2780_, 1);
lean_inc(v_fvarId_2795_);
v___y_2792_ = v_fvarId_2795_;
goto v___jp_2791_;
v___jp_2781_:
{
lean_object* v___x_2785_; 
if (v_isShared_2779_ == 0)
{
lean_ctor_set(v___x_2778_, 0, v_decl_2780_);
v___x_2785_ = v___x_2778_;
goto v_reusejp_2784_;
}
else
{
lean_object* v_reuseFailAlloc_2790_; 
v_reuseFailAlloc_2790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2790_, 0, v_decl_2780_);
v___x_2785_ = v_reuseFailAlloc_2790_;
goto v_reusejp_2784_;
}
v_reusejp_2784_:
{
lean_object* v___x_2786_; lean_object* v___x_2788_; 
v___x_2786_ = l_Lean_PersistentArray_set___redArg(v_decls_2770_, v___y_2783_, v___x_2785_);
lean_dec(v___y_2783_);
if (v_isShared_2775_ == 0)
{
lean_ctor_set(v___x_2774_, 1, v___x_2786_);
lean_ctor_set(v___x_2774_, 0, v___y_2782_);
v___x_2788_ = v___x_2774_;
goto v_reusejp_2787_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v___y_2782_);
lean_ctor_set(v_reuseFailAlloc_2789_, 1, v___x_2786_);
lean_ctor_set(v_reuseFailAlloc_2789_, 2, v_auxDeclToFullName_2771_);
v___x_2788_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2787_;
}
v_reusejp_2787_:
{
return v___x_2788_;
}
}
}
v___jp_2791_:
{
lean_object* v___x_2793_; lean_object* v_index_2794_; 
lean_inc_ref(v_decl_2780_);
v___x_2793_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2769_, v___y_2792_, v_decl_2780_);
v_index_2794_ = lean_ctor_get(v_decl_2780_, 0);
lean_inc(v_index_2794_);
v___y_2782_ = v___x_2793_;
v___y_2783_ = v_index_2794_;
goto v___jp_2781_;
}
}
}
}
else
{
lean_dec_ref(v_type_2768_);
return v_lctx_2766_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType___boxed(lean_object* v_lctx_2801_, lean_object* v_fvarId_2802_, lean_object* v_type_2803_){
_start:
{
lean_object* v_res_2804_; 
v_res_2804_ = l_Lean_LocalContext_setType(v_lctx_2801_, v_fvarId_2802_, v_type_2803_);
lean_dec(v_fvarId_2802_);
return v_res_2804_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_num_indices(lean_object* v_lctx_2805_){
_start:
{
lean_object* v_decls_2806_; lean_object* v_size_2807_; 
v_decls_2806_ = lean_ctor_get(v_lctx_2805_, 1);
v_size_2807_ = lean_ctor_get(v_decls_2806_, 2);
lean_inc(v_size_2807_);
return v_size_2807_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_numIndices___boxed(lean_object* v_lctx_2808_){
_start:
{
lean_object* v_res_2809_; 
v_res_2809_ = lean_local_ctx_num_indices(v_lctx_2808_);
lean_dec_ref(v_lctx_2808_);
return v_res_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f(lean_object* v_lctx_2810_, lean_object* v_i_2811_){
_start:
{
lean_object* v_decls_2812_; lean_object* v_size_2813_; lean_object* v___x_2814_; uint8_t v___x_2815_; 
v_decls_2812_ = lean_ctor_get(v_lctx_2810_, 1);
v_size_2813_ = lean_ctor_get(v_decls_2812_, 2);
v___x_2814_ = lean_box(0);
v___x_2815_ = lean_nat_dec_lt(v_i_2811_, v_size_2813_);
if (v___x_2815_ == 0)
{
lean_object* v___x_2816_; 
v___x_2816_ = l_outOfBounds___redArg(v___x_2814_);
return v___x_2816_;
}
else
{
lean_object* v___x_2817_; 
v___x_2817_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2814_, v_decls_2812_, v_i_2811_);
return v___x_2817_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f___boxed(lean_object* v_lctx_2818_, lean_object* v_i_2819_){
_start:
{
lean_object* v_res_2820_; 
v_res_2820_ = l_Lean_LocalContext_getAt_x3f(v_lctx_2818_, v_i_2819_);
lean_dec(v_i_2819_);
lean_dec_ref(v_lctx_2818_);
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___lam__0(lean_object* v_toPure_2821_, lean_object* v_f_2822_, lean_object* v_b_2823_, lean_object* v_decl_2824_){
_start:
{
if (!lean_is_scalar(v_decl_2824_))
{
lean_object* v_val_2826_; lean_object* v___x_2827_; 
lean_dec(v_toPure_2821_);
v_val_2826_ = lean_ctor_get(v_decl_2824_, 0);
lean_inc(v_val_2826_);
lean_dec_ref_known(v_decl_2824_, 1);
v___x_2827_ = lean_apply_2(v_f_2822_, v_b_2823_, v_val_2826_);
return v___x_2827_;
}
else
{
lean_object* v___x_2825_; 
lean_dec(v_f_2822_);
v___x_2825_ = lean_apply_2(v_toPure_2821_, lean_box(0), v_b_2823_);
return v___x_2825_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg(lean_object* v_inst_2828_, lean_object* v_lctx_2829_, lean_object* v_f_2830_, lean_object* v_init_2831_, lean_object* v_start_2832_){
_start:
{
lean_object* v_toApplicative_2833_; lean_object* v_decls_2834_; lean_object* v_toPure_2835_; lean_object* v___f_2836_; lean_object* v___x_2837_; 
v_toApplicative_2833_ = lean_ctor_get(v_inst_2828_, 0);
v_decls_2834_ = lean_ctor_get(v_lctx_2829_, 1);
lean_inc_ref(v_decls_2834_);
lean_dec_ref(v_lctx_2829_);
v_toPure_2835_ = lean_ctor_get(v_toApplicative_2833_, 1);
lean_inc(v_toPure_2835_);
v___f_2836_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2836_, 0, v_toPure_2835_);
lean_closure_set(v___f_2836_, 1, v_f_2830_);
v___x_2837_ = l_Lean_PersistentArray_foldlM___redArg(v_inst_2828_, v_decls_2834_, v___f_2836_, v_init_2831_, v_start_2832_);
return v___x_2837_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___boxed(lean_object* v_inst_2838_, lean_object* v_lctx_2839_, lean_object* v_f_2840_, lean_object* v_init_2841_, lean_object* v_start_2842_){
_start:
{
lean_object* v_res_2843_; 
v_res_2843_ = l_Lean_LocalContext_foldlM___redArg(v_inst_2838_, v_lctx_2839_, v_f_2840_, v_init_2841_, v_start_2842_);
lean_dec(v_start_2842_);
return v_res_2843_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM(lean_object* v_m_2844_, lean_object* v_00_u03b2_2845_, lean_object* v_inst_2846_, lean_object* v_lctx_2847_, lean_object* v_f_2848_, lean_object* v_init_2849_, lean_object* v_start_2850_){
_start:
{
lean_object* v___x_2851_; 
v___x_2851_ = l_Lean_LocalContext_foldlM___redArg(v_inst_2846_, v_lctx_2847_, v_f_2848_, v_init_2849_, v_start_2850_);
return v___x_2851_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___boxed(lean_object* v_m_2852_, lean_object* v_00_u03b2_2853_, lean_object* v_inst_2854_, lean_object* v_lctx_2855_, lean_object* v_f_2856_, lean_object* v_init_2857_, lean_object* v_start_2858_){
_start:
{
lean_object* v_res_2859_; 
v_res_2859_ = l_Lean_LocalContext_foldlM(v_m_2852_, v_00_u03b2_2853_, v_inst_2854_, v_lctx_2855_, v_f_2856_, v_init_2857_, v_start_2858_);
lean_dec(v_start_2858_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg___lam__0(lean_object* v_toPure_2860_, lean_object* v_f_2861_, lean_object* v_decl_2862_, lean_object* v_b_2863_){
_start:
{
if (!lean_is_scalar(v_decl_2862_))
{
lean_object* v_val_2865_; lean_object* v___x_2866_; 
lean_dec(v_toPure_2860_);
v_val_2865_ = lean_ctor_get(v_decl_2862_, 0);
lean_inc(v_val_2865_);
lean_dec_ref_known(v_decl_2862_, 1);
v___x_2866_ = lean_apply_2(v_f_2861_, v_val_2865_, v_b_2863_);
return v___x_2866_;
}
else
{
lean_object* v___x_2864_; 
lean_dec(v_f_2861_);
v___x_2864_ = lean_apply_2(v_toPure_2860_, lean_box(0), v_b_2863_);
return v___x_2864_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg(lean_object* v_inst_2867_, lean_object* v_lctx_2868_, lean_object* v_f_2869_, lean_object* v_init_2870_){
_start:
{
lean_object* v_toApplicative_2871_; lean_object* v_decls_2872_; lean_object* v_toPure_2873_; lean_object* v___f_2874_; lean_object* v___x_2875_; 
v_toApplicative_2871_ = lean_ctor_get(v_inst_2867_, 0);
v_decls_2872_ = lean_ctor_get(v_lctx_2868_, 1);
lean_inc_ref(v_decls_2872_);
lean_dec_ref(v_lctx_2868_);
v_toPure_2873_ = lean_ctor_get(v_toApplicative_2871_, 1);
lean_inc(v_toPure_2873_);
v___f_2874_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldrM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2874_, 0, v_toPure_2873_);
lean_closure_set(v___f_2874_, 1, v_f_2869_);
v___x_2875_ = l_Lean_PersistentArray_foldrM___redArg(v_inst_2867_, v_decls_2872_, v___f_2874_, v_init_2870_);
return v___x_2875_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM(lean_object* v_m_2876_, lean_object* v_00_u03b2_2877_, lean_object* v_inst_2878_, lean_object* v_lctx_2879_, lean_object* v_f_2880_, lean_object* v_init_2881_){
_start:
{
lean_object* v___x_2882_; 
v___x_2882_ = l_Lean_LocalContext_foldrM___redArg(v_inst_2878_, v_lctx_2879_, v_f_2880_, v_init_2881_);
return v___x_2882_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___lam__0(lean_object* v_toPure_2883_, lean_object* v_f_2884_, lean_object* v_decl_2885_){
_start:
{
if (!lean_is_scalar(v_decl_2885_))
{
lean_object* v_val_2888_; lean_object* v___x_2889_; 
lean_dec(v_toPure_2883_);
v_val_2888_ = lean_ctor_get(v_decl_2885_, 0);
lean_inc(v_val_2888_);
lean_dec_ref_known(v_decl_2885_, 1);
v___x_2889_ = lean_apply_1(v_f_2884_, v_val_2888_);
return v___x_2889_;
}
else
{
lean_object* v___x_2886_; lean_object* v___x_2887_; 
lean_dec(v_f_2884_);
v___x_2886_ = lean_box(0);
v___x_2887_ = lean_apply_2(v_toPure_2883_, lean_box(0), v___x_2886_);
return v___x_2887_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg(lean_object* v_inst_2890_, lean_object* v_lctx_2891_, lean_object* v_f_2892_, lean_object* v_start_2893_){
_start:
{
lean_object* v_toApplicative_2894_; lean_object* v_decls_2895_; lean_object* v_toPure_2896_; lean_object* v___f_2897_; lean_object* v___x_2898_; 
v_toApplicative_2894_ = lean_ctor_get(v_inst_2890_, 0);
v_decls_2895_ = lean_ctor_get(v_lctx_2891_, 1);
lean_inc_ref(v_decls_2895_);
lean_dec_ref(v_lctx_2891_);
v_toPure_2896_ = lean_ctor_get(v_toApplicative_2894_, 1);
lean_inc(v_toPure_2896_);
v___f_2897_ = lean_alloc_closure((void*)(l_Lean_LocalContext_forM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2897_, 0, v_toPure_2896_);
lean_closure_set(v___f_2897_, 1, v_f_2892_);
v___x_2898_ = l_Lean_PersistentArray_forM___redArg(v_inst_2890_, v_decls_2895_, v___f_2897_, v_start_2893_);
return v___x_2898_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___boxed(lean_object* v_inst_2899_, lean_object* v_lctx_2900_, lean_object* v_f_2901_, lean_object* v_start_2902_){
_start:
{
lean_object* v_res_2903_; 
v_res_2903_ = l_Lean_LocalContext_forM___redArg(v_inst_2899_, v_lctx_2900_, v_f_2901_, v_start_2902_);
lean_dec(v_start_2902_);
return v_res_2903_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM(lean_object* v_m_2904_, lean_object* v_inst_2905_, lean_object* v_lctx_2906_, lean_object* v_f_2907_, lean_object* v_start_2908_){
_start:
{
lean_object* v___x_2909_; 
v___x_2909_ = l_Lean_LocalContext_forM___redArg(v_inst_2905_, v_lctx_2906_, v_f_2907_, v_start_2908_);
return v___x_2909_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___boxed(lean_object* v_m_2910_, lean_object* v_inst_2911_, lean_object* v_lctx_2912_, lean_object* v_f_2913_, lean_object* v_start_2914_){
_start:
{
lean_object* v_res_2915_; 
v_res_2915_ = l_Lean_LocalContext_forM(v_m_2910_, v_inst_2911_, v_lctx_2912_, v_f_2913_, v_start_2914_);
lean_dec(v_start_2914_);
return v_res_2915_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0(lean_object* v_toPure_2916_, lean_object* v_f_2917_, lean_object* v_decl_2918_){
_start:
{
if (!lean_is_scalar(v_decl_2918_))
{
lean_object* v_val_2921_; lean_object* v___x_2922_; 
lean_dec(v_toPure_2916_);
v_val_2921_ = lean_ctor_get(v_decl_2918_, 0);
lean_inc(v_val_2921_);
lean_dec_ref_known(v_decl_2918_, 1);
v___x_2922_ = lean_apply_1(v_f_2917_, v_val_2921_);
return v___x_2922_;
}
else
{
lean_object* v___x_2919_; lean_object* v___x_2920_; 
lean_dec(v_f_2917_);
v___x_2919_ = lean_box(0);
v___x_2920_ = lean_apply_2(v_toPure_2916_, lean_box(0), v___x_2919_);
return v___x_2920_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg(lean_object* v_inst_2923_, lean_object* v_lctx_2924_, lean_object* v_f_2925_){
_start:
{
lean_object* v_toApplicative_2926_; lean_object* v_decls_2927_; lean_object* v_toPure_2928_; lean_object* v___f_2929_; lean_object* v___x_2930_; 
v_toApplicative_2926_ = lean_ctor_get(v_inst_2923_, 0);
v_decls_2927_ = lean_ctor_get(v_lctx_2924_, 1);
lean_inc_ref(v_decls_2927_);
lean_dec_ref(v_lctx_2924_);
v_toPure_2928_ = lean_ctor_get(v_toApplicative_2926_, 1);
lean_inc(v_toPure_2928_);
v___f_2929_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2929_, 0, v_toPure_2928_);
lean_closure_set(v___f_2929_, 1, v_f_2925_);
v___x_2930_ = l_Lean_PersistentArray_findSomeM_x3f___redArg(v_inst_2923_, v_decls_2927_, v___f_2929_);
return v___x_2930_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f(lean_object* v_m_2931_, lean_object* v_00_u03b2_2932_, lean_object* v_inst_2933_, lean_object* v_lctx_2934_, lean_object* v_f_2935_){
_start:
{
lean_object* v___x_2936_; 
v___x_2936_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v_inst_2933_, v_lctx_2934_, v_f_2935_);
return v___x_2936_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f___redArg(lean_object* v_inst_2937_, lean_object* v_lctx_2938_, lean_object* v_f_2939_){
_start:
{
lean_object* v_toApplicative_2940_; lean_object* v_decls_2941_; lean_object* v_toPure_2942_; lean_object* v___f_2943_; lean_object* v___x_2944_; 
v_toApplicative_2940_ = lean_ctor_get(v_inst_2937_, 0);
v_decls_2941_ = lean_ctor_get(v_lctx_2938_, 1);
lean_inc_ref(v_decls_2941_);
lean_dec_ref(v_lctx_2938_);
v_toPure_2942_ = lean_ctor_get(v_toApplicative_2940_, 1);
lean_inc(v_toPure_2942_);
v___f_2943_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2943_, 0, v_toPure_2942_);
lean_closure_set(v___f_2943_, 1, v_f_2939_);
v___x_2944_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v_inst_2937_, v_decls_2941_, v___f_2943_);
return v___x_2944_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f(lean_object* v_m_2945_, lean_object* v_00_u03b2_2946_, lean_object* v_inst_2947_, lean_object* v_lctx_2948_, lean_object* v_f_2949_){
_start:
{
lean_object* v___x_2950_; 
v___x_2950_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v_inst_2947_, v_lctx_2948_, v_f_2949_);
return v___x_2950_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0(lean_object* v_toPure_2951_, lean_object* v_f_2952_, lean_object* v_d_x3f_2953_, lean_object* v_b_2954_){
_start:
{
if (!lean_is_scalar(v_d_x3f_2953_))
{
lean_object* v_val_2957_; lean_object* v___x_2958_; 
lean_dec(v_toPure_2951_);
v_val_2957_ = lean_ctor_get(v_d_x3f_2953_, 0);
lean_inc(v_val_2957_);
lean_dec_ref_known(v_d_x3f_2953_, 1);
v___x_2958_ = lean_apply_2(v_f_2952_, v_val_2957_, v_b_2954_);
return v___x_2958_;
}
else
{
lean_object* v___x_2955_; lean_object* v___x_2956_; 
lean_dec(v_f_2952_);
v___x_2955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2955_, 0, v_b_2954_);
v___x_2956_ = lean_apply_2(v_toPure_2951_, lean_box(0), v___x_2955_);
return v___x_2956_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(lean_object* v_toPure_2959_, lean_object* v_inst_2960_, lean_object* v_00_u03b2_2961_, lean_object* v_lctx_2962_, lean_object* v_init_2963_, lean_object* v_f_2964_){
_start:
{
lean_object* v_decls_2965_; lean_object* v___f_2966_; lean_object* v___x_2967_; 
v_decls_2965_ = lean_ctor_get(v_lctx_2962_, 1);
v___f_2966_ = lean_alloc_closure((void*)(l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2966_, 0, v_toPure_2959_);
lean_closure_set(v___f_2966_, 1, v_f_2964_);
v___x_2967_ = l_Lean_PersistentArray_forIn___redArg(v_inst_2960_, v_decls_2965_, v_init_2963_, v___f_2966_);
return v___x_2967_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed(lean_object* v_toPure_2968_, lean_object* v_inst_2969_, lean_object* v_00_u03b2_2970_, lean_object* v_lctx_2971_, lean_object* v_init_2972_, lean_object* v_f_2973_){
_start:
{
lean_object* v_res_2974_; 
v_res_2974_ = l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(v_toPure_2968_, v_inst_2969_, v_00_u03b2_2970_, v_lctx_2971_, v_init_2972_, v_f_2973_);
lean_dec_ref(v_lctx_2971_);
return v_res_2974_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(lean_object* v_inst_2975_){
_start:
{
lean_object* v_toApplicative_2976_; lean_object* v_toPure_2977_; lean_object* v___f_2978_; 
v_toApplicative_2976_ = lean_ctor_get(v_inst_2975_, 0);
v_toPure_2977_ = lean_ctor_get(v_toApplicative_2976_, 1);
lean_inc(v_toPure_2977_);
v___f_2978_ = lean_alloc_closure((void*)(l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed), 6, 2);
lean_closure_set(v___f_2978_, 0, v_toPure_2977_);
lean_closure_set(v___f_2978_, 1, v_inst_2975_);
return v___f_2978_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad(lean_object* v_m_2979_, lean_object* v_inst_2980_){
_start:
{
lean_object* v___x_2981_; 
v___x_2981_ = l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(v_inst_2980_);
return v___x_2981_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___lam__0(lean_object* v_f_2982_, lean_object* v_x1_2983_, lean_object* v_x2_2984_){
_start:
{
lean_object* v___x_2985_; 
v___x_2985_ = lean_apply_2(v_f_2982_, v_x1_2983_, v_x2_2984_);
return v___x_2985_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg(lean_object* v_lctx_3005_, lean_object* v_f_3006_, lean_object* v_init_3007_, lean_object* v_start_3008_){
_start:
{
lean_object* v___f_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; 
v___f_3009_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3009_, 0, v_f_3006_);
v___x_3010_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3011_ = l_Lean_LocalContext_foldlM___redArg(v___x_3010_, v_lctx_3005_, v___f_3009_, v_init_3007_, v_start_3008_);
return v___x_3011_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___boxed(lean_object* v_lctx_3012_, lean_object* v_f_3013_, lean_object* v_init_3014_, lean_object* v_start_3015_){
_start:
{
lean_object* v_res_3016_; 
v_res_3016_ = l_Lean_LocalContext_foldl___redArg(v_lctx_3012_, v_f_3013_, v_init_3014_, v_start_3015_);
lean_dec(v_start_3015_);
return v_res_3016_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl(lean_object* v_00_u03b2_3017_, lean_object* v_lctx_3018_, lean_object* v_f_3019_, lean_object* v_init_3020_, lean_object* v_start_3021_){
_start:
{
lean_object* v___f_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; 
v___f_3022_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3022_, 0, v_f_3019_);
v___x_3023_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3024_ = l_Lean_LocalContext_foldlM___redArg(v___x_3023_, v_lctx_3018_, v___f_3022_, v_init_3020_, v_start_3021_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___boxed(lean_object* v_00_u03b2_3025_, lean_object* v_lctx_3026_, lean_object* v_f_3027_, lean_object* v_init_3028_, lean_object* v_start_3029_){
_start:
{
lean_object* v_res_3030_; 
v_res_3030_ = l_Lean_LocalContext_foldl(v_00_u03b2_3025_, v_lctx_3026_, v_f_3027_, v_init_3028_, v_start_3029_);
lean_dec(v_start_3029_);
return v_res_3030_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg___lam__0(lean_object* v_f_3031_, lean_object* v_x1_3032_, lean_object* v_x2_3033_){
_start:
{
lean_object* v___x_3034_; 
v___x_3034_ = lean_apply_2(v_f_3031_, v_x1_3032_, v_x2_3033_);
return v___x_3034_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg(lean_object* v_lctx_3035_, lean_object* v_f_3036_, lean_object* v_init_3037_){
_start:
{
lean_object* v___f_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; 
v___f_3038_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3038_, 0, v_f_3036_);
v___x_3039_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3040_ = l_Lean_LocalContext_foldrM___redArg(v___x_3039_, v_lctx_3035_, v___f_3038_, v_init_3037_);
return v___x_3040_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr(lean_object* v_00_u03b2_3041_, lean_object* v_lctx_3042_, lean_object* v_f_3043_, lean_object* v_init_3044_){
_start:
{
lean_object* v___f_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___f_3045_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3045_, 0, v_f_3043_);
v___x_3046_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3047_ = l_Lean_LocalContext_foldrM___redArg(v___x_3046_, v_lctx_3042_, v___f_3045_, v_init_3044_);
return v___x_3047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(lean_object* v_as_3048_, size_t v_i_3049_, size_t v_stop_3050_, lean_object* v_b_3051_){
_start:
{
lean_object* v___y_3053_; uint8_t v___x_3057_; 
v___x_3057_ = lean_usize_dec_eq(v_i_3049_, v_stop_3050_);
if (v___x_3057_ == 0)
{
lean_object* v___x_3058_; 
v___x_3058_ = lean_array_uget_borrowed(v_as_3048_, v_i_3049_);
if (!lean_is_scalar(v___x_3058_))
{
lean_object* v___x_3059_; lean_object* v___x_3060_; 
v___x_3059_ = lean_unsigned_to_nat(1u);
v___x_3060_ = lean_nat_add(v_b_3051_, v___x_3059_);
lean_dec(v_b_3051_);
v___y_3053_ = v___x_3060_;
goto v___jp_3052_;
}
else
{
v___y_3053_ = v_b_3051_;
goto v___jp_3052_;
}
}
else
{
return v_b_3051_;
}
v___jp_3052_:
{
size_t v___x_3054_; size_t v___x_3055_; 
v___x_3054_ = ((size_t)1ULL);
v___x_3055_ = lean_usize_add(v_i_3049_, v___x_3054_);
v_i_3049_ = v___x_3055_;
v_b_3051_ = v___y_3053_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2___boxed(lean_object* v_as_3061_, lean_object* v_i_3062_, lean_object* v_stop_3063_, lean_object* v_b_3064_){
_start:
{
size_t v_i_boxed_3065_; size_t v_stop_boxed_3066_; lean_object* v_res_3067_; 
v_i_boxed_3065_ = lean_unbox_usize(v_i_3062_);
lean_dec(v_i_3062_);
v_stop_boxed_3066_ = lean_unbox_usize(v_stop_3063_);
lean_dec(v_stop_3063_);
v_res_3067_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_as_3061_, v_i_boxed_3065_, v_stop_boxed_3066_, v_b_3064_);
lean_dec_ref(v_as_3061_);
return v_res_3067_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(lean_object* v_x_3068_, lean_object* v_x_3069_){
_start:
{
if (lean_ptr_tag(v_x_3068_) == 0)
{
lean_object* v_cs_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; uint8_t v___x_3073_; 
v_cs_3070_ = lean_ctor_get(v_x_3068_, 0);
v___x_3071_ = lean_unsigned_to_nat(0u);
v___x_3072_ = lean_array_get_size(v_cs_3070_);
v___x_3073_ = lean_nat_dec_lt(v___x_3071_, v___x_3072_);
if (v___x_3073_ == 0)
{
return v_x_3069_;
}
else
{
size_t v___x_3074_; size_t v___x_3075_; lean_object* v___x_3076_; 
v___x_3074_ = ((size_t)0ULL);
v___x_3075_ = lean_usize_of_nat(v___x_3072_);
v___x_3076_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_cs_3070_, v___x_3074_, v___x_3075_, v_x_3069_);
return v___x_3076_;
}
}
else
{
lean_object* v_vs_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; uint8_t v___x_3080_; 
v_vs_3077_ = lean_ctor_get(v_x_3068_, 0);
v___x_3078_ = lean_unsigned_to_nat(0u);
v___x_3079_ = lean_array_get_size(v_vs_3077_);
v___x_3080_ = lean_nat_dec_lt(v___x_3078_, v___x_3079_);
if (v___x_3080_ == 0)
{
return v_x_3069_;
}
else
{
size_t v___x_3081_; size_t v___x_3082_; lean_object* v___x_3083_; 
v___x_3081_ = ((size_t)0ULL);
v___x_3082_ = lean_usize_of_nat(v___x_3079_);
v___x_3083_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_vs_3077_, v___x_3081_, v___x_3082_, v_x_3069_);
return v___x_3083_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_as_3084_, size_t v_i_3085_, size_t v_stop_3086_, lean_object* v_b_3087_){
_start:
{
uint8_t v___x_3088_; 
v___x_3088_ = lean_usize_dec_eq(v_i_3085_, v_stop_3086_);
if (v___x_3088_ == 0)
{
lean_object* v___x_3089_; lean_object* v___x_3090_; size_t v___x_3091_; size_t v___x_3092_; 
v___x_3089_ = lean_array_uget_borrowed(v_as_3084_, v_i_3085_);
v___x_3090_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v___x_3089_, v_b_3087_);
v___x_3091_ = ((size_t)1ULL);
v___x_3092_ = lean_usize_add(v_i_3085_, v___x_3091_);
v_i_3085_ = v___x_3092_;
v_b_3087_ = v___x_3090_;
goto _start;
}
else
{
return v_b_3087_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_as_3094_, lean_object* v_i_3095_, lean_object* v_stop_3096_, lean_object* v_b_3097_){
_start:
{
size_t v_i_boxed_3098_; size_t v_stop_boxed_3099_; lean_object* v_res_3100_; 
v_i_boxed_3098_ = lean_unbox_usize(v_i_3095_);
lean_dec(v_i_3095_);
v_stop_boxed_3099_ = lean_unbox_usize(v_stop_3096_);
lean_dec(v_stop_3096_);
v_res_3100_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_as_3094_, v_i_boxed_3098_, v_stop_boxed_3099_, v_b_3097_);
lean_dec_ref(v_as_3094_);
return v_res_3100_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3___boxed(lean_object* v_x_3101_, lean_object* v_x_3102_){
_start:
{
lean_object* v_res_3103_; 
v_res_3103_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v_x_3101_, v_x_3102_);
lean_dec_ref(v_x_3101_);
return v_res_3103_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(lean_object* v_x_3104_, size_t v_x_3105_, size_t v_x_3106_, lean_object* v_x_3107_){
_start:
{
if (lean_ptr_tag(v_x_3104_) == 0)
{
lean_object* v_cs_3108_; lean_object* v___x_3109_; size_t v___x_3110_; lean_object* v_j_3111_; lean_object* v___x_3112_; size_t v___x_3113_; size_t v___x_3114_; size_t v___x_3115_; size_t v___x_3116_; size_t v___x_3117_; size_t v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; uint8_t v___x_3123_; 
v_cs_3108_ = lean_ctor_get(v_x_3104_, 0);
v___x_3109_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_3110_ = lean_usize_shift_right(v_x_3105_, v_x_3106_);
v_j_3111_ = lean_usize_to_nat(v___x_3110_);
v___x_3112_ = lean_array_get_borrowed(v___x_3109_, v_cs_3108_, v_j_3111_);
v___x_3113_ = ((size_t)1ULL);
v___x_3114_ = lean_usize_shift_left(v___x_3113_, v_x_3106_);
v___x_3115_ = lean_usize_sub(v___x_3114_, v___x_3113_);
v___x_3116_ = lean_usize_land(v_x_3105_, v___x_3115_);
v___x_3117_ = ((size_t)5ULL);
v___x_3118_ = lean_usize_sub(v_x_3106_, v___x_3117_);
v___x_3119_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v___x_3112_, v___x_3116_, v___x_3118_, v_x_3107_);
v___x_3120_ = lean_unsigned_to_nat(1u);
v___x_3121_ = lean_nat_add(v_j_3111_, v___x_3120_);
lean_dec(v_j_3111_);
v___x_3122_ = lean_array_get_size(v_cs_3108_);
v___x_3123_ = lean_nat_dec_lt(v___x_3121_, v___x_3122_);
if (v___x_3123_ == 0)
{
lean_dec(v___x_3121_);
return v___x_3119_;
}
else
{
size_t v___x_3124_; size_t v___x_3125_; lean_object* v___x_3126_; 
v___x_3124_ = lean_usize_of_nat(v___x_3121_);
lean_dec(v___x_3121_);
v___x_3125_ = lean_usize_of_nat(v___x_3122_);
v___x_3126_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_cs_3108_, v___x_3124_, v___x_3125_, v___x_3119_);
return v___x_3126_;
}
}
else
{
lean_object* v_vs_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; uint8_t v___x_3130_; 
v_vs_3127_ = lean_ctor_get(v_x_3104_, 0);
v___x_3128_ = lean_usize_to_nat(v_x_3105_);
v___x_3129_ = lean_array_get_size(v_vs_3127_);
v___x_3130_ = lean_nat_dec_lt(v___x_3128_, v___x_3129_);
if (v___x_3130_ == 0)
{
lean_dec(v___x_3128_);
return v_x_3107_;
}
else
{
size_t v___x_3131_; size_t v___x_3132_; lean_object* v___x_3133_; 
v___x_3131_ = lean_usize_of_nat(v___x_3128_);
lean_dec(v___x_3128_);
v___x_3132_ = lean_usize_of_nat(v___x_3129_);
v___x_3133_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_vs_3127_, v___x_3131_, v___x_3132_, v_x_3107_);
return v___x_3133_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3134_, lean_object* v_x_3135_, lean_object* v_x_3136_, lean_object* v_x_3137_){
_start:
{
size_t v_x_710__boxed_3138_; size_t v_x_711__boxed_3139_; lean_object* v_res_3140_; 
v_x_710__boxed_3138_ = lean_unbox_usize(v_x_3135_);
lean_dec(v_x_3135_);
v_x_711__boxed_3139_ = lean_unbox_usize(v_x_3136_);
lean_dec(v_x_3136_);
v_res_3140_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v_x_3134_, v_x_710__boxed_3138_, v_x_711__boxed_3139_, v_x_3137_);
lean_dec_ref(v_x_3134_);
return v_res_3140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(lean_object* v_t_3141_, lean_object* v_init_3142_, lean_object* v_start_3143_){
_start:
{
lean_object* v___x_3144_; uint8_t v___x_3145_; 
v___x_3144_ = lean_unsigned_to_nat(0u);
v___x_3145_ = lean_nat_dec_eq(v_start_3143_, v___x_3144_);
if (v___x_3145_ == 0)
{
lean_object* v_root_3146_; lean_object* v_tail_3147_; size_t v_shift_3148_; lean_object* v_tailOff_3149_; uint8_t v___x_3150_; 
v_root_3146_ = lean_ctor_get(v_t_3141_, 0);
v_tail_3147_ = lean_ctor_get(v_t_3141_, 1);
v_shift_3148_ = lean_ctor_get_usize(v_t_3141_, 4);
v_tailOff_3149_ = lean_ctor_get(v_t_3141_, 3);
v___x_3150_ = lean_nat_dec_le(v_tailOff_3149_, v_start_3143_);
if (v___x_3150_ == 0)
{
size_t v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; uint8_t v___x_3154_; 
v___x_3151_ = lean_usize_of_nat(v_start_3143_);
v___x_3152_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v_root_3146_, v___x_3151_, v_shift_3148_, v_init_3142_);
v___x_3153_ = lean_array_get_size(v_tail_3147_);
v___x_3154_ = lean_nat_dec_lt(v___x_3144_, v___x_3153_);
if (v___x_3154_ == 0)
{
return v___x_3152_;
}
else
{
size_t v___x_3155_; size_t v___x_3156_; lean_object* v___x_3157_; 
v___x_3155_ = ((size_t)0ULL);
v___x_3156_ = lean_usize_of_nat(v___x_3153_);
v___x_3157_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3147_, v___x_3155_, v___x_3156_, v___x_3152_);
return v___x_3157_;
}
}
else
{
lean_object* v___x_3158_; lean_object* v___x_3159_; uint8_t v___x_3160_; 
v___x_3158_ = lean_nat_sub(v_start_3143_, v_tailOff_3149_);
v___x_3159_ = lean_array_get_size(v_tail_3147_);
v___x_3160_ = lean_nat_dec_lt(v___x_3158_, v___x_3159_);
if (v___x_3160_ == 0)
{
lean_dec(v___x_3158_);
return v_init_3142_;
}
else
{
size_t v___x_3161_; size_t v___x_3162_; lean_object* v___x_3163_; 
v___x_3161_ = lean_usize_of_nat(v___x_3158_);
lean_dec(v___x_3158_);
v___x_3162_ = lean_usize_of_nat(v___x_3159_);
v___x_3163_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3147_, v___x_3161_, v___x_3162_, v_init_3142_);
return v___x_3163_;
}
}
}
else
{
lean_object* v_root_3164_; lean_object* v_tail_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; uint8_t v___x_3168_; 
v_root_3164_ = lean_ctor_get(v_t_3141_, 0);
v_tail_3165_ = lean_ctor_get(v_t_3141_, 1);
v___x_3166_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v_root_3164_, v_init_3142_);
v___x_3167_ = lean_array_get_size(v_tail_3165_);
v___x_3168_ = lean_nat_dec_lt(v___x_3144_, v___x_3167_);
if (v___x_3168_ == 0)
{
return v___x_3166_;
}
else
{
size_t v___x_3169_; size_t v___x_3170_; lean_object* v___x_3171_; 
v___x_3169_ = ((size_t)0ULL);
v___x_3170_ = lean_usize_of_nat(v___x_3167_);
v___x_3171_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3165_, v___x_3169_, v___x_3170_, v___x_3166_);
return v___x_3171_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0___boxed(lean_object* v_t_3172_, lean_object* v_init_3173_, lean_object* v_start_3174_){
_start:
{
lean_object* v_res_3175_; 
v_res_3175_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(v_t_3172_, v_init_3173_, v_start_3174_);
lean_dec(v_start_3174_);
lean_dec_ref(v_t_3172_);
return v_res_3175_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(lean_object* v_lctx_3176_, lean_object* v_init_3177_, lean_object* v_start_3178_){
_start:
{
lean_object* v_decls_3179_; lean_object* v___x_3180_; 
v_decls_3179_ = lean_ctor_get(v_lctx_3176_, 1);
v___x_3180_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(v_decls_3179_, v_init_3177_, v_start_3178_);
return v___x_3180_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0___boxed(lean_object* v_lctx_3181_, lean_object* v_init_3182_, lean_object* v_start_3183_){
_start:
{
lean_object* v_res_3184_; 
v_res_3184_ = l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(v_lctx_3181_, v_init_3182_, v_start_3183_);
lean_dec(v_start_3183_);
lean_dec_ref(v_lctx_3181_);
return v_res_3184_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_size(lean_object* v_lctx_3185_){
_start:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; 
v___x_3186_ = lean_unsigned_to_nat(0u);
v___x_3187_ = l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(v_lctx_3185_, v___x_3186_, v___x_3186_);
return v___x_3187_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_size___boxed(lean_object* v_lctx_3188_){
_start:
{
lean_object* v_res_3189_; 
v_res_3189_ = l_Lean_LocalContext_size(v_lctx_3188_);
lean_dec_ref(v_lctx_3188_);
return v_res_3189_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg___lam__0(lean_object* v_f_3190_, lean_object* v_x_3191_){
_start:
{
lean_object* v___x_3192_; 
v___x_3192_ = lean_apply_1(v_f_3190_, v_x_3191_);
return v___x_3192_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg(lean_object* v_lctx_3193_, lean_object* v_f_3194_){
_start:
{
lean_object* v___f_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; 
v___f_3195_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3195_, 0, v_f_3194_);
v___x_3196_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3197_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v___x_3196_, v_lctx_3193_, v___f_3195_);
return v___x_3197_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f(lean_object* v_00_u03b2_3198_, lean_object* v_lctx_3199_, lean_object* v_f_3200_){
_start:
{
lean_object* v___f_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; 
v___f_3201_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3201_, 0, v_f_3200_);
v___x_3202_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3203_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v___x_3202_, v_lctx_3199_, v___f_3201_);
return v___x_3203_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f___redArg(lean_object* v_lctx_3204_, lean_object* v_f_3205_){
_start:
{
lean_object* v___f_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; 
v___f_3206_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3206_, 0, v_f_3205_);
v___x_3207_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3208_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v___x_3207_, v_lctx_3204_, v___f_3206_);
return v___x_3208_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f(lean_object* v_00_u03b2_3209_, lean_object* v_lctx_3210_, lean_object* v_f_3211_){
_start:
{
lean_object* v___f_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; 
v___f_3212_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3212_, 0, v_f_3211_);
v___x_3213_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3214_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v___x_3213_, v_lctx_3210_, v___f_3212_);
return v___x_3214_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(lean_object* v_val_3215_, lean_object* v_as_3216_, size_t v_i_3217_, size_t v_stop_3218_){
_start:
{
uint8_t v___x_3219_; 
v___x_3219_ = lean_usize_dec_eq(v_i_3217_, v_stop_3218_);
if (v___x_3219_ == 0)
{
uint8_t v___x_3220_; uint8_t v___y_3222_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v_fvarId_3228_; uint8_t v___x_3229_; 
v___x_3220_ = 1;
v___x_3226_ = lean_array_uget_borrowed(v_as_3216_, v_i_3217_);
v___x_3227_ = l_Lean_Expr_fvarId_x21(v___x_3226_);
v_fvarId_3228_ = lean_ctor_get(v_val_3215_, 1);
v___x_3229_ = l_Lean_instBEqFVarId_beq(v___x_3227_, v_fvarId_3228_);
lean_dec(v___x_3227_);
v___y_3222_ = v___x_3229_;
goto v___jp_3221_;
v___jp_3221_:
{
if (v___y_3222_ == 0)
{
size_t v___x_3223_; size_t v___x_3224_; 
v___x_3223_ = ((size_t)1ULL);
v___x_3224_ = lean_usize_add(v_i_3217_, v___x_3223_);
v_i_3217_ = v___x_3224_;
goto _start;
}
else
{
return v___x_3220_;
}
}
}
else
{
uint8_t v___x_3230_; 
v___x_3230_ = 0;
return v___x_3230_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0___boxed(lean_object* v_val_3231_, lean_object* v_as_3232_, lean_object* v_i_3233_, lean_object* v_stop_3234_){
_start:
{
size_t v_i_boxed_3235_; size_t v_stop_boxed_3236_; uint8_t v_res_3237_; lean_object* v_r_3238_; 
v_i_boxed_3235_ = lean_unbox_usize(v_i_3233_);
lean_dec(v_i_3233_);
v_stop_boxed_3236_ = lean_unbox_usize(v_stop_3234_);
lean_dec(v_stop_3234_);
v_res_3237_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(v_val_3231_, v_as_3232_, v_i_boxed_3235_, v_stop_boxed_3236_);
lean_dec_ref(v_as_3232_);
lean_dec_ref(v_val_3231_);
v_r_3238_ = lean_box(v_res_3237_);
return v_r_3238_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOfAux(lean_object* v_a_u2081_3239_, lean_object* v_a_u2082_3240_, lean_object* v_exceptFVars_3241_, lean_object* v_i_3242_, lean_object* v_j_3243_){
_start:
{
lean_object* v___y_3245_; lean_object* v___y_3246_; lean_object* v___y_3256_; lean_object* v___y_3257_; lean_object* v_size_3259_; uint8_t v___x_3260_; 
v_size_3259_ = lean_ctor_get(v_a_u2081_3239_, 2);
v___x_3260_ = lean_nat_dec_lt(v_i_3242_, v_size_3259_);
if (v___x_3260_ == 0)
{
uint8_t v___x_3261_; 
lean_dec(v_j_3243_);
lean_dec(v_i_3242_);
v___x_3261_ = 1;
return v___x_3261_;
}
else
{
lean_object* v___x_3262_; lean_object* v___x_3263_; 
v___x_3262_ = lean_box(0);
v___x_3263_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3262_, v_a_u2081_3239_, v_i_3242_);
if (!lean_is_scalar(v___x_3263_))
{
lean_object* v_val_3267_; lean_object* v___x_3277_; lean_object* v___x_3278_; uint8_t v___x_3279_; 
v_val_3267_ = lean_ctor_get(v___x_3263_, 0);
lean_inc(v_val_3267_);
lean_dec_ref_known(v___x_3263_, 1);
v___x_3277_ = lean_unsigned_to_nat(0u);
v___x_3278_ = lean_array_get_size(v_exceptFVars_3241_);
v___x_3279_ = lean_nat_dec_lt(v___x_3277_, v___x_3278_);
if (v___x_3279_ == 0)
{
goto v___jp_3268_;
}
else
{
if (v___x_3279_ == 0)
{
goto v___jp_3268_;
}
else
{
size_t v___x_3280_; size_t v___x_3281_; uint8_t v___x_3282_; 
v___x_3280_ = ((size_t)0ULL);
v___x_3281_ = lean_usize_of_nat(v___x_3278_);
v___x_3282_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(v_val_3267_, v_exceptFVars_3241_, v___x_3280_, v___x_3281_);
if (v___x_3282_ == 0)
{
goto v___jp_3268_;
}
else
{
lean_object* v___x_3283_; lean_object* v___x_3284_; 
lean_dec(v_val_3267_);
v___x_3283_ = lean_unsigned_to_nat(1u);
v___x_3284_ = lean_nat_add(v_i_3242_, v___x_3283_);
lean_dec(v_i_3242_);
v_i_3242_ = v___x_3284_;
goto _start;
}
}
}
v___jp_3268_:
{
lean_object* v_size_3269_; uint8_t v___x_3270_; 
v_size_3269_ = lean_ctor_get(v_a_u2082_3240_, 2);
v___x_3270_ = lean_nat_dec_lt(v_j_3243_, v_size_3269_);
if (v___x_3270_ == 0)
{
lean_dec(v_val_3267_);
lean_dec(v_j_3243_);
lean_dec(v_i_3242_);
return v___x_3270_;
}
else
{
lean_object* v___x_3271_; 
v___x_3271_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3262_, v_a_u2082_3240_, v_j_3243_);
if (!lean_is_scalar(v___x_3271_))
{
lean_object* v_val_3275_; lean_object* v_fvarId_3276_; 
v_val_3275_ = lean_ctor_get(v___x_3271_, 0);
lean_inc(v_val_3275_);
lean_dec_ref_known(v___x_3271_, 1);
v_fvarId_3276_ = lean_ctor_get(v_val_3267_, 1);
lean_inc(v_fvarId_3276_);
lean_dec(v_val_3267_);
v___y_3256_ = v_val_3275_;
v___y_3257_ = v_fvarId_3276_;
goto v___jp_3255_;
}
else
{
lean_object* v___x_3272_; lean_object* v___x_3273_; 
lean_dec(v_val_3267_);
v___x_3272_ = lean_unsigned_to_nat(1u);
v___x_3273_ = lean_nat_add(v_j_3243_, v___x_3272_);
lean_dec(v_j_3243_);
v_j_3243_ = v___x_3273_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3264_; lean_object* v___x_3265_; 
v___x_3264_ = lean_unsigned_to_nat(1u);
v___x_3265_ = lean_nat_add(v_i_3242_, v___x_3264_);
lean_dec(v_i_3242_);
v_i_3242_ = v___x_3265_;
goto _start;
}
}
v___jp_3244_:
{
uint8_t v___x_3247_; 
v___x_3247_ = l_Lean_instBEqFVarId_beq(v___y_3245_, v___y_3246_);
lean_dec(v___y_3246_);
lean_dec(v___y_3245_);
if (v___x_3247_ == 0)
{
lean_object* v___x_3248_; lean_object* v___x_3249_; 
v___x_3248_ = lean_unsigned_to_nat(1u);
v___x_3249_ = lean_nat_add(v_j_3243_, v___x_3248_);
lean_dec(v_j_3243_);
v_j_3243_ = v___x_3249_;
goto _start;
}
else
{
lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; 
v___x_3251_ = lean_unsigned_to_nat(1u);
v___x_3252_ = lean_nat_add(v_i_3242_, v___x_3251_);
lean_dec(v_i_3242_);
v___x_3253_ = lean_nat_add(v_j_3243_, v___x_3251_);
lean_dec(v_j_3243_);
v_i_3242_ = v___x_3252_;
v_j_3243_ = v___x_3253_;
goto _start;
}
}
v___jp_3255_:
{
lean_object* v_fvarId_3258_; 
v_fvarId_3258_ = lean_ctor_get(v___y_3256_, 1);
lean_inc(v_fvarId_3258_);
lean_dec_ref(v___y_3256_);
v___y_3245_ = v___y_3257_;
v___y_3246_ = v_fvarId_3258_;
goto v___jp_3244_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOfAux___boxed(lean_object* v_a_u2081_3286_, lean_object* v_a_u2082_3287_, lean_object* v_exceptFVars_3288_, lean_object* v_i_3289_, lean_object* v_j_3290_){
_start:
{
uint8_t v_res_3291_; lean_object* v_r_3292_; 
v_res_3291_ = l_Lean_LocalContext_isSubPrefixOfAux(v_a_u2081_3286_, v_a_u2082_3287_, v_exceptFVars_3288_, v_i_3289_, v_j_3290_);
lean_dec_ref(v_exceptFVars_3288_);
lean_dec_ref(v_a_u2082_3287_);
lean_dec_ref(v_a_u2081_3286_);
v_r_3292_ = lean_box(v_res_3291_);
return v_r_3292_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOf(lean_object* v_lctx_u2081_3293_, lean_object* v_lctx_u2082_3294_, lean_object* v_exceptFVars_3295_){
_start:
{
lean_object* v_decls_3296_; lean_object* v_decls_3297_; lean_object* v___x_3298_; uint8_t v___x_3299_; 
v_decls_3296_ = lean_ctor_get(v_lctx_u2081_3293_, 1);
v_decls_3297_ = lean_ctor_get(v_lctx_u2082_3294_, 1);
v___x_3298_ = lean_unsigned_to_nat(0u);
v___x_3299_ = l_Lean_LocalContext_isSubPrefixOfAux(v_decls_3296_, v_decls_3297_, v_exceptFVars_3295_, v___x_3298_, v___x_3298_);
return v___x_3299_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOf___boxed(lean_object* v_lctx_u2081_3300_, lean_object* v_lctx_u2082_3301_, lean_object* v_exceptFVars_3302_){
_start:
{
uint8_t v_res_3303_; lean_object* v_r_3304_; 
v_res_3303_ = l_Lean_LocalContext_isSubPrefixOf(v_lctx_u2081_3300_, v_lctx_u2082_3301_, v_exceptFVars_3302_);
lean_dec_ref(v_exceptFVars_3302_);
lean_dec_ref(v_lctx_u2082_3301_);
lean_dec_ref(v_lctx_u2081_3300_);
v_r_3304_ = lean_box(v_res_3303_);
return v_r_3304_;
}
}
static lean_object* _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; 
v___x_3306_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__1));
v___x_3307_ = lean_unsigned_to_nat(14u);
v___x_3308_ = lean_unsigned_to_nat(593u);
v___x_3309_ = ((lean_object*)(l_Lean_LocalContext_mkBinding___lam__0___closed__0));
v___x_3310_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_3311_ = l_mkPanicMessageWithDecl(v___x_3310_, v___x_3309_, v___x_3308_, v___x_3307_, v___x_3306_);
return v___x_3311_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0(lean_object* v_xs_3312_, lean_object* v_lctx_3313_, lean_object* v___x_3314_, uint8_t v_isLambda_3315_, uint8_t v_usedLetOnly_3316_, uint8_t v_generalizeNondepLet_3317_, lean_object* v_i_3318_, lean_object* v_x_3319_, lean_object* v_b_3320_){
_start:
{
lean_object* v_n_3322_; lean_object* v_ty_3323_; uint8_t v_bi_3324_; lean_object* v_x_3328_; lean_object* v___x_3329_; 
v_x_3328_ = lean_array_fget_borrowed(v_xs_3312_, v_i_3318_);
v___x_3329_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3313_, v_x_3328_);
if (!lean_is_scalar(v___x_3329_))
{
lean_object* v_val_3332_; 
v_val_3332_ = lean_ctor_get(v___x_3329_, 0);
lean_inc(v_val_3332_);
lean_dec_ref_known(v___x_3329_, 1);
if (lean_obj_tag(v_val_3332_) == 0)
{
lean_object* v_userName_3333_; lean_object* v_type_3334_; uint8_t v_bi_3335_; 
v_userName_3333_ = lean_ctor_get(v_val_3332_, 2);
lean_inc(v_userName_3333_);
v_type_3334_ = lean_ctor_get(v_val_3332_, 3);
lean_inc_ref(v_type_3334_);
v_bi_3335_ = lean_ctor_get_uint8(v_val_3332_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3332_, 4);
v_n_3322_ = v_userName_3333_;
v_ty_3323_ = v_type_3334_;
v_bi_3324_ = v_bi_3335_;
goto v___jp_3321_;
}
else
{
lean_object* v_userName_3336_; lean_object* v_type_3337_; lean_object* v_value_3338_; uint8_t v_nondep_3339_; uint8_t v___y_3345_; 
v_userName_3336_ = lean_ctor_get(v_val_3332_, 2);
lean_inc(v_userName_3336_);
v_type_3337_ = lean_ctor_get(v_val_3332_, 3);
lean_inc_ref(v_type_3337_);
v_value_3338_ = lean_ctor_get(v_val_3332_, 4);
lean_inc_ref(v_value_3338_);
v_nondep_3339_ = lean_ctor_get_uint8(v_val_3332_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3332_, 5);
if (v_nondep_3339_ == 0)
{
v___y_3345_ = v_nondep_3339_;
goto v___jp_3344_;
}
else
{
if (v_generalizeNondepLet_3317_ == 0)
{
v___y_3345_ = v_generalizeNondepLet_3317_;
goto v___jp_3344_;
}
else
{
uint8_t v___x_3350_; 
lean_dec_ref(v_value_3338_);
v___x_3350_ = 0;
v_n_3322_ = v_userName_3336_;
v_ty_3323_ = v_type_3337_;
v_bi_3324_ = v___x_3350_;
goto v___jp_3321_;
}
}
v___jp_3340_:
{
lean_object* v_ty_3341_; lean_object* v_val_3342_; lean_object* v___x_3343_; 
v_ty_3341_ = lean_expr_abstract_range(v_type_3337_, v_i_3318_, v_xs_3312_);
lean_dec_ref(v_type_3337_);
v_val_3342_ = lean_expr_abstract_range(v_value_3338_, v_i_3318_, v_xs_3312_);
lean_dec_ref(v_value_3338_);
v___x_3343_ = l_Lean_Expr_letE___override(v_userName_3336_, v_ty_3341_, v_val_3342_, v_b_3320_, v_nondep_3339_);
return v___x_3343_;
}
v___jp_3344_:
{
if (v_usedLetOnly_3316_ == 0)
{
goto v___jp_3340_;
}
else
{
if (v___y_3345_ == 0)
{
lean_object* v___x_3346_; uint8_t v___x_3347_; 
v___x_3346_ = lean_unsigned_to_nat(0u);
v___x_3347_ = lean_expr_has_loose_bvar(v_b_3320_, v___x_3346_);
if (v___x_3347_ == 0)
{
lean_object* v___x_3348_; lean_object* v___x_3349_; 
lean_dec_ref(v_value_3338_);
lean_dec_ref(v_type_3337_);
lean_dec(v_userName_3336_);
v___x_3348_ = lean_unsigned_to_nat(1u);
v___x_3349_ = lean_expr_lower_loose_bvars(v_b_3320_, v___x_3348_, v___x_3348_);
lean_dec_ref(v_b_3320_);
return v___x_3349_;
}
else
{
goto v___jp_3340_;
}
}
else
{
goto v___jp_3340_;
}
}
}
}
}
else
{
lean_object* v___x_3330_; lean_object* v___x_3331_; 
lean_dec_ref(v_b_3320_);
v___x_3330_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3331_ = l_panic___redArg(v___x_3314_, v___x_3330_);
return v___x_3331_;
}
v___jp_3321_:
{
lean_object* v_ty_3325_; 
v_ty_3325_ = lean_expr_abstract_range(v_ty_3323_, v_i_3318_, v_xs_3312_);
lean_dec_ref(v_ty_3323_);
if (v_isLambda_3315_ == 0)
{
lean_object* v___x_3326_; 
v___x_3326_ = l_Lean_mkForall(v_n_3322_, v_bi_3324_, v_ty_3325_, v_b_3320_);
return v___x_3326_;
}
else
{
lean_object* v___x_3327_; 
v___x_3327_ = l_Lean_mkLambda(v_n_3322_, v_bi_3324_, v_ty_3325_, v_b_3320_);
return v___x_3327_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0___boxed(lean_object* v_xs_3351_, lean_object* v_lctx_3352_, lean_object* v___x_3353_, lean_object* v_isLambda_3354_, lean_object* v_usedLetOnly_3355_, lean_object* v_generalizeNondepLet_3356_, lean_object* v_i_3357_, lean_object* v_x_3358_, lean_object* v_b_3359_){
_start:
{
uint8_t v_isLambda_boxed_3360_; uint8_t v_usedLetOnly_boxed_3361_; uint8_t v_generalizeNondepLet_boxed_3362_; lean_object* v_res_3363_; 
v_isLambda_boxed_3360_ = lean_unbox(v_isLambda_3354_);
v_usedLetOnly_boxed_3361_ = lean_unbox(v_usedLetOnly_3355_);
v_generalizeNondepLet_boxed_3362_ = lean_unbox(v_generalizeNondepLet_3356_);
v_res_3363_ = l_Lean_LocalContext_mkBinding___lam__0(v_xs_3351_, v_lctx_3352_, v___x_3353_, v_isLambda_boxed_3360_, v_usedLetOnly_boxed_3361_, v_generalizeNondepLet_boxed_3362_, v_i_3357_, v_x_3358_, v_b_3359_);
lean_dec(v_i_3357_);
lean_dec_ref(v___x_3353_);
lean_dec_ref(v_lctx_3352_);
lean_dec_ref(v_xs_3351_);
return v_res_3363_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding(uint8_t v_isLambda_3364_, lean_object* v_lctx_3365_, lean_object* v_xs_3366_, lean_object* v_b_3367_, uint8_t v_usedLetOnly_3368_, uint8_t v_generalizeNondepLet_3369_){
_start:
{
lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___f_3374_; lean_object* v_b_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; 
v___x_3370_ = l_Lean_instInhabitedExpr;
v___x_3371_ = lean_box(v_isLambda_3364_);
v___x_3372_ = lean_box(v_usedLetOnly_3368_);
v___x_3373_ = lean_box(v_generalizeNondepLet_3369_);
lean_inc_ref(v_xs_3366_);
v___f_3374_ = lean_alloc_closure((void*)(l_Lean_LocalContext_mkBinding___lam__0___boxed), 9, 6);
lean_closure_set(v___f_3374_, 0, v_xs_3366_);
lean_closure_set(v___f_3374_, 1, v_lctx_3365_);
lean_closure_set(v___f_3374_, 2, v___x_3370_);
lean_closure_set(v___f_3374_, 3, v___x_3371_);
lean_closure_set(v___f_3374_, 4, v___x_3372_);
lean_closure_set(v___f_3374_, 5, v___x_3373_);
v_b_3375_ = lean_expr_abstract(v_b_3367_, v_xs_3366_);
v___x_3376_ = lean_array_get_size(v_xs_3366_);
lean_dec_ref(v_xs_3366_);
v___x_3377_ = l_Nat_foldRev___redArg(v___x_3376_, v___f_3374_, v_b_3375_);
return v___x_3377_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___boxed(lean_object* v_isLambda_3378_, lean_object* v_lctx_3379_, lean_object* v_xs_3380_, lean_object* v_b_3381_, lean_object* v_usedLetOnly_3382_, lean_object* v_generalizeNondepLet_3383_){
_start:
{
uint8_t v_isLambda_boxed_3384_; uint8_t v_usedLetOnly_boxed_3385_; uint8_t v_generalizeNondepLet_boxed_3386_; lean_object* v_res_3387_; 
v_isLambda_boxed_3384_ = lean_unbox(v_isLambda_3378_);
v_usedLetOnly_boxed_3385_ = lean_unbox(v_usedLetOnly_3382_);
v_generalizeNondepLet_boxed_3386_ = lean_unbox(v_generalizeNondepLet_3383_);
v_res_3387_ = l_Lean_LocalContext_mkBinding(v_isLambda_boxed_3384_, v_lctx_3379_, v_xs_3380_, v_b_3381_, v_usedLetOnly_boxed_3385_, v_generalizeNondepLet_boxed_3386_);
lean_dec_ref(v_b_3381_);
return v_res_3387_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(lean_object* v_xs_3388_, lean_object* v_lctx_3389_, uint8_t v_usedLetOnly_3390_, uint8_t v_generalizeNondepLet_3391_, lean_object* v_x_3392_, lean_object* v_x_3393_){
_start:
{
lean_object* v_zero_3394_; uint8_t v_isZero_3395_; 
v_zero_3394_ = lean_unsigned_to_nat(0u);
v_isZero_3395_ = lean_nat_dec_eq(v_x_3392_, v_zero_3394_);
if (v_isZero_3395_ == 1)
{
lean_dec(v_x_3392_);
return v_x_3393_;
}
else
{
lean_object* v_one_3396_; lean_object* v_n_3397_; lean_object* v_n_3399_; lean_object* v_ty_3400_; uint8_t v_bi_3401_; lean_object* v_x_3405_; lean_object* v___x_3406_; 
v_one_3396_ = lean_unsigned_to_nat(1u);
v_n_3397_ = lean_nat_sub(v_x_3392_, v_one_3396_);
lean_dec(v_x_3392_);
v_x_3405_ = lean_array_fget_borrowed(v_xs_3388_, v_n_3397_);
v___x_3406_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3389_, v_x_3405_);
if (!lean_is_scalar(v___x_3406_))
{
lean_object* v_val_3410_; 
v_val_3410_ = lean_ctor_get(v___x_3406_, 0);
lean_inc(v_val_3410_);
lean_dec_ref_known(v___x_3406_, 1);
if (lean_obj_tag(v_val_3410_) == 0)
{
lean_object* v_userName_3411_; lean_object* v_type_3412_; uint8_t v_bi_3413_; 
v_userName_3411_ = lean_ctor_get(v_val_3410_, 2);
lean_inc(v_userName_3411_);
v_type_3412_ = lean_ctor_get(v_val_3410_, 3);
lean_inc_ref(v_type_3412_);
v_bi_3413_ = lean_ctor_get_uint8(v_val_3410_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3410_, 4);
v_n_3399_ = v_userName_3411_;
v_ty_3400_ = v_type_3412_;
v_bi_3401_ = v_bi_3413_;
goto v___jp_3398_;
}
else
{
lean_object* v_userName_3414_; lean_object* v_type_3415_; lean_object* v_value_3416_; uint8_t v_nondep_3417_; uint8_t v___y_3424_; 
v_userName_3414_ = lean_ctor_get(v_val_3410_, 2);
lean_inc(v_userName_3414_);
v_type_3415_ = lean_ctor_get(v_val_3410_, 3);
lean_inc_ref(v_type_3415_);
v_value_3416_ = lean_ctor_get(v_val_3410_, 4);
lean_inc_ref(v_value_3416_);
v_nondep_3417_ = lean_ctor_get_uint8(v_val_3410_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3410_, 5);
if (v_nondep_3417_ == 0)
{
v___y_3424_ = v_nondep_3417_;
goto v___jp_3423_;
}
else
{
if (v_generalizeNondepLet_3391_ == 0)
{
v___y_3424_ = v_generalizeNondepLet_3391_;
goto v___jp_3423_;
}
else
{
uint8_t v___x_3428_; 
lean_dec_ref(v_value_3416_);
v___x_3428_ = 0;
v_n_3399_ = v_userName_3414_;
v_ty_3400_ = v_type_3415_;
v_bi_3401_ = v___x_3428_;
goto v___jp_3398_;
}
}
v___jp_3418_:
{
lean_object* v_ty_3419_; lean_object* v_val_3420_; lean_object* v___x_3421_; 
v_ty_3419_ = lean_expr_abstract_range(v_type_3415_, v_n_3397_, v_xs_3388_);
lean_dec_ref(v_type_3415_);
v_val_3420_ = lean_expr_abstract_range(v_value_3416_, v_n_3397_, v_xs_3388_);
lean_dec_ref(v_value_3416_);
v___x_3421_ = l_Lean_Expr_letE___override(v_userName_3414_, v_ty_3419_, v_val_3420_, v_x_3393_, v_nondep_3417_);
v_x_3392_ = v_n_3397_;
v_x_3393_ = v___x_3421_;
goto _start;
}
v___jp_3423_:
{
if (v_usedLetOnly_3390_ == 0)
{
goto v___jp_3418_;
}
else
{
if (v___y_3424_ == 0)
{
uint8_t v___x_3425_; 
v___x_3425_ = lean_expr_has_loose_bvar(v_x_3393_, v_zero_3394_);
if (v___x_3425_ == 0)
{
lean_object* v___x_3426_; 
lean_dec_ref(v_value_3416_);
lean_dec_ref(v_type_3415_);
lean_dec(v_userName_3414_);
v___x_3426_ = lean_expr_lower_loose_bvars(v_x_3393_, v_one_3396_, v_one_3396_);
lean_dec_ref(v_x_3393_);
v_x_3392_ = v_n_3397_;
v_x_3393_ = v___x_3426_;
goto _start;
}
else
{
goto v___jp_3418_;
}
}
else
{
goto v___jp_3418_;
}
}
}
}
}
else
{
lean_object* v___x_3407_; lean_object* v___x_3408_; 
lean_dec_ref(v_x_3393_);
v___x_3407_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3408_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3407_);
v_x_3392_ = v_n_3397_;
v_x_3393_ = v___x_3408_;
goto _start;
}
v___jp_3398_:
{
lean_object* v_ty_3402_; lean_object* v___x_3403_; 
v_ty_3402_ = lean_expr_abstract_range(v_ty_3400_, v_n_3397_, v_xs_3388_);
lean_dec_ref(v_ty_3400_);
v___x_3403_ = l_Lean_mkLambda(v_n_3399_, v_bi_3401_, v_ty_3402_, v_x_3393_);
v_x_3392_ = v_n_3397_;
v_x_3393_ = v___x_3403_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0___boxed(lean_object* v_xs_3429_, lean_object* v_lctx_3430_, lean_object* v_usedLetOnly_3431_, lean_object* v_generalizeNondepLet_3432_, lean_object* v_x_3433_, lean_object* v_x_3434_){
_start:
{
uint8_t v_usedLetOnly_boxed_3435_; uint8_t v_generalizeNondepLet_boxed_3436_; lean_object* v_res_3437_; 
v_usedLetOnly_boxed_3435_ = lean_unbox(v_usedLetOnly_3431_);
v_generalizeNondepLet_boxed_3436_ = lean_unbox(v_generalizeNondepLet_3432_);
v_res_3437_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3429_, v_lctx_3430_, v_usedLetOnly_boxed_3435_, v_generalizeNondepLet_boxed_3436_, v_x_3433_, v_x_3434_);
lean_dec_ref(v_lctx_3430_);
lean_dec_ref(v_xs_3429_);
return v_res_3437_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(lean_object* v_xs_3438_, lean_object* v_lctx_3439_, uint8_t v_usedLetOnly_3440_, uint8_t v_generalizeNondepLet_3441_, lean_object* v_x_3442_, lean_object* v_x_3443_){
_start:
{
lean_object* v_zero_3444_; uint8_t v_isZero_3445_; 
v_zero_3444_ = lean_unsigned_to_nat(0u);
v_isZero_3445_ = lean_nat_dec_eq(v_x_3442_, v_zero_3444_);
if (v_isZero_3445_ == 1)
{
return v_x_3443_;
}
else
{
lean_object* v_one_3446_; lean_object* v_n_3447_; lean_object* v_n_3449_; lean_object* v_ty_3450_; uint8_t v_bi_3451_; lean_object* v_x_3455_; lean_object* v___x_3456_; 
v_one_3446_ = lean_unsigned_to_nat(1u);
v_n_3447_ = lean_nat_sub(v_x_3442_, v_one_3446_);
v_x_3455_ = lean_array_fget_borrowed(v_xs_3438_, v_n_3447_);
v___x_3456_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3439_, v_x_3455_);
if (!lean_is_scalar(v___x_3456_))
{
lean_object* v_val_3460_; 
v_val_3460_ = lean_ctor_get(v___x_3456_, 0);
lean_inc(v_val_3460_);
lean_dec_ref_known(v___x_3456_, 1);
if (lean_obj_tag(v_val_3460_) == 0)
{
lean_object* v_userName_3461_; lean_object* v_type_3462_; uint8_t v_bi_3463_; 
v_userName_3461_ = lean_ctor_get(v_val_3460_, 2);
lean_inc(v_userName_3461_);
v_type_3462_ = lean_ctor_get(v_val_3460_, 3);
lean_inc_ref(v_type_3462_);
v_bi_3463_ = lean_ctor_get_uint8(v_val_3460_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3460_, 4);
v_n_3449_ = v_userName_3461_;
v_ty_3450_ = v_type_3462_;
v_bi_3451_ = v_bi_3463_;
goto v___jp_3448_;
}
else
{
lean_object* v_userName_3464_; lean_object* v_type_3465_; lean_object* v_value_3466_; uint8_t v_nondep_3467_; uint8_t v___y_3474_; 
v_userName_3464_ = lean_ctor_get(v_val_3460_, 2);
lean_inc(v_userName_3464_);
v_type_3465_ = lean_ctor_get(v_val_3460_, 3);
lean_inc_ref(v_type_3465_);
v_value_3466_ = lean_ctor_get(v_val_3460_, 4);
lean_inc_ref(v_value_3466_);
v_nondep_3467_ = lean_ctor_get_uint8(v_val_3460_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3460_, 5);
if (v_nondep_3467_ == 0)
{
v___y_3474_ = v_nondep_3467_;
goto v___jp_3473_;
}
else
{
if (v_generalizeNondepLet_3441_ == 0)
{
v___y_3474_ = v_generalizeNondepLet_3441_;
goto v___jp_3473_;
}
else
{
uint8_t v___x_3478_; 
lean_dec_ref(v_value_3466_);
v___x_3478_ = 0;
v_n_3449_ = v_userName_3464_;
v_ty_3450_ = v_type_3465_;
v_bi_3451_ = v___x_3478_;
goto v___jp_3448_;
}
}
v___jp_3468_:
{
lean_object* v_ty_3469_; lean_object* v_val_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; 
v_ty_3469_ = lean_expr_abstract_range(v_type_3465_, v_n_3447_, v_xs_3438_);
lean_dec_ref(v_type_3465_);
v_val_3470_ = lean_expr_abstract_range(v_value_3466_, v_n_3447_, v_xs_3438_);
lean_dec_ref(v_value_3466_);
v___x_3471_ = l_Lean_Expr_letE___override(v_userName_3464_, v_ty_3469_, v_val_3470_, v_x_3443_, v_nondep_3467_);
v___x_3472_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3438_, v_lctx_3439_, v_usedLetOnly_3440_, v_generalizeNondepLet_3441_, v_n_3447_, v___x_3471_);
return v___x_3472_;
}
v___jp_3473_:
{
if (v_usedLetOnly_3440_ == 0)
{
goto v___jp_3468_;
}
else
{
if (v___y_3474_ == 0)
{
uint8_t v___x_3475_; 
v___x_3475_ = lean_expr_has_loose_bvar(v_x_3443_, v_zero_3444_);
if (v___x_3475_ == 0)
{
lean_object* v___x_3476_; lean_object* v___x_3477_; 
lean_dec_ref(v_value_3466_);
lean_dec_ref(v_type_3465_);
lean_dec(v_userName_3464_);
v___x_3476_ = lean_expr_lower_loose_bvars(v_x_3443_, v_one_3446_, v_one_3446_);
lean_dec_ref(v_x_3443_);
v___x_3477_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3438_, v_lctx_3439_, v_usedLetOnly_3440_, v_generalizeNondepLet_3441_, v_n_3447_, v___x_3476_);
return v___x_3477_;
}
else
{
goto v___jp_3468_;
}
}
else
{
goto v___jp_3468_;
}
}
}
}
}
else
{
lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; 
lean_dec_ref(v_x_3443_);
v___x_3457_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3458_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3457_);
v___x_3459_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3438_, v_lctx_3439_, v_usedLetOnly_3440_, v_generalizeNondepLet_3441_, v_n_3447_, v___x_3458_);
return v___x_3459_;
}
v___jp_3448_:
{
lean_object* v_ty_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; 
v_ty_3452_ = lean_expr_abstract_range(v_ty_3450_, v_n_3447_, v_xs_3438_);
lean_dec_ref(v_ty_3450_);
v___x_3453_ = l_Lean_mkLambda(v_n_3449_, v_bi_3451_, v_ty_3452_, v_x_3443_);
v___x_3454_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3438_, v_lctx_3439_, v_usedLetOnly_3440_, v_generalizeNondepLet_3441_, v_n_3447_, v___x_3453_);
return v___x_3454_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0___boxed(lean_object* v_xs_3479_, lean_object* v_lctx_3480_, lean_object* v_usedLetOnly_3481_, lean_object* v_generalizeNondepLet_3482_, lean_object* v_x_3483_, lean_object* v_x_3484_){
_start:
{
uint8_t v_usedLetOnly_boxed_3485_; uint8_t v_generalizeNondepLet_boxed_3486_; lean_object* v_res_3487_; 
v_usedLetOnly_boxed_3485_ = lean_unbox(v_usedLetOnly_3481_);
v_generalizeNondepLet_boxed_3486_ = lean_unbox(v_generalizeNondepLet_3482_);
v_res_3487_ = l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(v_xs_3479_, v_lctx_3480_, v_usedLetOnly_boxed_3485_, v_generalizeNondepLet_boxed_3486_, v_x_3483_, v_x_3484_);
lean_dec(v_x_3483_);
lean_dec_ref(v_lctx_3480_);
lean_dec_ref(v_xs_3479_);
return v_res_3487_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda(lean_object* v_lctx_3488_, lean_object* v_xs_3489_, lean_object* v_b_3490_, uint8_t v_usedLetOnly_3491_, uint8_t v_generalizeNondepLet_3492_){
_start:
{
lean_object* v_b_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; 
v_b_3493_ = lean_expr_abstract(v_b_3490_, v_xs_3489_);
v___x_3494_ = lean_array_get_size(v_xs_3489_);
v___x_3495_ = l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(v_xs_3489_, v_lctx_3488_, v_usedLetOnly_3491_, v_generalizeNondepLet_3492_, v___x_3494_, v_b_3493_);
return v___x_3495_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda___boxed(lean_object* v_lctx_3496_, lean_object* v_xs_3497_, lean_object* v_b_3498_, lean_object* v_usedLetOnly_3499_, lean_object* v_generalizeNondepLet_3500_){
_start:
{
uint8_t v_usedLetOnly_boxed_3501_; uint8_t v_generalizeNondepLet_boxed_3502_; lean_object* v_res_3503_; 
v_usedLetOnly_boxed_3501_ = lean_unbox(v_usedLetOnly_3499_);
v_generalizeNondepLet_boxed_3502_ = lean_unbox(v_generalizeNondepLet_3500_);
v_res_3503_ = l_Lean_LocalContext_mkLambda(v_lctx_3496_, v_xs_3497_, v_b_3498_, v_usedLetOnly_boxed_3501_, v_generalizeNondepLet_boxed_3502_);
lean_dec_ref(v_b_3498_);
lean_dec_ref(v_xs_3497_);
lean_dec_ref(v_lctx_3496_);
return v_res_3503_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(lean_object* v_xs_3504_, lean_object* v_lctx_3505_, uint8_t v_usedLetOnly_3506_, uint8_t v_generalizeNondepLet_3507_, lean_object* v_x_3508_, lean_object* v_x_3509_){
_start:
{
lean_object* v_zero_3510_; uint8_t v_isZero_3511_; 
v_zero_3510_ = lean_unsigned_to_nat(0u);
v_isZero_3511_ = lean_nat_dec_eq(v_x_3508_, v_zero_3510_);
if (v_isZero_3511_ == 1)
{
lean_dec(v_x_3508_);
return v_x_3509_;
}
else
{
lean_object* v_one_3512_; lean_object* v_n_3513_; lean_object* v_n_3515_; lean_object* v_ty_3516_; uint8_t v_bi_3517_; lean_object* v_x_3521_; lean_object* v___x_3522_; 
v_one_3512_ = lean_unsigned_to_nat(1u);
v_n_3513_ = lean_nat_sub(v_x_3508_, v_one_3512_);
lean_dec(v_x_3508_);
v_x_3521_ = lean_array_fget_borrowed(v_xs_3504_, v_n_3513_);
v___x_3522_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3505_, v_x_3521_);
if (!lean_is_scalar(v___x_3522_))
{
lean_object* v_val_3526_; 
v_val_3526_ = lean_ctor_get(v___x_3522_, 0);
lean_inc(v_val_3526_);
lean_dec_ref_known(v___x_3522_, 1);
if (lean_obj_tag(v_val_3526_) == 0)
{
lean_object* v_userName_3527_; lean_object* v_type_3528_; uint8_t v_bi_3529_; 
v_userName_3527_ = lean_ctor_get(v_val_3526_, 2);
lean_inc(v_userName_3527_);
v_type_3528_ = lean_ctor_get(v_val_3526_, 3);
lean_inc_ref(v_type_3528_);
v_bi_3529_ = lean_ctor_get_uint8(v_val_3526_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3526_, 4);
v_n_3515_ = v_userName_3527_;
v_ty_3516_ = v_type_3528_;
v_bi_3517_ = v_bi_3529_;
goto v___jp_3514_;
}
else
{
lean_object* v_userName_3530_; lean_object* v_type_3531_; lean_object* v_value_3532_; uint8_t v_nondep_3533_; uint8_t v___y_3540_; 
v_userName_3530_ = lean_ctor_get(v_val_3526_, 2);
lean_inc(v_userName_3530_);
v_type_3531_ = lean_ctor_get(v_val_3526_, 3);
lean_inc_ref(v_type_3531_);
v_value_3532_ = lean_ctor_get(v_val_3526_, 4);
lean_inc_ref(v_value_3532_);
v_nondep_3533_ = lean_ctor_get_uint8(v_val_3526_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3526_, 5);
if (v_nondep_3533_ == 0)
{
v___y_3540_ = v_nondep_3533_;
goto v___jp_3539_;
}
else
{
if (v_generalizeNondepLet_3507_ == 0)
{
v___y_3540_ = v_generalizeNondepLet_3507_;
goto v___jp_3539_;
}
else
{
uint8_t v___x_3544_; 
lean_dec_ref(v_value_3532_);
v___x_3544_ = 0;
v_n_3515_ = v_userName_3530_;
v_ty_3516_ = v_type_3531_;
v_bi_3517_ = v___x_3544_;
goto v___jp_3514_;
}
}
v___jp_3534_:
{
lean_object* v_ty_3535_; lean_object* v_val_3536_; lean_object* v___x_3537_; 
v_ty_3535_ = lean_expr_abstract_range(v_type_3531_, v_n_3513_, v_xs_3504_);
lean_dec_ref(v_type_3531_);
v_val_3536_ = lean_expr_abstract_range(v_value_3532_, v_n_3513_, v_xs_3504_);
lean_dec_ref(v_value_3532_);
v___x_3537_ = l_Lean_Expr_letE___override(v_userName_3530_, v_ty_3535_, v_val_3536_, v_x_3509_, v_nondep_3533_);
v_x_3508_ = v_n_3513_;
v_x_3509_ = v___x_3537_;
goto _start;
}
v___jp_3539_:
{
if (v_usedLetOnly_3506_ == 0)
{
goto v___jp_3534_;
}
else
{
if (v___y_3540_ == 0)
{
uint8_t v___x_3541_; 
v___x_3541_ = lean_expr_has_loose_bvar(v_x_3509_, v_zero_3510_);
if (v___x_3541_ == 0)
{
lean_object* v___x_3542_; 
lean_dec_ref(v_value_3532_);
lean_dec_ref(v_type_3531_);
lean_dec(v_userName_3530_);
v___x_3542_ = lean_expr_lower_loose_bvars(v_x_3509_, v_one_3512_, v_one_3512_);
lean_dec_ref(v_x_3509_);
v_x_3508_ = v_n_3513_;
v_x_3509_ = v___x_3542_;
goto _start;
}
else
{
goto v___jp_3534_;
}
}
else
{
goto v___jp_3534_;
}
}
}
}
}
else
{
lean_object* v___x_3523_; lean_object* v___x_3524_; 
lean_dec_ref(v_x_3509_);
v___x_3523_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3524_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3523_);
v_x_3508_ = v_n_3513_;
v_x_3509_ = v___x_3524_;
goto _start;
}
v___jp_3514_:
{
lean_object* v_ty_3518_; lean_object* v___x_3519_; 
v_ty_3518_ = lean_expr_abstract_range(v_ty_3516_, v_n_3513_, v_xs_3504_);
lean_dec_ref(v_ty_3516_);
v___x_3519_ = l_Lean_mkForall(v_n_3515_, v_bi_3517_, v_ty_3518_, v_x_3509_);
v_x_3508_ = v_n_3513_;
v_x_3509_ = v___x_3519_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0___boxed(lean_object* v_xs_3545_, lean_object* v_lctx_3546_, lean_object* v_usedLetOnly_3547_, lean_object* v_generalizeNondepLet_3548_, lean_object* v_x_3549_, lean_object* v_x_3550_){
_start:
{
uint8_t v_usedLetOnly_boxed_3551_; uint8_t v_generalizeNondepLet_boxed_3552_; lean_object* v_res_3553_; 
v_usedLetOnly_boxed_3551_ = lean_unbox(v_usedLetOnly_3547_);
v_generalizeNondepLet_boxed_3552_ = lean_unbox(v_generalizeNondepLet_3548_);
v_res_3553_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3545_, v_lctx_3546_, v_usedLetOnly_boxed_3551_, v_generalizeNondepLet_boxed_3552_, v_x_3549_, v_x_3550_);
lean_dec_ref(v_lctx_3546_);
lean_dec_ref(v_xs_3545_);
return v_res_3553_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(lean_object* v_xs_3554_, lean_object* v_lctx_3555_, uint8_t v_usedLetOnly_3556_, uint8_t v_generalizeNondepLet_3557_, lean_object* v_x_3558_, lean_object* v_x_3559_){
_start:
{
lean_object* v_zero_3560_; uint8_t v_isZero_3561_; 
v_zero_3560_ = lean_unsigned_to_nat(0u);
v_isZero_3561_ = lean_nat_dec_eq(v_x_3558_, v_zero_3560_);
if (v_isZero_3561_ == 1)
{
return v_x_3559_;
}
else
{
lean_object* v_one_3562_; lean_object* v_n_3563_; lean_object* v_n_3565_; lean_object* v_ty_3566_; uint8_t v_bi_3567_; lean_object* v_x_3571_; lean_object* v___x_3572_; 
v_one_3562_ = lean_unsigned_to_nat(1u);
v_n_3563_ = lean_nat_sub(v_x_3558_, v_one_3562_);
v_x_3571_ = lean_array_fget_borrowed(v_xs_3554_, v_n_3563_);
v___x_3572_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3555_, v_x_3571_);
if (!lean_is_scalar(v___x_3572_))
{
lean_object* v_val_3576_; 
v_val_3576_ = lean_ctor_get(v___x_3572_, 0);
lean_inc(v_val_3576_);
lean_dec_ref_known(v___x_3572_, 1);
if (lean_obj_tag(v_val_3576_) == 0)
{
lean_object* v_userName_3577_; lean_object* v_type_3578_; uint8_t v_bi_3579_; 
v_userName_3577_ = lean_ctor_get(v_val_3576_, 2);
lean_inc(v_userName_3577_);
v_type_3578_ = lean_ctor_get(v_val_3576_, 3);
lean_inc_ref(v_type_3578_);
v_bi_3579_ = lean_ctor_get_uint8(v_val_3576_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3576_, 4);
v_n_3565_ = v_userName_3577_;
v_ty_3566_ = v_type_3578_;
v_bi_3567_ = v_bi_3579_;
goto v___jp_3564_;
}
else
{
lean_object* v_userName_3580_; lean_object* v_type_3581_; lean_object* v_value_3582_; uint8_t v_nondep_3583_; uint8_t v___y_3590_; 
v_userName_3580_ = lean_ctor_get(v_val_3576_, 2);
lean_inc(v_userName_3580_);
v_type_3581_ = lean_ctor_get(v_val_3576_, 3);
lean_inc_ref(v_type_3581_);
v_value_3582_ = lean_ctor_get(v_val_3576_, 4);
lean_inc_ref(v_value_3582_);
v_nondep_3583_ = lean_ctor_get_uint8(v_val_3576_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3576_, 5);
if (v_nondep_3583_ == 0)
{
v___y_3590_ = v_nondep_3583_;
goto v___jp_3589_;
}
else
{
if (v_generalizeNondepLet_3557_ == 0)
{
v___y_3590_ = v_generalizeNondepLet_3557_;
goto v___jp_3589_;
}
else
{
uint8_t v___x_3594_; 
lean_dec_ref(v_value_3582_);
v___x_3594_ = 0;
v_n_3565_ = v_userName_3580_;
v_ty_3566_ = v_type_3581_;
v_bi_3567_ = v___x_3594_;
goto v___jp_3564_;
}
}
v___jp_3584_:
{
lean_object* v_ty_3585_; lean_object* v_val_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; 
v_ty_3585_ = lean_expr_abstract_range(v_type_3581_, v_n_3563_, v_xs_3554_);
lean_dec_ref(v_type_3581_);
v_val_3586_ = lean_expr_abstract_range(v_value_3582_, v_n_3563_, v_xs_3554_);
lean_dec_ref(v_value_3582_);
v___x_3587_ = l_Lean_Expr_letE___override(v_userName_3580_, v_ty_3585_, v_val_3586_, v_x_3559_, v_nondep_3583_);
v___x_3588_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3554_, v_lctx_3555_, v_usedLetOnly_3556_, v_generalizeNondepLet_3557_, v_n_3563_, v___x_3587_);
return v___x_3588_;
}
v___jp_3589_:
{
if (v_usedLetOnly_3556_ == 0)
{
goto v___jp_3584_;
}
else
{
if (v___y_3590_ == 0)
{
uint8_t v___x_3591_; 
v___x_3591_ = lean_expr_has_loose_bvar(v_x_3559_, v_zero_3560_);
if (v___x_3591_ == 0)
{
lean_object* v___x_3592_; lean_object* v___x_3593_; 
lean_dec_ref(v_value_3582_);
lean_dec_ref(v_type_3581_);
lean_dec(v_userName_3580_);
v___x_3592_ = lean_expr_lower_loose_bvars(v_x_3559_, v_one_3562_, v_one_3562_);
lean_dec_ref(v_x_3559_);
v___x_3593_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3554_, v_lctx_3555_, v_usedLetOnly_3556_, v_generalizeNondepLet_3557_, v_n_3563_, v___x_3592_);
return v___x_3593_;
}
else
{
goto v___jp_3584_;
}
}
else
{
goto v___jp_3584_;
}
}
}
}
}
else
{
lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; 
lean_dec_ref(v_x_3559_);
v___x_3573_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3574_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3573_);
v___x_3575_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3554_, v_lctx_3555_, v_usedLetOnly_3556_, v_generalizeNondepLet_3557_, v_n_3563_, v___x_3574_);
return v___x_3575_;
}
v___jp_3564_:
{
lean_object* v_ty_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; 
v_ty_3568_ = lean_expr_abstract_range(v_ty_3566_, v_n_3563_, v_xs_3554_);
lean_dec_ref(v_ty_3566_);
v___x_3569_ = l_Lean_mkForall(v_n_3565_, v_bi_3567_, v_ty_3568_, v_x_3559_);
v___x_3570_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3554_, v_lctx_3555_, v_usedLetOnly_3556_, v_generalizeNondepLet_3557_, v_n_3563_, v___x_3569_);
return v___x_3570_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0___boxed(lean_object* v_xs_3595_, lean_object* v_lctx_3596_, lean_object* v_usedLetOnly_3597_, lean_object* v_generalizeNondepLet_3598_, lean_object* v_x_3599_, lean_object* v_x_3600_){
_start:
{
uint8_t v_usedLetOnly_boxed_3601_; uint8_t v_generalizeNondepLet_boxed_3602_; lean_object* v_res_3603_; 
v_usedLetOnly_boxed_3601_ = lean_unbox(v_usedLetOnly_3597_);
v_generalizeNondepLet_boxed_3602_ = lean_unbox(v_generalizeNondepLet_3598_);
v_res_3603_ = l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(v_xs_3595_, v_lctx_3596_, v_usedLetOnly_boxed_3601_, v_generalizeNondepLet_boxed_3602_, v_x_3599_, v_x_3600_);
lean_dec(v_x_3599_);
lean_dec_ref(v_lctx_3596_);
lean_dec_ref(v_xs_3595_);
return v_res_3603_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall(lean_object* v_lctx_3604_, lean_object* v_xs_3605_, lean_object* v_b_3606_, uint8_t v_usedLetOnly_3607_, uint8_t v_generalizeNondepLet_3608_){
_start:
{
lean_object* v_b_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; 
v_b_3609_ = lean_expr_abstract(v_b_3606_, v_xs_3605_);
v___x_3610_ = lean_array_get_size(v_xs_3605_);
v___x_3611_ = l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(v_xs_3605_, v_lctx_3604_, v_usedLetOnly_3607_, v_generalizeNondepLet_3608_, v___x_3610_, v_b_3609_);
return v___x_3611_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall___boxed(lean_object* v_lctx_3612_, lean_object* v_xs_3613_, lean_object* v_b_3614_, lean_object* v_usedLetOnly_3615_, lean_object* v_generalizeNondepLet_3616_){
_start:
{
uint8_t v_usedLetOnly_boxed_3617_; uint8_t v_generalizeNondepLet_boxed_3618_; lean_object* v_res_3619_; 
v_usedLetOnly_boxed_3617_ = lean_unbox(v_usedLetOnly_3615_);
v_generalizeNondepLet_boxed_3618_ = lean_unbox(v_generalizeNondepLet_3616_);
v_res_3619_ = l_Lean_LocalContext_mkForall(v_lctx_3612_, v_xs_3613_, v_b_3614_, v_usedLetOnly_boxed_3617_, v_generalizeNondepLet_boxed_3618_);
lean_dec_ref(v_b_3614_);
lean_dec_ref(v_xs_3613_);
lean_dec_ref(v_lctx_3612_);
return v_res_3619_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg___lam__0(lean_object* v_toPure_3620_, lean_object* v_p_3621_, lean_object* v_d_3622_){
_start:
{
if (!lean_is_scalar(v_d_3622_))
{
lean_object* v_val_3626_; lean_object* v___x_3627_; 
lean_dec(v_toPure_3620_);
v_val_3626_ = lean_ctor_get(v_d_3622_, 0);
lean_inc(v_val_3626_);
lean_dec_ref_known(v_d_3622_, 1);
v___x_3627_ = lean_apply_1(v_p_3621_, v_val_3626_);
return v___x_3627_;
}
else
{
uint8_t v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; 
lean_dec(v_p_3621_);
v___x_3623_ = 0;
v___x_3624_ = lean_box(v___x_3623_);
v___x_3625_ = lean_apply_2(v_toPure_3620_, lean_box(0), v___x_3624_);
return v___x_3625_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg(lean_object* v_inst_3628_, lean_object* v_lctx_3629_, lean_object* v_p_3630_){
_start:
{
lean_object* v_toApplicative_3631_; lean_object* v_decls_3632_; lean_object* v_toPure_3633_; lean_object* v___f_3634_; lean_object* v___x_3635_; 
v_toApplicative_3631_ = lean_ctor_get(v_inst_3628_, 0);
v_decls_3632_ = lean_ctor_get(v_lctx_3629_, 1);
lean_inc_ref(v_decls_3632_);
lean_dec_ref(v_lctx_3629_);
v_toPure_3633_ = lean_ctor_get(v_toApplicative_3631_, 1);
lean_inc(v_toPure_3633_);
v___f_3634_ = lean_alloc_closure((void*)(l_Lean_LocalContext_anyM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3634_, 0, v_toPure_3633_);
lean_closure_set(v___f_3634_, 1, v_p_3630_);
v___x_3635_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3628_, v_decls_3632_, v___f_3634_);
return v___x_3635_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM(lean_object* v_m_3636_, lean_object* v_inst_3637_, lean_object* v_lctx_3638_, lean_object* v_p_3639_){
_start:
{
lean_object* v_toApplicative_3640_; lean_object* v_decls_3641_; lean_object* v_toPure_3642_; lean_object* v___f_3643_; lean_object* v___x_3644_; 
v_toApplicative_3640_ = lean_ctor_get(v_inst_3637_, 0);
v_decls_3641_ = lean_ctor_get(v_lctx_3638_, 1);
lean_inc_ref(v_decls_3641_);
lean_dec_ref(v_lctx_3638_);
v_toPure_3642_ = lean_ctor_get(v_toApplicative_3640_, 1);
lean_inc(v_toPure_3642_);
v___f_3643_ = lean_alloc_closure((void*)(l_Lean_LocalContext_anyM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3643_, 0, v_toPure_3642_);
lean_closure_set(v___f_3643_, 1, v_p_3639_);
v___x_3644_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3637_, v_decls_3641_, v___f_3643_);
return v___x_3644_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0(lean_object* v_toPure_3645_, uint8_t v_b_3646_){
_start:
{
if (v_b_3646_ == 0)
{
uint8_t v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; 
v___x_3647_ = 1;
v___x_3648_ = lean_box(v___x_3647_);
v___x_3649_ = lean_apply_2(v_toPure_3645_, lean_box(0), v___x_3648_);
return v___x_3649_;
}
else
{
uint8_t v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; 
v___x_3650_ = 0;
v___x_3651_ = lean_box(v___x_3650_);
v___x_3652_ = lean_apply_2(v_toPure_3645_, lean_box(0), v___x_3651_);
return v___x_3652_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0___boxed(lean_object* v_toPure_3653_, lean_object* v_b_3654_){
_start:
{
uint8_t v_b_boxed_3655_; lean_object* v_res_3656_; 
v_b_boxed_3655_ = lean_unbox(v_b_3654_);
v_res_3656_ = l_Lean_LocalContext_allM___redArg___lam__0(v_toPure_3653_, v_b_boxed_3655_);
return v_res_3656_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__2(lean_object* v_toPure_3657_, lean_object* v_toBind_3658_, lean_object* v___f_3659_, lean_object* v_p_3660_, lean_object* v_v_3661_){
_start:
{
if (!lean_is_scalar(v_v_3661_))
{
lean_object* v_val_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; 
lean_dec(v_toPure_3657_);
v_val_3666_ = lean_ctor_get(v_v_3661_, 0);
lean_inc(v_val_3666_);
lean_dec_ref_known(v_v_3661_, 1);
v___x_3667_ = lean_apply_1(v_p_3660_, v_val_3666_);
v___x_3668_ = lean_apply_4(v_toBind_3658_, lean_box(0), lean_box(0), v___x_3667_, v___f_3659_);
return v___x_3668_;
}
else
{
uint8_t v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; 
lean_dec(v_p_3660_);
v___x_3662_ = 1;
v___x_3663_ = lean_box(v___x_3662_);
v___x_3664_ = lean_apply_2(v_toPure_3657_, lean_box(0), v___x_3663_);
v___x_3665_ = lean_apply_4(v_toBind_3658_, lean_box(0), lean_box(0), v___x_3664_, v___f_3659_);
return v___x_3665_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg(lean_object* v_inst_3669_, lean_object* v_lctx_3670_, lean_object* v_p_3671_){
_start:
{
lean_object* v_toApplicative_3672_; lean_object* v_decls_3673_; lean_object* v_toBind_3674_; lean_object* v_toPure_3675_; lean_object* v___f_3676_; lean_object* v___f_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; 
v_toApplicative_3672_ = lean_ctor_get(v_inst_3669_, 0);
v_decls_3673_ = lean_ctor_get(v_lctx_3670_, 1);
lean_inc_ref(v_decls_3673_);
lean_dec_ref(v_lctx_3670_);
v_toBind_3674_ = lean_ctor_get(v_inst_3669_, 1);
lean_inc_n(v_toBind_3674_, 2);
v_toPure_3675_ = lean_ctor_get(v_toApplicative_3672_, 1);
lean_inc_n(v_toPure_3675_, 2);
v___f_3676_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3676_, 0, v_toPure_3675_);
lean_inc_ref(v___f_3676_);
v___f_3677_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3677_, 0, v_toPure_3675_);
lean_closure_set(v___f_3677_, 1, v_toBind_3674_);
lean_closure_set(v___f_3677_, 2, v___f_3676_);
lean_closure_set(v___f_3677_, 3, v_p_3671_);
v___x_3678_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3669_, v_decls_3673_, v___f_3677_);
v___x_3679_ = lean_apply_4(v_toBind_3674_, lean_box(0), lean_box(0), v___x_3678_, v___f_3676_);
return v___x_3679_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM(lean_object* v_m_3680_, lean_object* v_inst_3681_, lean_object* v_lctx_3682_, lean_object* v_p_3683_){
_start:
{
lean_object* v_toApplicative_3684_; lean_object* v_decls_3685_; lean_object* v_toBind_3686_; lean_object* v_toPure_3687_; lean_object* v___f_3688_; lean_object* v___f_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; 
v_toApplicative_3684_ = lean_ctor_get(v_inst_3681_, 0);
v_decls_3685_ = lean_ctor_get(v_lctx_3682_, 1);
lean_inc_ref(v_decls_3685_);
lean_dec_ref(v_lctx_3682_);
v_toBind_3686_ = lean_ctor_get(v_inst_3681_, 1);
lean_inc_n(v_toBind_3686_, 2);
v_toPure_3687_ = lean_ctor_get(v_toApplicative_3684_, 1);
lean_inc_n(v_toPure_3687_, 2);
v___f_3688_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3688_, 0, v_toPure_3687_);
lean_inc_ref(v___f_3688_);
v___f_3689_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3689_, 0, v_toPure_3687_);
lean_closure_set(v___f_3689_, 1, v_toBind_3686_);
lean_closure_set(v___f_3689_, 2, v___f_3688_);
lean_closure_set(v___f_3689_, 3, v_p_3683_);
v___x_3690_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3681_, v_decls_3685_, v___f_3689_);
v___x_3691_ = lean_apply_4(v_toBind_3686_, lean_box(0), lean_box(0), v___x_3690_, v___f_3688_);
return v___x_3691_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_any___lam__0(lean_object* v_p_3692_, lean_object* v_d_3693_){
_start:
{
if (!lean_is_scalar(v_d_3693_))
{
lean_object* v_val_3695_; lean_object* v___x_3696_; uint8_t v___x_3697_; 
v_val_3695_ = lean_ctor_get(v_d_3693_, 0);
lean_inc(v_val_3695_);
lean_dec_ref_known(v_d_3693_, 1);
v___x_3696_ = lean_apply_1(v_p_3692_, v_val_3695_);
v___x_3697_ = lean_unbox(v___x_3696_);
return v___x_3697_;
}
else
{
uint8_t v___x_3694_; 
lean_dec_ref(v_p_3692_);
v___x_3694_ = 0;
return v___x_3694_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___lam__0___boxed(lean_object* v_p_3698_, lean_object* v_d_3699_){
_start:
{
uint8_t v_res_3700_; lean_object* v_r_3701_; 
v_res_3700_ = l_Lean_LocalContext_any___lam__0(v_p_3698_, v_d_3699_);
v_r_3701_ = lean_box(v_res_3700_);
return v_r_3701_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_any(lean_object* v_lctx_3702_, lean_object* v_p_3703_){
_start:
{
lean_object* v___x_3704_; lean_object* v_decls_3705_; lean_object* v___f_3706_; lean_object* v___x_3707_; uint8_t v___x_3708_; 
v___x_3704_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v_decls_3705_ = lean_ctor_get(v_lctx_3702_, 1);
lean_inc_ref(v_decls_3705_);
lean_dec_ref(v_lctx_3702_);
v___f_3706_ = lean_alloc_closure((void*)(l_Lean_LocalContext_any___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3706_, 0, v_p_3703_);
v___x_3707_ = l_Lean_PersistentArray_anyM___redArg(v___x_3704_, v_decls_3705_, v___f_3706_);
v___x_3708_ = lean_unbox(v___x_3707_);
lean_dec(v___x_3707_);
return v___x_3708_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___boxed(lean_object* v_lctx_3709_, lean_object* v_p_3710_){
_start:
{
uint8_t v_res_3711_; lean_object* v_r_3712_; 
v_res_3711_ = l_Lean_LocalContext_any(v_lctx_3709_, v_p_3710_);
v_r_3712_ = lean_box(v_res_3711_);
return v_r_3712_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_all___lam__0(lean_object* v_p_3713_, lean_object* v_v_3714_){
_start:
{
if (!lean_is_scalar(v_v_3714_))
{
lean_object* v_val_3716_; lean_object* v___x_3717_; uint8_t v___x_3718_; 
v_val_3716_ = lean_ctor_get(v_v_3714_, 0);
lean_inc(v_val_3716_);
lean_dec_ref_known(v_v_3714_, 1);
v___x_3717_ = lean_apply_1(v_p_3713_, v_val_3716_);
v___x_3718_ = lean_unbox(v___x_3717_);
if (v___x_3718_ == 0)
{
uint8_t v___x_3719_; 
v___x_3719_ = 1;
return v___x_3719_;
}
else
{
uint8_t v___x_3720_; 
v___x_3720_ = 0;
return v___x_3720_;
}
}
else
{
uint8_t v___x_3715_; 
lean_dec_ref(v_p_3713_);
v___x_3715_ = 0;
return v___x_3715_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___lam__0___boxed(lean_object* v_p_3721_, lean_object* v_v_3722_){
_start:
{
uint8_t v_res_3723_; lean_object* v_r_3724_; 
v_res_3723_ = l_Lean_LocalContext_all___lam__0(v_p_3721_, v_v_3722_);
v_r_3724_ = lean_box(v_res_3723_);
return v_r_3724_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_all(lean_object* v_lctx_3725_, lean_object* v_p_3726_){
_start:
{
lean_object* v___x_3727_; lean_object* v_decls_3728_; lean_object* v___f_3729_; lean_object* v___x_3730_; uint8_t v___x_3731_; 
v___x_3727_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v_decls_3728_ = lean_ctor_get(v_lctx_3725_, 1);
lean_inc_ref(v_decls_3728_);
lean_dec_ref(v_lctx_3725_);
v___f_3729_ = lean_alloc_closure((void*)(l_Lean_LocalContext_all___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3729_, 0, v_p_3726_);
v___x_3730_ = l_Lean_PersistentArray_anyM___redArg(v___x_3727_, v_decls_3728_, v___f_3729_);
v___x_3731_ = lean_unbox(v___x_3730_);
lean_dec(v___x_3730_);
if (v___x_3731_ == 0)
{
uint8_t v___x_3732_; 
v___x_3732_ = 1;
return v___x_3732_;
}
else
{
uint8_t v___x_3733_; 
v___x_3733_ = 0;
return v___x_3733_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___boxed(lean_object* v_lctx_3734_, lean_object* v_p_3735_){
_start:
{
uint8_t v_res_3736_; lean_object* v_r_3737_; 
v_res_3736_ = l_Lean_LocalContext_all(v_lctx_3734_, v_p_3735_);
v_r_3737_ = lean_box(v_res_3736_);
return v_r_3737_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(lean_object* v_i_3738_, lean_object* v_a_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_){
_start:
{
lean_object* v_zero_3742_; uint8_t v_isZero_3743_; 
v_zero_3742_ = lean_unsigned_to_nat(0u);
v_isZero_3743_ = lean_nat_dec_eq(v_i_3738_, v_zero_3742_);
if (v_isZero_3743_ == 1)
{
lean_object* v___x_3744_; lean_object* v___x_3745_; 
lean_dec(v_i_3738_);
v___x_3744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3744_, 0, v_a_3739_);
lean_ctor_set(v___x_3744_, 1, v___y_3740_);
v___x_3745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3745_, 0, v___x_3744_);
lean_ctor_set(v___x_3745_, 1, v___y_3741_);
return v___x_3745_;
}
else
{
lean_object* v_decls_3746_; lean_object* v_size_3747_; lean_object* v___x_3748_; lean_object* v_one_3749_; lean_object* v_n_3750_; lean_object* v___y_3752_; lean_object* v___y_3753_; lean_object* v___y_3754_; lean_object* v___y_3755_; lean_object* v___y_3759_; lean_object* v___y_3760_; lean_object* v___y_3767_; lean_object* v___y_3768_; uint8_t v___y_3769_; lean_object* v___y_3773_; lean_object* v___y_3774_; lean_object* v___y_3779_; uint8_t v___x_3783_; 
v_decls_3746_ = lean_ctor_get(v_a_3739_, 1);
v_size_3747_ = lean_ctor_get(v_decls_3746_, 2);
v___x_3748_ = lean_box(0);
v_one_3749_ = lean_unsigned_to_nat(1u);
v_n_3750_ = lean_nat_sub(v_i_3738_, v_one_3749_);
lean_dec(v_i_3738_);
v___x_3783_ = lean_nat_dec_lt(v_n_3750_, v_size_3747_);
if (v___x_3783_ == 0)
{
lean_object* v___x_3784_; 
v___x_3784_ = l_outOfBounds___redArg(v___x_3748_);
v___y_3779_ = v___x_3784_;
goto v___jp_3778_;
}
else
{
lean_object* v___x_3785_; 
v___x_3785_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3748_, v_decls_3746_, v_n_3750_);
v___y_3779_ = v___x_3785_;
goto v___jp_3778_;
}
v___jp_3751_:
{
lean_object* v___x_3756_; 
v___x_3756_ = l_Lean_LocalContext_setUserName(v_a_3739_, v___y_3755_, v___y_3754_);
lean_dec(v___y_3755_);
v_i_3738_ = v_n_3750_;
v_a_3739_ = v___x_3756_;
v___y_3740_ = v___y_3753_;
v___y_3741_ = v___y_3752_;
goto _start;
}
v___jp_3758_:
{
lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v_fst_3763_; lean_object* v_snd_3764_; lean_object* v_fvarId_3765_; 
lean_inc(v___y_3759_);
v___x_3761_ = l_Lean_NameSet_insert(v___y_3740_, v___y_3759_);
v___x_3762_ = l_Lean_sanitizeName(v___y_3759_, v___y_3741_);
v_fst_3763_ = lean_ctor_get(v___x_3762_, 0);
lean_inc(v_fst_3763_);
v_snd_3764_ = lean_ctor_get(v___x_3762_, 1);
lean_inc(v_snd_3764_);
lean_dec_ref(v___x_3762_);
v_fvarId_3765_ = lean_ctor_get(v___y_3760_, 1);
lean_inc(v_fvarId_3765_);
lean_dec_ref(v___y_3760_);
v___y_3752_ = v_snd_3764_;
v___y_3753_ = v___x_3761_;
v___y_3754_ = v_fst_3763_;
v___y_3755_ = v_fvarId_3765_;
goto v___jp_3751_;
}
v___jp_3766_:
{
if (v___y_3769_ == 0)
{
lean_object* v___x_3770_; 
lean_dec_ref(v___y_3768_);
v___x_3770_ = l_Lean_NameSet_insert(v___y_3740_, v___y_3767_);
v_i_3738_ = v_n_3750_;
v___y_3740_ = v___x_3770_;
goto _start;
}
else
{
v___y_3759_ = v___y_3767_;
v___y_3760_ = v___y_3768_;
goto v___jp_3758_;
}
}
v___jp_3772_:
{
uint8_t v___x_3775_; 
v___x_3775_ = l_Lean_Name_hasMacroScopes(v___y_3774_);
if (v___x_3775_ == 0)
{
lean_object* v_userName_3776_; uint8_t v___x_3777_; 
v_userName_3776_ = lean_ctor_get(v___y_3773_, 2);
v___x_3777_ = l_Lean_NameSet_contains(v___y_3740_, v_userName_3776_);
v___y_3767_ = v___y_3774_;
v___y_3768_ = v___y_3773_;
v___y_3769_ = v___x_3777_;
goto v___jp_3766_;
}
else
{
v___y_3759_ = v___y_3774_;
v___y_3760_ = v___y_3773_;
goto v___jp_3758_;
}
}
v___jp_3778_:
{
if (!lean_is_scalar(v___y_3779_))
{
lean_object* v_val_3781_; lean_object* v_userName_3782_; 
v_val_3781_ = lean_ctor_get(v___y_3779_, 0);
lean_inc(v_val_3781_);
lean_dec_ref_known(v___y_3779_, 1);
v_userName_3782_ = lean_ctor_get(v_val_3781_, 2);
lean_inc(v_userName_3782_);
v___y_3773_ = v_val_3781_;
v___y_3774_ = v_userName_3782_;
goto v___jp_3772_;
}
else
{
v_i_3738_ = v_n_3750_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sanitizeNames(lean_object* v_lctx_3786_, lean_object* v_a_3787_){
_start:
{
lean_object* v_options_3788_; uint8_t v___x_3789_; 
v_options_3788_ = lean_ctor_get(v_a_3787_, 0);
v___x_3789_ = l_Lean_getSanitizeNames(v_options_3788_);
if (v___x_3789_ == 0)
{
lean_object* v___x_3790_; 
v___x_3790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3790_, 0, v_lctx_3786_);
lean_ctor_set(v___x_3790_, 1, v_a_3787_);
return v___x_3790_;
}
else
{
lean_object* v_decls_3791_; lean_object* v_size_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v_fst_3795_; lean_object* v_snd_3796_; lean_object* v_fst_3797_; lean_object* v___x_3799_; uint8_t v_isShared_3800_; uint8_t v_isSharedCheck_3804_; 
v_decls_3791_ = lean_ctor_get(v_lctx_3786_, 1);
v_size_3792_ = lean_ctor_get(v_decls_3791_, 2);
lean_inc(v_size_3792_);
v___x_3793_ = l_Lean_NameSet_empty;
v___x_3794_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(v_size_3792_, v_lctx_3786_, v___x_3793_, v_a_3787_);
v_fst_3795_ = lean_ctor_get(v___x_3794_, 0);
lean_inc(v_fst_3795_);
v_snd_3796_ = lean_ctor_get(v___x_3794_, 1);
lean_inc(v_snd_3796_);
lean_dec_ref(v___x_3794_);
v_fst_3797_ = lean_ctor_get(v_fst_3795_, 0);
v_isSharedCheck_3804_ = !lean_is_exclusive(v_fst_3795_);
if (v_isSharedCheck_3804_ == 0)
{
lean_object* v_unused_3805_; 
v_unused_3805_ = lean_ctor_get(v_fst_3795_, 1);
lean_dec(v_unused_3805_);
v___x_3799_ = v_fst_3795_;
v_isShared_3800_ = v_isSharedCheck_3804_;
goto v_resetjp_3798_;
}
else
{
lean_inc(v_fst_3797_);
lean_dec(v_fst_3795_);
v___x_3799_ = lean_box(0);
v_isShared_3800_ = v_isSharedCheck_3804_;
goto v_resetjp_3798_;
}
v_resetjp_3798_:
{
lean_object* v___x_3802_; 
if (v_isShared_3800_ == 0)
{
lean_ctor_set(v___x_3799_, 1, v_snd_3796_);
v___x_3802_ = v___x_3799_;
goto v_reusejp_3801_;
}
else
{
lean_object* v_reuseFailAlloc_3803_; 
v_reuseFailAlloc_3803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3803_, 0, v_fst_3797_);
lean_ctor_set(v_reuseFailAlloc_3803_, 1, v_snd_3796_);
v___x_3802_ = v_reuseFailAlloc_3803_;
goto v_reusejp_3801_;
}
v_reusejp_3801_:
{
return v___x_3802_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(lean_object* v_n_3806_, lean_object* v_i_3807_, lean_object* v_a_3808_, lean_object* v_a_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_){
_start:
{
lean_object* v___x_3812_; 
v___x_3812_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(v_i_3807_, v_a_3809_, v___y_3810_, v___y_3811_);
return v___x_3812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___boxed(lean_object* v_n_3813_, lean_object* v_i_3814_, lean_object* v_a_3815_, lean_object* v_a_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_){
_start:
{
lean_object* v_res_3819_; 
v_res_3819_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(v_n_3813_, v_i_3814_, v_a_3815_, v_a_3816_, v___y_3817_, v___y_3818_);
lean_dec(v_n_3813_);
return v_res_3819_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f(lean_object* v_lctx_3820_, lean_object* v_fvarId_3821_){
_start:
{
lean_object* v___y_3823_; lean_object* v___y_3824_; lean_object* v___y_3825_; lean_object* v___y_3830_; lean_object* v___y_3831_; lean_object* v___y_3832_; lean_object* v___x_3834_; 
v___x_3834_ = lean_local_ctx_find(v_lctx_3820_, v_fvarId_3821_);
if (!lean_is_scalar(v___x_3834_))
{
lean_object* v_val_3836_; lean_object* v___y_3838_; lean_object* v_userName_3843_; 
v_val_3836_ = lean_ctor_get(v___x_3834_, 0);
lean_inc(v_val_3836_);
lean_dec_ref_known(v___x_3834_, 1);
v_userName_3843_ = lean_ctor_get(v_val_3836_, 2);
lean_inc(v_userName_3843_);
v___y_3838_ = v_userName_3843_;
goto v___jp_3837_;
v___jp_3837_:
{
lean_object* v___x_3839_; 
v___x_3839_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_3820_, v___y_3838_);
if (!lean_is_scalar(v___x_3839_))
{
lean_object* v_val_3841_; lean_object* v_fvarId_3842_; 
v_val_3841_ = lean_ctor_get(v___x_3839_, 0);
lean_inc(v_val_3841_);
lean_dec_ref_known(v___x_3839_, 1);
v_fvarId_3842_ = lean_ctor_get(v_val_3836_, 1);
lean_inc(v_fvarId_3842_);
lean_dec(v_val_3836_);
v___y_3830_ = v___y_3838_;
v___y_3831_ = v_val_3841_;
v___y_3832_ = v_fvarId_3842_;
goto v___jp_3829_;
}
else
{
lean_object* v___x_3840_; 
lean_dec(v___y_3838_);
lean_dec(v_val_3836_);
v___x_3840_ = lean_box(0);
return v___x_3840_;
}
}
}
else
{
lean_object* v___x_3835_; 
v___x_3835_ = lean_box(0);
return v___x_3835_;
}
v___jp_3822_:
{
uint8_t v___x_3826_; 
v___x_3826_ = l_Lean_instBEqFVarId_beq(v___y_3824_, v___y_3825_);
lean_dec(v___y_3825_);
lean_dec(v___y_3824_);
if (v___x_3826_ == 0)
{
lean_object* v___x_3827_; 
lean_dec(v___y_3823_);
v___x_3827_ = lean_box(0);
return v___x_3827_;
}
else
{
lean_object* v___x_3828_; 
v___x_3828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3828_, 0, v___y_3823_);
return v___x_3828_;
}
}
v___jp_3829_:
{
lean_object* v_fvarId_3833_; 
v_fvarId_3833_ = lean_ctor_get(v___y_3831_, 1);
lean_inc(v_fvarId_3833_);
lean_dec_ref(v___y_3831_);
v___y_3823_ = v___y_3830_;
v___y_3824_ = v___y_3832_;
v___y_3825_ = v_fvarId_3833_;
goto v___jp_3822_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f___boxed(lean_object* v_lctx_3844_, lean_object* v_fvarId_3845_){
_start:
{
lean_object* v_res_3846_; 
v_res_3846_ = l_Lean_LocalContext_getRoundtrippingUserName_x3f(v_lctx_3844_, v_fvarId_3845_);
lean_dec(v_fvarId_3845_);
lean_dec_ref(v_lctx_3844_);
return v_res_3846_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(lean_object* v_h_3847_, lean_object* v_i_3848_){
_start:
{
lean_object* v_fst_3849_; lean_object* v_fst_3850_; uint8_t v___x_3851_; 
v_fst_3849_ = lean_ctor_get(v_h_3847_, 0);
v_fst_3850_ = lean_ctor_get(v_i_3848_, 0);
v___x_3851_ = lean_nat_dec_lt(v_fst_3849_, v_fst_3850_);
return v___x_3851_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___lam__0___boxed(lean_object* v_h_3852_, lean_object* v_i_3853_){
_start:
{
uint8_t v_res_3854_; lean_object* v_r_3855_; 
v_res_3854_ = l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(v_h_3852_, v_i_3853_);
lean_dec_ref(v_i_3853_);
lean_dec_ref(v_h_3852_);
v_r_3855_ = lean_box(v_res_3854_);
return v_r_3855_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(size_t v_sz_3856_, size_t v_i_3857_, lean_object* v_bs_3858_){
_start:
{
uint8_t v___x_3859_; 
v___x_3859_ = lean_usize_dec_lt(v_i_3857_, v_sz_3856_);
if (v___x_3859_ == 0)
{
return v_bs_3858_;
}
else
{
lean_object* v_v_3860_; lean_object* v_snd_3861_; lean_object* v___x_3862_; lean_object* v_bs_x27_3863_; size_t v___x_3864_; size_t v___x_3865_; lean_object* v___x_3866_; 
v_v_3860_ = lean_array_uget_borrowed(v_bs_3858_, v_i_3857_);
v_snd_3861_ = lean_ctor_get(v_v_3860_, 1);
lean_inc(v_snd_3861_);
v___x_3862_ = lean_unsigned_to_nat(0u);
v_bs_x27_3863_ = lean_array_uset(v_bs_3858_, v_i_3857_, v___x_3862_);
v___x_3864_ = ((size_t)1ULL);
v___x_3865_ = lean_usize_add(v_i_3857_, v___x_3864_);
v___x_3866_ = lean_array_uset(v_bs_x27_3863_, v_i_3857_, v_snd_3861_);
v_i_3857_ = v___x_3865_;
v_bs_3858_ = v___x_3866_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0___boxed(lean_object* v_sz_3868_, lean_object* v_i_3869_, lean_object* v_bs_3870_){
_start:
{
size_t v_sz_boxed_3871_; size_t v_i_boxed_3872_; lean_object* v_res_3873_; 
v_sz_boxed_3871_ = lean_unbox_usize(v_sz_3868_);
lean_dec(v_sz_3868_);
v_i_boxed_3872_ = lean_unbox_usize(v_i_3869_);
lean_dec(v_i_3869_);
v_res_3873_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(v_sz_boxed_3871_, v_i_boxed_3872_, v_bs_3870_);
return v_res_3873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(lean_object* v_as_3874_, size_t v_lo_3875_, size_t v_hi_3876_, size_t v_i_3877_, size_t v_k_3878_){
_start:
{
uint8_t v___x_3879_; 
v___x_3879_ = lean_usize_dec_lt(v_k_3878_, v_hi_3876_);
if (v___x_3879_ == 0)
{
uint8_t v___x_3880_; 
v___x_3880_ = lean_usize_dec_eq(v_lo_3875_, v_hi_3876_);
if (v___x_3880_ == 0)
{
lean_object* v_as_3881_; uint8_t v___x_3882_; 
v_as_3881_ = lean_array_uswap(v_as_3874_, v_i_3877_, v_hi_3876_);
v___x_3882_ = lean_usize_dec_le(v_hi_3876_, v_i_3877_);
if (v___x_3882_ == 0)
{
lean_object* v___x_3883_; size_t v___x_3884_; size_t v___x_3885_; 
v___x_3883_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_as_3881_, v_lo_3875_, v_i_3877_, v_lo_3875_, v_lo_3875_);
v___x_3884_ = ((size_t)1ULL);
v___x_3885_ = lean_usize_add(v_i_3877_, v___x_3884_);
v_as_3874_ = v___x_3883_;
v_lo_3875_ = v___x_3885_;
v_i_3877_ = v___x_3885_;
v_k_3878_ = v___x_3885_;
goto _start;
}
else
{
return v_as_3881_;
}
}
else
{
return v_as_3874_;
}
}
else
{
lean_object* v___y_3888_; uint8_t v___x_3900_; 
v___x_3900_ = lean_usize_dec_eq(v_k_3878_, v_lo_3875_);
if (v___x_3900_ == 0)
{
v___y_3888_ = v_as_3874_;
goto v___jp_3887_;
}
else
{
size_t v___x_3901_; size_t v___x_3902_; size_t v___x_3903_; size_t v_mid_3904_; lean_object* v___y_3906_; lean_object* v___y_3912_; lean_object* v___x_3917_; lean_object* v___x_3918_; uint8_t v___x_3919_; 
v___x_3901_ = lean_usize_sub(v_hi_3876_, v_lo_3875_);
v___x_3902_ = ((size_t)1ULL);
v___x_3903_ = lean_usize_shift_right(v___x_3901_, v___x_3902_);
v_mid_3904_ = lean_usize_add(v_lo_3875_, v___x_3903_);
v___x_3917_ = lean_array_uget_borrowed(v_as_3874_, v_mid_3904_);
v___x_3918_ = lean_array_uget_borrowed(v_as_3874_, v_lo_3875_);
v___x_3919_ = l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(v___x_3917_, v___x_3918_);
if (v___x_3919_ == 0)
{
v___y_3912_ = v_as_3874_;
goto v___jp_3911_;
}
else
{
lean_object* v___x_3920_; 
v___x_3920_ = lean_array_uswap(v_as_3874_, v_lo_3875_, v_mid_3904_);
v___y_3912_ = v___x_3920_;
goto v___jp_3911_;
}
v___jp_3905_:
{
lean_object* v___x_3907_; lean_object* v___x_3908_; uint8_t v___x_3909_; 
v___x_3907_ = lean_array_uget_borrowed(v___y_3906_, v_mid_3904_);
v___x_3908_ = lean_array_uget_borrowed(v___y_3906_, v_hi_3876_);
v___x_3909_ = l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(v___x_3907_, v___x_3908_);
if (v___x_3909_ == 0)
{
v___y_3888_ = v___y_3906_;
goto v___jp_3887_;
}
else
{
lean_object* v___x_3910_; 
v___x_3910_ = lean_array_uswap(v___y_3906_, v_mid_3904_, v_hi_3876_);
v___y_3888_ = v___x_3910_;
goto v___jp_3887_;
}
}
v___jp_3911_:
{
lean_object* v___x_3913_; lean_object* v___x_3914_; uint8_t v___x_3915_; 
v___x_3913_ = lean_array_uget_borrowed(v___y_3912_, v_hi_3876_);
v___x_3914_ = lean_array_uget_borrowed(v___y_3912_, v_lo_3875_);
v___x_3915_ = l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(v___x_3913_, v___x_3914_);
if (v___x_3915_ == 0)
{
v___y_3906_ = v___y_3912_;
goto v___jp_3905_;
}
else
{
lean_object* v___x_3916_; 
v___x_3916_ = lean_array_uswap(v___y_3912_, v_lo_3875_, v_hi_3876_);
v___y_3906_ = v___x_3916_;
goto v___jp_3905_;
}
}
}
v___jp_3887_:
{
lean_object* v___x_3889_; lean_object* v___x_3890_; uint8_t v___x_3891_; 
v___x_3889_ = lean_array_uget_borrowed(v___y_3888_, v_k_3878_);
v___x_3890_ = lean_array_uget_borrowed(v___y_3888_, v_hi_3876_);
v___x_3891_ = l_Lean_LocalContext_sortFVarsByContextOrder___lam__0(v___x_3889_, v___x_3890_);
if (v___x_3891_ == 0)
{
size_t v___x_3892_; size_t v___x_3893_; 
v___x_3892_ = ((size_t)1ULL);
v___x_3893_ = lean_usize_add(v_k_3878_, v___x_3892_);
v_as_3874_ = v___y_3888_;
v_k_3878_ = v___x_3893_;
goto _start;
}
else
{
lean_object* v___x_3895_; size_t v___x_3896_; size_t v___x_3897_; size_t v___x_3898_; 
v___x_3895_ = lean_array_uswap(v___y_3888_, v_i_3877_, v_k_3878_);
v___x_3896_ = ((size_t)1ULL);
v___x_3897_ = lean_usize_add(v_i_3877_, v___x_3896_);
v___x_3898_ = lean_usize_add(v_k_3878_, v___x_3896_);
v_as_3874_ = v___x_3895_;
v_i_3877_ = v___x_3897_;
v_k_3878_ = v___x_3898_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___boxed(lean_object* v_as_3921_, lean_object* v_lo_3922_, lean_object* v_hi_3923_, lean_object* v_i_3924_, lean_object* v_k_3925_){
_start:
{
size_t v_lo_boxed_3926_; size_t v_hi_boxed_3927_; size_t v_i_boxed_3928_; size_t v_k_boxed_3929_; lean_object* v_res_3930_; 
v_lo_boxed_3926_ = lean_unbox_usize(v_lo_3922_);
lean_dec(v_lo_3922_);
v_hi_boxed_3927_ = lean_unbox_usize(v_hi_3923_);
lean_dec(v_hi_3923_);
v_i_boxed_3928_ = lean_unbox_usize(v_i_3924_);
lean_dec(v_i_3924_);
v_k_boxed_3929_ = lean_unbox_usize(v_k_3925_);
lean_dec(v_k_3925_);
v_res_3930_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_as_3921_, v_lo_boxed_3926_, v_hi_boxed_3927_, v_i_boxed_3928_, v_k_boxed_3929_);
return v_res_3930_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(lean_object* v_lctx_3931_, size_t v_sz_3932_, size_t v_i_3933_, lean_object* v_bs_3934_){
_start:
{
uint8_t v___x_3935_; 
v___x_3935_ = lean_usize_dec_lt(v_i_3933_, v_sz_3932_);
if (v___x_3935_ == 0)
{
return v_bs_3934_;
}
else
{
lean_object* v_fvarIdToDecl_3936_; lean_object* v_v_3937_; lean_object* v___x_3938_; lean_object* v_bs_x27_3939_; lean_object* v___y_3941_; lean_object* v___x_3946_; 
v_fvarIdToDecl_3936_ = lean_ctor_get(v_lctx_3931_, 0);
v_v_3937_ = lean_array_uget(v_bs_3934_, v_i_3933_);
v___x_3938_ = lean_unsigned_to_nat(0u);
v_bs_x27_3939_ = lean_array_uset(v_bs_3934_, v_i_3933_, v___x_3938_);
v___x_3946_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_3936_, v_v_3937_);
if (!lean_is_scalar(v___x_3946_))
{
lean_object* v_val_3948_; lean_object* v_index_3949_; lean_object* v___x_3950_; 
v_val_3948_ = lean_ctor_get(v___x_3946_, 0);
lean_inc(v_val_3948_);
lean_dec_ref_known(v___x_3946_, 1);
v_index_3949_ = lean_ctor_get(v_val_3948_, 0);
lean_inc(v_index_3949_);
lean_dec(v_val_3948_);
v___x_3950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3950_, 0, v_index_3949_);
lean_ctor_set(v___x_3950_, 1, v_v_3937_);
v___y_3941_ = v___x_3950_;
goto v___jp_3940_;
}
else
{
lean_object* v___x_3947_; 
v___x_3947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3947_, 0, v___x_3938_);
lean_ctor_set(v___x_3947_, 1, v_v_3937_);
v___y_3941_ = v___x_3947_;
goto v___jp_3940_;
}
v___jp_3940_:
{
size_t v___x_3942_; size_t v___x_3943_; lean_object* v___x_3944_; 
v___x_3942_ = ((size_t)1ULL);
v___x_3943_ = lean_usize_add(v_i_3933_, v___x_3942_);
v___x_3944_ = lean_array_uset(v_bs_x27_3939_, v_i_3933_, v___y_3941_);
v_i_3933_ = v___x_3943_;
v_bs_3934_ = v___x_3944_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1___boxed(lean_object* v_lctx_3951_, lean_object* v_sz_3952_, lean_object* v_i_3953_, lean_object* v_bs_3954_){
_start:
{
size_t v_sz_boxed_3955_; size_t v_i_boxed_3956_; lean_object* v_res_3957_; 
v_sz_boxed_3955_ = lean_unbox_usize(v_sz_3952_);
lean_dec(v_sz_3952_);
v_i_boxed_3956_ = lean_unbox_usize(v_i_3953_);
lean_dec(v_i_3953_);
v_res_3957_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(v_lctx_3951_, v_sz_boxed_3955_, v_i_boxed_3956_, v_bs_3954_);
lean_dec_ref(v_lctx_3951_);
return v_res_3957_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder(lean_object* v_lctx_3959_, lean_object* v_hyps_3960_){
_start:
{
lean_object* v___y_3962_; size_t v_sz_3966_; size_t v___x_3967_; lean_object* v_hyps_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; uint8_t v___x_3971_; 
v_sz_3966_ = lean_array_size(v_hyps_3960_);
v___x_3967_ = ((size_t)0ULL);
v_hyps_3968_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(v_lctx_3959_, v_sz_3966_, v___x_3967_, v_hyps_3960_);
v___x_3969_ = lean_array_get_size(v_hyps_3968_);
v___x_3970_ = lean_unsigned_to_nat(0u);
v___x_3971_ = lean_nat_dec_eq(v___x_3969_, v___x_3970_);
if (v___x_3971_ == 0)
{
lean_object* v___f_3972_; lean_object* v___y_3974_; lean_object* v___y_3975_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___y_3986_; uint8_t v___x_3988_; 
v___f_3972_ = ((lean_object*)(l_Lean_LocalContext_sortFVarsByContextOrder___closed__0));
v___x_3983_ = lean_unsigned_to_nat(1u);
v___x_3984_ = lean_nat_sub(v___x_3969_, v___x_3983_);
v___x_3988_ = lean_nat_dec_le(v___x_3970_, v___x_3984_);
if (v___x_3988_ == 0)
{
lean_inc(v___x_3984_);
v___y_3986_ = v___x_3984_;
goto v___jp_3985_;
}
else
{
v___y_3986_ = v___x_3970_;
goto v___jp_3985_;
}
v___jp_3973_:
{
size_t v___x_3976_; lean_object* v___x_3977_; uint8_t v___x_3978_; 
v___x_3976_ = lean_usize_of_nat(v___x_3969_);
v___x_3977_ = lean_usize_to_nat(v___x_3976_);
v___x_3978_ = lean_nat_dec_eq(v___x_3977_, v___x_3969_);
lean_dec(v___x_3977_);
if (v___x_3978_ == 0)
{
lean_object* v___x_3979_; 
v___x_3979_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3972_, v___x_3969_, v_hyps_3968_, v___y_3974_, v___y_3975_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3975_);
v___y_3962_ = v___x_3979_;
goto v___jp_3961_;
}
else
{
size_t v_lo_3980_; size_t v_hi_3981_; lean_object* v___x_3982_; 
v_lo_3980_ = lean_usize_of_nat(v___y_3974_);
lean_dec(v___y_3974_);
v_hi_3981_ = lean_usize_of_nat(v___y_3975_);
lean_dec(v___y_3975_);
v___x_3982_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_hyps_3968_, v_lo_3980_, v_hi_3981_, v_lo_3980_, v_lo_3980_);
v___y_3962_ = v___x_3982_;
goto v___jp_3961_;
}
}
v___jp_3985_:
{
uint8_t v___x_3987_; 
v___x_3987_ = lean_nat_dec_le(v___y_3986_, v___x_3984_);
if (v___x_3987_ == 0)
{
lean_dec(v___x_3984_);
lean_inc(v___y_3986_);
v___y_3974_ = v___y_3986_;
v___y_3975_ = v___y_3986_;
goto v___jp_3973_;
}
else
{
v___y_3974_ = v___y_3986_;
v___y_3975_ = v___x_3984_;
goto v___jp_3973_;
}
}
}
else
{
v___y_3962_ = v_hyps_3968_;
goto v___jp_3961_;
}
v___jp_3961_:
{
size_t v_sz_3963_; size_t v___x_3964_; lean_object* v___x_3965_; 
v_sz_3963_ = lean_array_size(v___y_3962_);
v___x_3964_ = ((size_t)0ULL);
v___x_3965_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(v_sz_3963_, v___x_3964_, v___y_3962_);
return v___x_3965_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___boxed(lean_object* v_lctx_3989_, lean_object* v_hyps_3990_){
_start:
{
lean_object* v_res_3991_; 
v_res_3991_ = l_Lean_LocalContext_sortFVarsByContextOrder(v_lctx_3989_, v_hyps_3990_);
lean_dec_ref(v_lctx_3989_);
return v_res_3991_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(lean_object* v_n_3992_, lean_object* v_as_3993_, size_t v_lo_3994_, size_t v_hi_3995_, size_t v_i_3996_, size_t v_k_3997_, lean_object* v_hli_3998_, lean_object* v_hik_3999_, lean_object* v_hkh_4000_, lean_object* v_hhn_4001_){
_start:
{
lean_object* v___x_4002_; 
v___x_4002_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_as_3993_, v_lo_3994_, v_hi_3995_, v_i_3996_, v_k_3997_);
return v___x_4002_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___boxed(lean_object* v_n_4003_, lean_object* v_as_4004_, lean_object* v_lo_4005_, lean_object* v_hi_4006_, lean_object* v_i_4007_, lean_object* v_k_4008_, lean_object* v_hli_4009_, lean_object* v_hik_4010_, lean_object* v_hkh_4011_, lean_object* v_hhn_4012_){
_start:
{
size_t v_lo_boxed_4013_; size_t v_hi_boxed_4014_; size_t v_i_boxed_4015_; size_t v_k_boxed_4016_; lean_object* v_res_4017_; 
v_lo_boxed_4013_ = lean_unbox_usize(v_lo_4005_);
lean_dec(v_lo_4005_);
v_hi_boxed_4014_ = lean_unbox_usize(v_hi_4006_);
lean_dec(v_hi_4006_);
v_i_boxed_4015_ = lean_unbox_usize(v_i_4007_);
lean_dec(v_i_4007_);
v_k_boxed_4016_ = lean_unbox_usize(v_k_4008_);
lean_dec(v_k_4008_);
v_res_4017_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(v_n_4003_, v_as_4004_, v_lo_boxed_4013_, v_hi_boxed_4014_, v_i_boxed_4015_, v_k_boxed_4016_, v_hli_4009_, v_hik_4010_, v_hkh_4011_, v_hhn_4012_);
lean_dec(v_n_4003_);
return v_res_4017_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(lean_object* v_a_4018_, lean_object* v_x_4019_){
_start:
{
if (!lean_is_scalar(v_x_4019_))
{
lean_object* v_key_4021_; lean_object* v_tail_4022_; uint8_t v___x_4023_; 
v_key_4021_ = lean_ctor_get(v_x_4019_, 0);
v_tail_4022_ = lean_ctor_get(v_x_4019_, 2);
v___x_4023_ = lean_name_eq(v_key_4021_, v_a_4018_);
if (v___x_4023_ == 0)
{
v_x_4019_ = v_tail_4022_;
goto _start;
}
else
{
return v___x_4023_;
}
}
else
{
uint8_t v___x_4020_; 
v___x_4020_ = 0;
return v___x_4020_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg___boxed(lean_object* v_a_4025_, lean_object* v_x_4026_){
_start:
{
uint8_t v_res_4027_; lean_object* v_r_4028_; 
v_res_4027_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4025_, v_x_4026_);
lean_dec(v_x_4026_);
lean_dec(v_a_4025_);
v_r_4028_ = lean_box(v_res_4027_);
return v_r_4028_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(lean_object* v_a_4029_, lean_object* v_x_4030_){
_start:
{
if (!lean_is_scalar(v_x_4030_))
{
lean_object* v_key_4031_; lean_object* v_value_4032_; lean_object* v_tail_4033_; lean_object* v___x_4035_; uint8_t v_isShared_4036_; uint8_t v_isSharedCheck_4042_; 
v_key_4031_ = lean_ctor_get(v_x_4030_, 0);
v_value_4032_ = lean_ctor_get(v_x_4030_, 1);
v_tail_4033_ = lean_ctor_get(v_x_4030_, 2);
v_isSharedCheck_4042_ = !lean_is_exclusive(v_x_4030_);
if (v_isSharedCheck_4042_ == 0)
{
v___x_4035_ = v_x_4030_;
v_isShared_4036_ = v_isSharedCheck_4042_;
goto v_resetjp_4034_;
}
else
{
lean_inc(v_tail_4033_);
lean_inc(v_value_4032_);
lean_inc(v_key_4031_);
lean_dec(v_x_4030_);
v___x_4035_ = lean_box(0);
v_isShared_4036_ = v_isSharedCheck_4042_;
goto v_resetjp_4034_;
}
v_resetjp_4034_:
{
uint8_t v___x_4037_; 
v___x_4037_ = lean_name_eq(v_key_4031_, v_a_4029_);
if (v___x_4037_ == 0)
{
lean_object* v___x_4038_; lean_object* v___x_4040_; 
v___x_4038_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4029_, v_tail_4033_);
if (v_isShared_4036_ == 0)
{
lean_ctor_set(v___x_4035_, 2, v___x_4038_);
v___x_4040_ = v___x_4035_;
goto v_reusejp_4039_;
}
else
{
lean_object* v_reuseFailAlloc_4041_; 
v_reuseFailAlloc_4041_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4041_, 0, v_key_4031_);
lean_ctor_set(v_reuseFailAlloc_4041_, 1, v_value_4032_);
lean_ctor_set(v_reuseFailAlloc_4041_, 2, v___x_4038_);
v___x_4040_ = v_reuseFailAlloc_4041_;
goto v_reusejp_4039_;
}
v_reusejp_4039_:
{
return v___x_4040_;
}
}
else
{
lean_del_object(v___x_4035_);
lean_dec(v_value_4032_);
lean_dec(v_key_4031_);
return v_tail_4033_;
}
}
}
else
{
return v_x_4030_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg___boxed(lean_object* v_a_4043_, lean_object* v_x_4044_){
_start:
{
lean_object* v_res_4045_; 
v_res_4045_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4043_, v_x_4044_);
lean_dec(v_a_4043_);
return v_res_4045_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(lean_object* v_m_4046_, lean_object* v_a_4047_){
_start:
{
lean_object* v_size_4048_; lean_object* v_buckets_4049_; lean_object* v___x_4050_; uint64_t v___y_4052_; 
v_size_4048_ = lean_ctor_get(v_m_4046_, 0);
v_buckets_4049_ = lean_ctor_get(v_m_4046_, 1);
v___x_4050_ = lean_array_get_size(v_buckets_4049_);
if (lean_obj_tag(v_a_4047_) == 0)
{
uint64_t v___x_4081_; 
v___x_4081_ = 1723ULL;
v___y_4052_ = v___x_4081_;
goto v___jp_4051_;
}
else
{
uint64_t v_hash_4082_; 
v_hash_4082_ = lean_ctor_get_uint64(v_a_4047_, sizeof(void*)*2);
v___y_4052_ = v_hash_4082_;
goto v___jp_4051_;
}
v___jp_4051_:
{
uint64_t v___x_4053_; uint64_t v___x_4054_; uint64_t v_fold_4055_; uint64_t v___x_4056_; uint64_t v___x_4057_; uint64_t v___x_4058_; size_t v___x_4059_; size_t v___x_4060_; size_t v___x_4061_; size_t v___x_4062_; size_t v___x_4063_; lean_object* v_bkt_4064_; uint8_t v___x_4065_; 
v___x_4053_ = 32ULL;
v___x_4054_ = lean_uint64_shift_right(v___y_4052_, v___x_4053_);
v_fold_4055_ = lean_uint64_xor(v___y_4052_, v___x_4054_);
v___x_4056_ = 16ULL;
v___x_4057_ = lean_uint64_shift_right(v_fold_4055_, v___x_4056_);
v___x_4058_ = lean_uint64_xor(v_fold_4055_, v___x_4057_);
v___x_4059_ = lean_uint64_to_usize(v___x_4058_);
v___x_4060_ = lean_usize_of_nat(v___x_4050_);
v___x_4061_ = ((size_t)1ULL);
v___x_4062_ = lean_usize_sub(v___x_4060_, v___x_4061_);
v___x_4063_ = lean_usize_land(v___x_4059_, v___x_4062_);
v_bkt_4064_ = lean_array_uget_borrowed(v_buckets_4049_, v___x_4063_);
v___x_4065_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4047_, v_bkt_4064_);
if (v___x_4065_ == 0)
{
return v_m_4046_;
}
else
{
lean_object* v___x_4067_; uint8_t v_isShared_4068_; uint8_t v_isSharedCheck_4078_; 
lean_inc(v_bkt_4064_);
lean_inc_ref(v_buckets_4049_);
lean_inc(v_size_4048_);
v_isSharedCheck_4078_ = !lean_is_exclusive(v_m_4046_);
if (v_isSharedCheck_4078_ == 0)
{
lean_object* v_unused_4079_; lean_object* v_unused_4080_; 
v_unused_4079_ = lean_ctor_get(v_m_4046_, 1);
lean_dec(v_unused_4079_);
v_unused_4080_ = lean_ctor_get(v_m_4046_, 0);
lean_dec(v_unused_4080_);
v___x_4067_ = v_m_4046_;
v_isShared_4068_ = v_isSharedCheck_4078_;
goto v_resetjp_4066_;
}
else
{
lean_dec(v_m_4046_);
v___x_4067_ = lean_box(0);
v_isShared_4068_ = v_isSharedCheck_4078_;
goto v_resetjp_4066_;
}
v_resetjp_4066_:
{
lean_object* v___x_4069_; lean_object* v_buckets_x27_4070_; lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; lean_object* v___x_4074_; lean_object* v___x_4076_; 
v___x_4069_ = lean_box(0);
v_buckets_x27_4070_ = lean_array_uset(v_buckets_4049_, v___x_4063_, v___x_4069_);
v___x_4071_ = lean_unsigned_to_nat(1u);
v___x_4072_ = lean_nat_sub(v_size_4048_, v___x_4071_);
lean_dec(v_size_4048_);
v___x_4073_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4047_, v_bkt_4064_);
v___x_4074_ = lean_array_uset(v_buckets_x27_4070_, v___x_4063_, v___x_4073_);
if (v_isShared_4068_ == 0)
{
lean_ctor_set(v___x_4067_, 1, v___x_4074_);
lean_ctor_set(v___x_4067_, 0, v___x_4072_);
v___x_4076_ = v___x_4067_;
goto v_reusejp_4075_;
}
else
{
lean_object* v_reuseFailAlloc_4077_; 
v_reuseFailAlloc_4077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4077_, 0, v___x_4072_);
lean_ctor_set(v_reuseFailAlloc_4077_, 1, v___x_4074_);
v___x_4076_ = v_reuseFailAlloc_4077_;
goto v_reusejp_4075_;
}
v_reusejp_4075_:
{
return v___x_4076_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg___boxed(lean_object* v_m_4083_, lean_object* v_a_4084_){
_start:
{
lean_object* v_res_4085_; 
v_res_4085_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_m_4083_, v_a_4084_);
lean_dec(v_a_4084_);
return v_res_4085_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(lean_object* v_m_4086_, lean_object* v_a_4087_){
_start:
{
lean_object* v_buckets_4088_; lean_object* v___x_4089_; uint64_t v___y_4091_; 
v_buckets_4088_ = lean_ctor_get(v_m_4086_, 1);
v___x_4089_ = lean_array_get_size(v_buckets_4088_);
if (lean_obj_tag(v_a_4087_) == 0)
{
uint64_t v___x_4105_; 
v___x_4105_ = 1723ULL;
v___y_4091_ = v___x_4105_;
goto v___jp_4090_;
}
else
{
uint64_t v_hash_4106_; 
v_hash_4106_ = lean_ctor_get_uint64(v_a_4087_, sizeof(void*)*2);
v___y_4091_ = v_hash_4106_;
goto v___jp_4090_;
}
v___jp_4090_:
{
uint64_t v___x_4092_; uint64_t v___x_4093_; uint64_t v_fold_4094_; uint64_t v___x_4095_; uint64_t v___x_4096_; uint64_t v___x_4097_; size_t v___x_4098_; size_t v___x_4099_; size_t v___x_4100_; size_t v___x_4101_; size_t v___x_4102_; lean_object* v___x_4103_; uint8_t v___x_4104_; 
v___x_4092_ = 32ULL;
v___x_4093_ = lean_uint64_shift_right(v___y_4091_, v___x_4092_);
v_fold_4094_ = lean_uint64_xor(v___y_4091_, v___x_4093_);
v___x_4095_ = 16ULL;
v___x_4096_ = lean_uint64_shift_right(v_fold_4094_, v___x_4095_);
v___x_4097_ = lean_uint64_xor(v_fold_4094_, v___x_4096_);
v___x_4098_ = lean_uint64_to_usize(v___x_4097_);
v___x_4099_ = lean_usize_of_nat(v___x_4089_);
v___x_4100_ = ((size_t)1ULL);
v___x_4101_ = lean_usize_sub(v___x_4099_, v___x_4100_);
v___x_4102_ = lean_usize_land(v___x_4098_, v___x_4101_);
v___x_4103_ = lean_array_uget_borrowed(v_buckets_4088_, v___x_4102_);
v___x_4104_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4087_, v___x_4103_);
return v___x_4104_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg___boxed(lean_object* v_m_4107_, lean_object* v_a_4108_){
_start:
{
uint8_t v_res_4109_; lean_object* v_r_4110_; 
v_res_4109_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_m_4107_, v_a_4108_);
lean_dec(v_a_4108_);
lean_dec_ref(v_m_4107_);
v_r_4110_ = lean_box(v_res_4109_);
return v_r_4110_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(lean_object* v_start_4111_, lean_object* v_as_4112_, size_t v_i_4113_, size_t v_stop_4114_, lean_object* v_b_4115_){
_start:
{
uint8_t v___x_4116_; 
v___x_4116_ = lean_usize_dec_eq(v_i_4113_, v_stop_4114_);
if (v___x_4116_ == 0)
{
size_t v___x_4117_; size_t v___x_4118_; lean_object* v___x_4119_; 
v___x_4117_ = ((size_t)1ULL);
v___x_4118_ = lean_usize_sub(v_i_4113_, v___x_4117_);
v___x_4119_ = lean_array_uget(v_as_4112_, v___x_4118_);
if (!lean_is_scalar(v___x_4119_))
{
lean_object* v_val_4121_; lean_object* v___x_4123_; uint8_t v_isShared_4124_; uint8_t v_isSharedCheck_4155_; 
v_val_4121_ = lean_ctor_get(v___x_4119_, 0);
v_isSharedCheck_4155_ = !lean_is_exclusive(v___x_4119_);
if (v_isSharedCheck_4155_ == 0)
{
v___x_4123_ = v___x_4119_;
v_isShared_4124_ = v_isSharedCheck_4155_;
goto v_resetjp_4122_;
}
else
{
lean_inc(v_val_4121_);
lean_dec(v___x_4119_);
v___x_4123_ = lean_box(0);
v_isShared_4124_ = v_isSharedCheck_4155_;
goto v_resetjp_4122_;
}
v_resetjp_4122_:
{
lean_object* v_fst_4125_; lean_object* v_snd_4126_; lean_object* v___y_4128_; lean_object* v___y_4144_; lean_object* v_size_4150_; lean_object* v___x_4151_; uint8_t v___x_4152_; 
v_fst_4125_ = lean_ctor_get(v_b_4115_, 0);
v_snd_4126_ = lean_ctor_get(v_b_4115_, 1);
v_size_4150_ = lean_ctor_get(v_fst_4125_, 0);
v___x_4151_ = lean_unsigned_to_nat(0u);
v___x_4152_ = lean_nat_dec_eq(v_size_4150_, v___x_4151_);
if (v___x_4152_ == 0)
{
lean_object* v_index_4153_; 
v_index_4153_ = lean_ctor_get(v_val_4121_, 0);
lean_inc(v_index_4153_);
v___y_4144_ = v_index_4153_;
goto v___jp_4143_;
}
else
{
lean_object* v___x_4154_; 
lean_inc(v_snd_4126_);
lean_del_object(v___x_4123_);
lean_dec(v_val_4121_);
lean_dec_ref(v_b_4115_);
v___x_4154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4154_, 0, v_snd_4126_);
return v___x_4154_;
}
v___jp_4127_:
{
uint8_t v___x_4129_; 
v___x_4129_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_fst_4125_, v___y_4128_);
if (v___x_4129_ == 0)
{
lean_dec(v___y_4128_);
lean_dec(v_val_4121_);
v_i_4113_ = v___x_4118_;
goto _start;
}
else
{
lean_object* v___x_4132_; uint8_t v_isShared_4133_; uint8_t v_isSharedCheck_4140_; 
lean_inc(v_snd_4126_);
lean_inc(v_fst_4125_);
v_isSharedCheck_4140_ = !lean_is_exclusive(v_b_4115_);
if (v_isSharedCheck_4140_ == 0)
{
lean_object* v_unused_4141_; lean_object* v_unused_4142_; 
v_unused_4141_ = lean_ctor_get(v_b_4115_, 1);
lean_dec(v_unused_4141_);
v_unused_4142_ = lean_ctor_get(v_b_4115_, 0);
lean_dec(v_unused_4142_);
v___x_4132_ = v_b_4115_;
v_isShared_4133_ = v_isSharedCheck_4140_;
goto v_resetjp_4131_;
}
else
{
lean_dec(v_b_4115_);
v___x_4132_ = lean_box(0);
v_isShared_4133_ = v_isSharedCheck_4140_;
goto v_resetjp_4131_;
}
v_resetjp_4131_:
{
lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4137_; 
v___x_4134_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_fst_4125_, v___y_4128_);
lean_dec(v___y_4128_);
v___x_4135_ = lean_array_push(v_snd_4126_, v_val_4121_);
if (v_isShared_4133_ == 0)
{
lean_ctor_set(v___x_4132_, 1, v___x_4135_);
lean_ctor_set(v___x_4132_, 0, v___x_4134_);
v___x_4137_ = v___x_4132_;
goto v_reusejp_4136_;
}
else
{
lean_object* v_reuseFailAlloc_4139_; 
v_reuseFailAlloc_4139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4139_, 0, v___x_4134_);
lean_ctor_set(v_reuseFailAlloc_4139_, 1, v___x_4135_);
v___x_4137_ = v_reuseFailAlloc_4139_;
goto v_reusejp_4136_;
}
v_reusejp_4136_:
{
v_i_4113_ = v___x_4118_;
v_b_4115_ = v___x_4137_;
goto _start;
}
}
}
}
v___jp_4143_:
{
uint8_t v___x_4145_; 
v___x_4145_ = lean_nat_dec_lt(v___y_4144_, v_start_4111_);
lean_dec(v___y_4144_);
if (v___x_4145_ == 0)
{
lean_object* v_userName_4146_; 
lean_del_object(v___x_4123_);
v_userName_4146_ = lean_ctor_get(v_val_4121_, 2);
lean_inc(v_userName_4146_);
v___y_4128_ = v_userName_4146_;
goto v___jp_4127_;
}
else
{
lean_object* v___x_4148_; 
lean_inc(v_snd_4126_);
lean_dec(v_val_4121_);
lean_dec_ref(v_b_4115_);
if (v_isShared_4124_ == 0)
{
lean_ctor_set_tag(v___x_4123_, 0);
lean_ctor_set(v___x_4123_, 0, v_snd_4126_);
v___x_4148_ = v___x_4123_;
goto v_reusejp_4147_;
}
else
{
lean_object* v_reuseFailAlloc_4149_; 
v_reuseFailAlloc_4149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4149_, 0, v_snd_4126_);
v___x_4148_ = v_reuseFailAlloc_4149_;
goto v_reusejp_4147_;
}
v_reusejp_4147_:
{
return v___x_4148_;
}
}
}
}
}
else
{
v_i_4113_ = v___x_4118_;
goto _start;
}
}
else
{
lean_object* v___x_4156_; 
v___x_4156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4156_, 0, v_b_4115_);
return v___x_4156_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_start_4157_, lean_object* v_as_4158_, lean_object* v_i_4159_, lean_object* v_stop_4160_, lean_object* v_b_4161_){
_start:
{
size_t v_i_boxed_4162_; size_t v_stop_boxed_4163_; lean_object* v_res_4164_; 
v_i_boxed_4162_ = lean_unbox_usize(v_i_4159_);
lean_dec(v_i_4159_);
v_stop_boxed_4163_ = lean_unbox_usize(v_stop_4160_);
lean_dec(v_stop_4160_);
v_res_4164_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4157_, v_as_4158_, v_i_boxed_4162_, v_stop_boxed_4163_, v_b_4161_);
lean_dec_ref(v_as_4158_);
lean_dec(v_start_4157_);
return v_res_4164_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(lean_object* v_start_4165_, lean_object* v_x_4166_, lean_object* v_x_4167_){
_start:
{
if (lean_ptr_tag(v_x_4166_) == 0)
{
lean_object* v_cs_4168_; lean_object* v___x_4170_; uint8_t v_isShared_4171_; uint8_t v_isSharedCheck_4181_; 
v_cs_4168_ = lean_ctor_get(v_x_4166_, 0);
v_isSharedCheck_4181_ = !lean_is_exclusive(v_x_4166_);
if (v_isSharedCheck_4181_ == 0)
{
v___x_4170_ = v_x_4166_;
v_isShared_4171_ = v_isSharedCheck_4181_;
goto v_resetjp_4169_;
}
else
{
lean_inc(v_cs_4168_);
lean_dec(v_x_4166_);
v___x_4170_ = lean_box(0);
v_isShared_4171_ = v_isSharedCheck_4181_;
goto v_resetjp_4169_;
}
v_resetjp_4169_:
{
lean_object* v___x_4172_; lean_object* v___x_4173_; uint8_t v___x_4174_; 
v___x_4172_ = lean_array_get_size(v_cs_4168_);
v___x_4173_ = lean_unsigned_to_nat(0u);
v___x_4174_ = lean_nat_dec_lt(v___x_4173_, v___x_4172_);
if (v___x_4174_ == 0)
{
lean_object* v___x_4176_; 
lean_dec_ref(v_cs_4168_);
if (v_isShared_4171_ == 0)
{
lean_ctor_set_tag(v___x_4170_, 1);
lean_ctor_set(v___x_4170_, 0, v_x_4167_);
v___x_4176_ = v___x_4170_;
goto v_reusejp_4175_;
}
else
{
lean_object* v_reuseFailAlloc_4177_; 
v_reuseFailAlloc_4177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4177_, 0, v_x_4167_);
v___x_4176_ = v_reuseFailAlloc_4177_;
goto v_reusejp_4175_;
}
v_reusejp_4175_:
{
return v___x_4176_;
}
}
else
{
size_t v___x_4178_; size_t v___x_4179_; lean_object* v___x_4180_; 
lean_del_object(v___x_4170_);
v___x_4178_ = lean_usize_of_nat(v___x_4172_);
v___x_4179_ = ((size_t)0ULL);
v___x_4180_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4165_, v_cs_4168_, v___x_4178_, v___x_4179_, v_x_4167_);
lean_dec_ref(v_cs_4168_);
return v___x_4180_;
}
}
}
else
{
lean_object* v_vs_4182_; lean_object* v___x_4184_; uint8_t v_isShared_4185_; uint8_t v_isSharedCheck_4195_; 
v_vs_4182_ = lean_ctor_get(v_x_4166_, 0);
v_isSharedCheck_4195_ = !lean_is_exclusive(v_x_4166_);
if (v_isSharedCheck_4195_ == 0)
{
v___x_4184_ = v_x_4166_;
v_isShared_4185_ = v_isSharedCheck_4195_;
goto v_resetjp_4183_;
}
else
{
lean_inc(v_vs_4182_);
lean_dec(v_x_4166_);
v___x_4184_ = lean_box(0);
v_isShared_4185_ = v_isSharedCheck_4195_;
goto v_resetjp_4183_;
}
v_resetjp_4183_:
{
lean_object* v___x_4186_; lean_object* v___x_4187_; uint8_t v___x_4188_; 
v___x_4186_ = lean_array_get_size(v_vs_4182_);
v___x_4187_ = lean_unsigned_to_nat(0u);
v___x_4188_ = lean_nat_dec_lt(v___x_4187_, v___x_4186_);
if (v___x_4188_ == 0)
{
lean_object* v___x_4190_; 
lean_dec_ref(v_vs_4182_);
if (v_isShared_4185_ == 0)
{
lean_ctor_set(v___x_4184_, 0, v_x_4167_);
v___x_4190_ = v___x_4184_;
goto v_reusejp_4189_;
}
else
{
lean_object* v_reuseFailAlloc_4191_; 
v_reuseFailAlloc_4191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4191_, 0, v_x_4167_);
v___x_4190_ = v_reuseFailAlloc_4191_;
goto v_reusejp_4189_;
}
v_reusejp_4189_:
{
return v___x_4190_;
}
}
else
{
size_t v___x_4192_; size_t v___x_4193_; lean_object* v___x_4194_; 
lean_del_object(v___x_4184_);
v___x_4192_ = lean_usize_of_nat(v___x_4186_);
v___x_4193_ = ((size_t)0ULL);
v___x_4194_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4165_, v_vs_4182_, v___x_4192_, v___x_4193_, v_x_4167_);
lean_dec_ref(v_vs_4182_);
return v___x_4194_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_start_4196_, lean_object* v_as_4197_, size_t v_i_4198_, size_t v_stop_4199_, lean_object* v_b_4200_){
_start:
{
uint8_t v___x_4201_; 
v___x_4201_ = lean_usize_dec_eq(v_i_4198_, v_stop_4199_);
if (v___x_4201_ == 0)
{
size_t v___x_4202_; size_t v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; 
v___x_4202_ = ((size_t)1ULL);
v___x_4203_ = lean_usize_sub(v_i_4198_, v___x_4202_);
v___x_4204_ = lean_array_uget_borrowed(v_as_4197_, v___x_4203_);
lean_inc(v___x_4204_);
v___x_4205_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4196_, v___x_4204_, v_b_4200_);
if (lean_ptr_tag(v___x_4205_) == 0)
{
return v___x_4205_;
}
else
{
lean_object* v_a_4206_; 
v_a_4206_ = lean_ctor_get(v___x_4205_, 0);
lean_inc(v_a_4206_);
lean_dec_ref_known(v___x_4205_, 1);
v_i_4198_ = v___x_4203_;
v_b_4200_ = v_a_4206_;
goto _start;
}
}
else
{
lean_object* v___x_4208_; 
v___x_4208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4208_, 0, v_b_4200_);
return v___x_4208_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_start_4209_, lean_object* v_as_4210_, lean_object* v_i_4211_, lean_object* v_stop_4212_, lean_object* v_b_4213_){
_start:
{
size_t v_i_boxed_4214_; size_t v_stop_boxed_4215_; lean_object* v_res_4216_; 
v_i_boxed_4214_ = lean_unbox_usize(v_i_4211_);
lean_dec(v_i_4211_);
v_stop_boxed_4215_ = lean_unbox_usize(v_stop_4212_);
lean_dec(v_stop_4212_);
v_res_4216_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4209_, v_as_4210_, v_i_boxed_4214_, v_stop_boxed_4215_, v_b_4213_);
lean_dec_ref(v_as_4210_);
lean_dec(v_start_4209_);
return v_res_4216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg___boxed(lean_object* v_start_4217_, lean_object* v_x_4218_, lean_object* v_x_4219_){
_start:
{
lean_object* v_res_4220_; 
v_res_4220_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4217_, v_x_4218_, v_x_4219_);
lean_dec(v_start_4217_);
return v_res_4220_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(lean_object* v_start_4221_, lean_object* v_t_4222_, lean_object* v_init_4223_){
_start:
{
lean_object* v_root_4224_; lean_object* v_tail_4225_; lean_object* v___x_4226_; lean_object* v___x_4227_; uint8_t v___x_4228_; 
v_root_4224_ = lean_ctor_get(v_t_4222_, 0);
lean_inc_ref(v_root_4224_);
v_tail_4225_ = lean_ctor_get(v_t_4222_, 1);
lean_inc_ref(v_tail_4225_);
lean_dec_ref(v_t_4222_);
v___x_4226_ = lean_array_get_size(v_tail_4225_);
v___x_4227_ = lean_unsigned_to_nat(0u);
v___x_4228_ = lean_nat_dec_lt(v___x_4227_, v___x_4226_);
if (v___x_4228_ == 0)
{
lean_object* v___x_4229_; 
lean_dec_ref(v_tail_4225_);
v___x_4229_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4221_, v_root_4224_, v_init_4223_);
return v___x_4229_;
}
else
{
size_t v___x_4230_; size_t v___x_4231_; lean_object* v___x_4232_; 
v___x_4230_ = lean_usize_of_nat(v___x_4226_);
v___x_4231_ = ((size_t)0ULL);
v___x_4232_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4221_, v_tail_4225_, v___x_4230_, v___x_4231_, v_init_4223_);
lean_dec_ref(v_tail_4225_);
if (lean_ptr_tag(v___x_4232_) == 0)
{
lean_dec_ref(v_root_4224_);
return v___x_4232_;
}
else
{
lean_object* v_a_4233_; lean_object* v___x_4234_; 
v_a_4233_ = lean_ctor_get(v___x_4232_, 0);
lean_inc(v_a_4233_);
lean_dec_ref_known(v___x_4232_, 1);
v___x_4234_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4221_, v_root_4224_, v_a_4233_);
return v___x_4234_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg___boxed(lean_object* v_start_4235_, lean_object* v_t_4236_, lean_object* v_init_4237_){
_start:
{
lean_object* v_res_4238_; 
v_res_4238_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4235_, v_t_4236_, v_init_4237_);
lean_dec(v_start_4235_);
return v_res_4238_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(lean_object* v_start_4239_, lean_object* v_lctx_4240_, lean_object* v_init_4241_){
_start:
{
lean_object* v_decls_4242_; lean_object* v___x_4243_; 
v_decls_4242_ = lean_ctor_get(v_lctx_4240_, 1);
lean_inc_ref(v_decls_4242_);
lean_dec_ref(v_lctx_4240_);
v___x_4243_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4239_, v_decls_4242_, v_init_4241_);
return v___x_4243_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg___boxed(lean_object* v_start_4244_, lean_object* v_lctx_4245_, lean_object* v_init_4246_){
_start:
{
lean_object* v_res_4247_; 
v_res_4247_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4244_, v_lctx_4245_, v_init_4246_);
lean_dec(v_start_4244_);
return v_res_4247_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___redArg(lean_object* v_lctx_4250_, lean_object* v_userNames_4251_, lean_object* v_start_4252_){
_start:
{
lean_object* v___x_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; 
v___x_4253_ = ((lean_object*)(l_Lean_LocalContext_findFromUserNames___redArg___closed__0));
v___x_4254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4254_, 0, v_userNames_4251_);
lean_ctor_set(v___x_4254_, 1, v___x_4253_);
v___x_4255_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4252_, v_lctx_4250_, v___x_4254_);
if (lean_ptr_tag(v___x_4255_) == 0)
{
lean_object* v_a_4256_; lean_object* v___x_4257_; 
v_a_4256_ = lean_ctor_get(v___x_4255_, 0);
lean_inc(v_a_4256_);
lean_dec_ref_known(v___x_4255_, 1);
v___x_4257_ = l_Array_reverse___redArg(v_a_4256_);
return v___x_4257_;
}
else
{
lean_object* v_a_4258_; lean_object* v_snd_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; 
v_a_4258_ = lean_ctor_get(v___x_4255_, 0);
lean_inc(v_a_4258_);
lean_dec_ref_known(v___x_4255_, 1);
v_snd_4259_ = lean_ctor_get(v_a_4258_, 1);
lean_inc(v_snd_4259_);
lean_dec(v_a_4258_);
v___x_4260_ = l_Array_reverse___redArg(v_snd_4259_);
v___x_4261_ = l_Array_reverse___redArg(v___x_4260_);
return v___x_4261_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___redArg___boxed(lean_object* v_lctx_4262_, lean_object* v_userNames_4263_, lean_object* v_start_4264_){
_start:
{
lean_object* v_res_4265_; 
v_res_4265_ = l_Lean_LocalContext_findFromUserNames___redArg(v_lctx_4262_, v_userNames_4263_, v_start_4264_);
lean_dec(v_start_4264_);
return v_res_4265_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames(lean_object* v_00_u03b1_4266_, lean_object* v_lctx_4267_, lean_object* v_userNames_4268_, lean_object* v_start_4269_){
_start:
{
lean_object* v___x_4270_; 
v___x_4270_ = l_Lean_LocalContext_findFromUserNames___redArg(v_lctx_4267_, v_userNames_4268_, v_start_4269_);
return v___x_4270_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___boxed(lean_object* v_00_u03b1_4271_, lean_object* v_lctx_4272_, lean_object* v_userNames_4273_, lean_object* v_start_4274_){
_start:
{
lean_object* v_res_4275_; 
v_res_4275_ = l_Lean_LocalContext_findFromUserNames(v_00_u03b1_4271_, v_lctx_4272_, v_userNames_4273_, v_start_4274_);
lean_dec(v_start_4274_);
return v_res_4275_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0(lean_object* v_00_u03b2_4276_, lean_object* v_m_4277_, lean_object* v_a_4278_){
_start:
{
uint8_t v___x_4279_; 
v___x_4279_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_m_4277_, v_a_4278_);
return v___x_4279_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___boxed(lean_object* v_00_u03b2_4280_, lean_object* v_m_4281_, lean_object* v_a_4282_){
_start:
{
uint8_t v_res_4283_; lean_object* v_r_4284_; 
v_res_4283_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0(v_00_u03b2_4280_, v_m_4281_, v_a_4282_);
lean_dec(v_a_4282_);
lean_dec_ref(v_m_4281_);
v_r_4284_ = lean_box(v_res_4283_);
return v_r_4284_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1(lean_object* v_00_u03b2_4285_, lean_object* v_m_4286_, lean_object* v_a_4287_){
_start:
{
lean_object* v___x_4288_; 
v___x_4288_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_m_4286_, v_a_4287_);
return v___x_4288_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___boxed(lean_object* v_00_u03b2_4289_, lean_object* v_m_4290_, lean_object* v_a_4291_){
_start:
{
lean_object* v_res_4292_; 
v_res_4292_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1(v_00_u03b2_4289_, v_m_4290_, v_a_4291_);
lean_dec(v_a_4291_);
return v_res_4292_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2(lean_object* v_00_u03b1_4293_, lean_object* v_start_4294_, lean_object* v_lctx_4295_, lean_object* v_init_4296_){
_start:
{
lean_object* v___x_4297_; 
v___x_4297_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4294_, v_lctx_4295_, v_init_4296_);
return v___x_4297_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___boxed(lean_object* v_00_u03b1_4298_, lean_object* v_start_4299_, lean_object* v_lctx_4300_, lean_object* v_init_4301_){
_start:
{
lean_object* v_res_4302_; 
v_res_4302_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2(v_00_u03b1_4298_, v_start_4299_, v_lctx_4300_, v_init_4301_);
lean_dec(v_start_4299_);
return v_res_4302_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0(lean_object* v_00_u03b2_4303_, lean_object* v_a_4304_, lean_object* v_x_4305_){
_start:
{
uint8_t v___x_4306_; 
v___x_4306_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4304_, v_x_4305_);
return v___x_4306_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4307_, lean_object* v_a_4308_, lean_object* v_x_4309_){
_start:
{
uint8_t v_res_4310_; lean_object* v_r_4311_; 
v_res_4310_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0(v_00_u03b2_4307_, v_a_4308_, v_x_4309_);
lean_dec(v_x_4309_);
lean_dec(v_a_4308_);
v_r_4311_ = lean_box(v_res_4310_);
return v_r_4311_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2(lean_object* v_00_u03b2_4312_, lean_object* v_a_4313_, lean_object* v_x_4314_){
_start:
{
lean_object* v___x_4315_; 
v___x_4315_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4313_, v_x_4314_);
return v___x_4315_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___boxed(lean_object* v_00_u03b2_4316_, lean_object* v_a_4317_, lean_object* v_x_4318_){
_start:
{
lean_object* v_res_4319_; 
v_res_4319_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2(v_00_u03b2_4316_, v_a_4317_, v_x_4318_);
lean_dec(v_a_4317_);
return v_res_4319_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4(lean_object* v_00_u03b1_4320_, lean_object* v_start_4321_, lean_object* v_t_4322_, lean_object* v_init_4323_){
_start:
{
lean_object* v___x_4324_; 
v___x_4324_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4321_, v_t_4322_, v_init_4323_);
return v___x_4324_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___boxed(lean_object* v_00_u03b1_4325_, lean_object* v_start_4326_, lean_object* v_t_4327_, lean_object* v_init_4328_){
_start:
{
lean_object* v_res_4329_; 
v_res_4329_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4(v_00_u03b1_4325_, v_start_4326_, v_t_4327_, v_init_4328_);
lean_dec(v_start_4326_);
return v_res_4329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5(lean_object* v_00_u03b1_4330_, lean_object* v_start_4331_, lean_object* v_x_4332_, lean_object* v_x_4333_){
_start:
{
lean_object* v___x_4334_; 
v___x_4334_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4331_, v_x_4332_, v_x_4333_);
return v___x_4334_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___boxed(lean_object* v_00_u03b1_4335_, lean_object* v_start_4336_, lean_object* v_x_4337_, lean_object* v_x_4338_){
_start:
{
lean_object* v_res_4339_; 
v_res_4339_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5(v_00_u03b1_4335_, v_start_4336_, v_x_4337_, v_x_4338_);
lean_dec(v_start_4336_);
return v_res_4339_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6(lean_object* v_00_u03b1_4340_, lean_object* v_start_4341_, lean_object* v_as_4342_, size_t v_i_4343_, size_t v_stop_4344_, lean_object* v_b_4345_){
_start:
{
lean_object* v___x_4346_; 
v___x_4346_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4341_, v_as_4342_, v_i_4343_, v_stop_4344_, v_b_4345_);
return v___x_4346_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_4347_, lean_object* v_start_4348_, lean_object* v_as_4349_, lean_object* v_i_4350_, lean_object* v_stop_4351_, lean_object* v_b_4352_){
_start:
{
size_t v_i_boxed_4353_; size_t v_stop_boxed_4354_; lean_object* v_res_4355_; 
v_i_boxed_4353_ = lean_unbox_usize(v_i_4350_);
lean_dec(v_i_4350_);
v_stop_boxed_4354_ = lean_unbox_usize(v_stop_4351_);
lean_dec(v_stop_4351_);
v_res_4355_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6(v_00_u03b1_4347_, v_start_4348_, v_as_4349_, v_i_boxed_4353_, v_stop_boxed_4354_, v_b_4352_);
lean_dec_ref(v_as_4349_);
lean_dec(v_start_4348_);
return v_res_4355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6(lean_object* v_00_u03b1_4356_, lean_object* v_start_4357_, lean_object* v_as_4358_, size_t v_i_4359_, size_t v_stop_4360_, lean_object* v_b_4361_){
_start:
{
lean_object* v___x_4362_; 
v___x_4362_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4357_, v_as_4358_, v_i_4359_, v_stop_4360_, v_b_4361_);
return v___x_4362_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___boxed(lean_object* v_00_u03b1_4363_, lean_object* v_start_4364_, lean_object* v_as_4365_, lean_object* v_i_4366_, lean_object* v_stop_4367_, lean_object* v_b_4368_){
_start:
{
size_t v_i_boxed_4369_; size_t v_stop_boxed_4370_; lean_object* v_res_4371_; 
v_i_boxed_4369_ = lean_unbox_usize(v_i_4366_);
lean_dec(v_i_4366_);
v_stop_boxed_4370_ = lean_unbox_usize(v_stop_4367_);
lean_dec(v_stop_4367_);
v_res_4371_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6(v_00_u03b1_4363_, v_start_4364_, v_as_4365_, v_i_boxed_4369_, v_stop_boxed_4370_, v_b_4368_);
lean_dec_ref(v_as_4365_);
lean_dec(v_start_4364_);
return v_res_4371_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLCtxOfMonadLift___redArg(lean_object* v_inst_4372_, lean_object* v_inst_4373_){
_start:
{
lean_object* v___x_4374_; 
v___x_4374_ = lean_apply_2(v_inst_4372_, lean_box(0), v_inst_4373_);
return v___x_4374_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLCtxOfMonadLift(lean_object* v_m_4375_, lean_object* v_n_4376_, lean_object* v_inst_4377_, lean_object* v_inst_4378_){
_start:
{
lean_object* v___x_4379_; 
v___x_4379_ = lean_apply_2(v_inst_4377_, lean_box(0), v_inst_4378_);
return v___x_4379_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__0(lean_object* v_toPure_4380_, lean_object* v_d_x3f_4381_, lean_object* v_b_4382_){
_start:
{
if (!lean_is_scalar(v_d_x3f_4381_))
{
lean_object* v_val_4385_; lean_object* v___x_4387_; uint8_t v_isShared_4388_; uint8_t v_isSharedCheck_4400_; 
v_val_4385_ = lean_ctor_get(v_d_x3f_4381_, 0);
v_isSharedCheck_4400_ = !lean_is_exclusive(v_d_x3f_4381_);
if (v_isSharedCheck_4400_ == 0)
{
v___x_4387_ = v_d_x3f_4381_;
v_isShared_4388_ = v_isSharedCheck_4400_;
goto v_resetjp_4386_;
}
else
{
lean_inc(v_val_4385_);
lean_dec(v_d_x3f_4381_);
v___x_4387_ = lean_box(0);
v_isShared_4388_ = v_isSharedCheck_4400_;
goto v_resetjp_4386_;
}
v_resetjp_4386_:
{
uint8_t v___x_4389_; 
v___x_4389_ = l_Lean_LocalDecl_isImplementationDetail(v_val_4385_);
if (v___x_4389_ == 0)
{
lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4393_; 
v___x_4390_ = l_Lean_LocalDecl_toExpr(v_val_4385_);
v___x_4391_ = lean_array_push(v_b_4382_, v___x_4390_);
if (v_isShared_4388_ == 0)
{
lean_ctor_set(v___x_4387_, 0, v___x_4391_);
v___x_4393_ = v___x_4387_;
goto v_reusejp_4392_;
}
else
{
lean_object* v_reuseFailAlloc_4395_; 
v_reuseFailAlloc_4395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4395_, 0, v___x_4391_);
v___x_4393_ = v_reuseFailAlloc_4395_;
goto v_reusejp_4392_;
}
v_reusejp_4392_:
{
lean_object* v___x_4394_; 
v___x_4394_ = lean_apply_2(v_toPure_4380_, lean_box(0), v___x_4393_);
return v___x_4394_;
}
}
else
{
lean_object* v___x_4397_; 
lean_dec(v_val_4385_);
if (v_isShared_4388_ == 0)
{
lean_ctor_set(v___x_4387_, 0, v_b_4382_);
v___x_4397_ = v___x_4387_;
goto v_reusejp_4396_;
}
else
{
lean_object* v_reuseFailAlloc_4399_; 
v_reuseFailAlloc_4399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4399_, 0, v_b_4382_);
v___x_4397_ = v_reuseFailAlloc_4399_;
goto v_reusejp_4396_;
}
v_reusejp_4396_:
{
lean_object* v___x_4398_; 
v___x_4398_ = lean_apply_2(v_toPure_4380_, lean_box(0), v___x_4397_);
return v___x_4398_;
}
}
}
}
else
{
lean_object* v___x_4383_; lean_object* v___x_4384_; 
v___x_4383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4383_, 0, v_b_4382_);
v___x_4384_ = lean_apply_2(v_toPure_4380_, lean_box(0), v___x_4383_);
return v___x_4384_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__1(lean_object* v_toPure_4401_, lean_object* v_____s_4402_){
_start:
{
lean_object* v___x_4403_; 
v___x_4403_ = lean_apply_2(v_toPure_4401_, lean_box(0), v_____s_4402_);
return v___x_4403_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__2(lean_object* v_inst_4404_, lean_object* v_hs_4405_, lean_object* v___f_4406_, lean_object* v_toBind_4407_, lean_object* v___f_4408_, lean_object* v_____do__lift_4409_){
_start:
{
lean_object* v_decls_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; 
v_decls_4410_ = lean_ctor_get(v_____do__lift_4409_, 1);
v___x_4411_ = l_Lean_PersistentArray_forIn___redArg(v_inst_4404_, v_decls_4410_, v_hs_4405_, v___f_4406_);
v___x_4412_ = lean_apply_4(v_toBind_4407_, lean_box(0), lean_box(0), v___x_4411_, v___f_4408_);
return v___x_4412_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__2___boxed(lean_object* v_inst_4413_, lean_object* v_hs_4414_, lean_object* v___f_4415_, lean_object* v_toBind_4416_, lean_object* v___f_4417_, lean_object* v_____do__lift_4418_){
_start:
{
lean_object* v_res_4419_; 
v_res_4419_ = l_Lean_getLocalHyps___redArg___lam__2(v_inst_4413_, v_hs_4414_, v___f_4415_, v_toBind_4416_, v___f_4417_, v_____do__lift_4418_);
lean_dec_ref(v_____do__lift_4418_);
return v_res_4419_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg(lean_object* v_inst_4422_, lean_object* v_inst_4423_){
_start:
{
lean_object* v_toApplicative_4424_; lean_object* v_toBind_4425_; lean_object* v_toPure_4426_; lean_object* v_hs_4427_; lean_object* v___f_4428_; lean_object* v___f_4429_; lean_object* v___f_4430_; lean_object* v___x_4431_; 
v_toApplicative_4424_ = lean_ctor_get(v_inst_4422_, 0);
v_toBind_4425_ = lean_ctor_get(v_inst_4422_, 1);
lean_inc_n(v_toBind_4425_, 2);
v_toPure_4426_ = lean_ctor_get(v_toApplicative_4424_, 1);
v_hs_4427_ = ((lean_object*)(l_Lean_getLocalHyps___redArg___closed__0));
lean_inc_n(v_toPure_4426_, 2);
v___f_4428_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4428_, 0, v_toPure_4426_);
v___f_4429_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4429_, 0, v_toPure_4426_);
v___f_4430_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_4430_, 0, v_inst_4422_);
lean_closure_set(v___f_4430_, 1, v_hs_4427_);
lean_closure_set(v___f_4430_, 2, v___f_4428_);
lean_closure_set(v___f_4430_, 3, v_toBind_4425_);
lean_closure_set(v___f_4430_, 4, v___f_4429_);
v___x_4431_ = lean_apply_4(v_toBind_4425_, lean_box(0), lean_box(0), v_inst_4423_, v___f_4430_);
return v___x_4431_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps(lean_object* v_m_4432_, lean_object* v_inst_4433_, lean_object* v_inst_4434_){
_start:
{
lean_object* v___x_4435_; 
v___x_4435_ = l_Lean_getLocalHyps___redArg(v_inst_4433_, v_inst_4434_);
return v___x_4435_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_replaceFVarId(lean_object* v_fvarId_4436_, lean_object* v_e_4437_, lean_object* v_d_4438_){
_start:
{
lean_object* v___y_4440_; lean_object* v_fvarId_4472_; 
v_fvarId_4472_ = lean_ctor_get(v_d_4438_, 1);
lean_inc(v_fvarId_4472_);
v___y_4440_ = v_fvarId_4472_;
goto v___jp_4439_;
v___jp_4439_:
{
uint8_t v___x_4441_; 
v___x_4441_ = l_Lean_instBEqFVarId_beq(v___y_4440_, v_fvarId_4436_);
lean_dec(v___y_4440_);
if (v___x_4441_ == 0)
{
if (lean_ptr_tag(v_d_4438_) == 0)
{
lean_object* v_index_4442_; lean_object* v_fvarId_4443_; lean_object* v_userName_4444_; lean_object* v_type_4445_; uint8_t v_bi_4446_; uint8_t v_kind_4447_; lean_object* v___x_4449_; uint8_t v_isShared_4450_; uint8_t v_isSharedCheck_4455_; 
v_index_4442_ = lean_ctor_get(v_d_4438_, 0);
v_fvarId_4443_ = lean_ctor_get(v_d_4438_, 1);
v_userName_4444_ = lean_ctor_get(v_d_4438_, 2);
v_type_4445_ = lean_ctor_get(v_d_4438_, 3);
v_bi_4446_ = lean_ctor_get_uint8(v_d_4438_, sizeof(void*)*4);
v_kind_4447_ = lean_ctor_get_uint8(v_d_4438_, sizeof(void*)*4 + 1);
v_isSharedCheck_4455_ = !lean_is_exclusive(v_d_4438_);
if (v_isSharedCheck_4455_ == 0)
{
v___x_4449_ = v_d_4438_;
v_isShared_4450_ = v_isSharedCheck_4455_;
goto v_resetjp_4448_;
}
else
{
lean_inc(v_type_4445_);
lean_inc(v_userName_4444_);
lean_inc(v_fvarId_4443_);
lean_inc(v_index_4442_);
lean_dec(v_d_4438_);
v___x_4449_ = lean_box(0);
v_isShared_4450_ = v_isSharedCheck_4455_;
goto v_resetjp_4448_;
}
v_resetjp_4448_:
{
lean_object* v___x_4451_; lean_object* v___x_4453_; 
v___x_4451_ = l_Lean_Expr_replaceFVarId(v_type_4445_, v_fvarId_4436_, v_e_4437_);
lean_dec_ref(v_type_4445_);
if (v_isShared_4450_ == 0)
{
lean_ctor_set(v___x_4449_, 3, v___x_4451_);
v___x_4453_ = v___x_4449_;
goto v_reusejp_4452_;
}
else
{
lean_object* v_reuseFailAlloc_4454_; 
v_reuseFailAlloc_4454_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4454_, 0, v_index_4442_);
lean_ctor_set(v_reuseFailAlloc_4454_, 1, v_fvarId_4443_);
lean_ctor_set(v_reuseFailAlloc_4454_, 2, v_userName_4444_);
lean_ctor_set(v_reuseFailAlloc_4454_, 3, v___x_4451_);
lean_ctor_set_uint8(v_reuseFailAlloc_4454_, sizeof(void*)*4, v_bi_4446_);
lean_ctor_set_uint8(v_reuseFailAlloc_4454_, sizeof(void*)*4 + 1, v_kind_4447_);
v___x_4453_ = v_reuseFailAlloc_4454_;
goto v_reusejp_4452_;
}
v_reusejp_4452_:
{
return v___x_4453_;
}
}
}
else
{
lean_object* v_index_4456_; lean_object* v_fvarId_4457_; lean_object* v_userName_4458_; lean_object* v_type_4459_; lean_object* v_value_4460_; uint8_t v_nondep_4461_; uint8_t v_kind_4462_; lean_object* v___x_4464_; uint8_t v_isShared_4465_; uint8_t v_isSharedCheck_4471_; 
v_index_4456_ = lean_ctor_get(v_d_4438_, 0);
v_fvarId_4457_ = lean_ctor_get(v_d_4438_, 1);
v_userName_4458_ = lean_ctor_get(v_d_4438_, 2);
v_type_4459_ = lean_ctor_get(v_d_4438_, 3);
v_value_4460_ = lean_ctor_get(v_d_4438_, 4);
v_nondep_4461_ = lean_ctor_get_uint8(v_d_4438_, sizeof(void*)*5);
v_kind_4462_ = lean_ctor_get_uint8(v_d_4438_, sizeof(void*)*5 + 1);
v_isSharedCheck_4471_ = !lean_is_exclusive(v_d_4438_);
if (v_isSharedCheck_4471_ == 0)
{
v___x_4464_ = v_d_4438_;
v_isShared_4465_ = v_isSharedCheck_4471_;
goto v_resetjp_4463_;
}
else
{
lean_inc(v_value_4460_);
lean_inc(v_type_4459_);
lean_inc(v_userName_4458_);
lean_inc(v_fvarId_4457_);
lean_inc(v_index_4456_);
lean_dec(v_d_4438_);
v___x_4464_ = lean_box(0);
v_isShared_4465_ = v_isSharedCheck_4471_;
goto v_resetjp_4463_;
}
v_resetjp_4463_:
{
lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___x_4469_; 
lean_inc(v_fvarId_4436_);
v___x_4466_ = l_Lean_Expr_replaceFVarId(v_type_4459_, v_fvarId_4436_, v_e_4437_);
lean_dec_ref(v_type_4459_);
v___x_4467_ = l_Lean_Expr_replaceFVarId(v_value_4460_, v_fvarId_4436_, v_e_4437_);
lean_dec_ref(v_value_4460_);
if (v_isShared_4465_ == 0)
{
lean_ctor_set(v___x_4464_, 4, v___x_4467_);
lean_ctor_set(v___x_4464_, 3, v___x_4466_);
v___x_4469_ = v___x_4464_;
goto v_reusejp_4468_;
}
else
{
lean_object* v_reuseFailAlloc_4470_; 
v_reuseFailAlloc_4470_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_4470_, 0, v_index_4456_);
lean_ctor_set(v_reuseFailAlloc_4470_, 1, v_fvarId_4457_);
lean_ctor_set(v_reuseFailAlloc_4470_, 2, v_userName_4458_);
lean_ctor_set(v_reuseFailAlloc_4470_, 3, v___x_4466_);
lean_ctor_set(v_reuseFailAlloc_4470_, 4, v___x_4467_);
lean_ctor_set_uint8(v_reuseFailAlloc_4470_, sizeof(void*)*5, v_nondep_4461_);
lean_ctor_set_uint8(v_reuseFailAlloc_4470_, sizeof(void*)*5 + 1, v_kind_4462_);
v___x_4469_ = v_reuseFailAlloc_4470_;
goto v_reusejp_4468_;
}
v_reusejp_4468_:
{
return v___x_4469_;
}
}
}
}
else
{
lean_dec(v_fvarId_4436_);
return v_d_4438_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_replaceFVarId___boxed(lean_object* v_fvarId_4473_, lean_object* v_e_4474_, lean_object* v_d_4475_){
_start:
{
lean_object* v_res_4476_; 
v_res_4476_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4473_, v_e_4474_, v_d_4475_);
lean_dec_ref(v_e_4474_);
return v_res_4476_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId___lam__0(lean_object* v_fvarId_4477_, lean_object* v_e_4478_, lean_object* v_x_4479_){
_start:
{
lean_object* v___x_4480_; 
v___x_4480_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4477_, v_e_4478_, v_x_4479_);
return v___x_4480_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId___lam__0___boxed(lean_object* v_fvarId_4481_, lean_object* v_e_4482_, lean_object* v_x_4483_){
_start:
{
lean_object* v_res_4484_; 
v_res_4484_ = l_Lean_LocalContext_replaceFVarId___lam__0(v_fvarId_4481_, v_e_4482_, v_x_4483_);
lean_dec_ref(v_e_4482_);
return v_res_4484_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(lean_object* v_fvarId_4485_, lean_object* v_e_4486_, size_t v_sz_4487_, size_t v_i_4488_, lean_object* v_bs_4489_){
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
size_t v___x_4496_; size_t v___x_4497_; lean_object* v___x_4498_; 
v___x_4496_ = ((size_t)1ULL);
v___x_4497_ = lean_usize_add(v_i_4488_, v___x_4496_);
v___x_4498_ = lean_array_uset(v_bs_x27_4493_, v_i_4488_, v___y_4495_);
v_i_4488_ = v___x_4497_;
v_bs_4489_ = v___x_4498_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2___boxed(lean_object* v_fvarId_4509_, lean_object* v_e_4510_, lean_object* v_sz_4511_, lean_object* v_i_4512_, lean_object* v_bs_4513_){
_start:
{
size_t v_sz_boxed_4514_; size_t v_i_boxed_4515_; lean_object* v_res_4516_; 
v_sz_boxed_4514_ = lean_unbox_usize(v_sz_4511_);
lean_dec(v_sz_4511_);
v_i_boxed_4515_ = lean_unbox_usize(v_i_4512_);
lean_dec(v_i_4512_);
v_res_4516_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4509_, v_e_4510_, v_sz_boxed_4514_, v_i_boxed_4515_, v_bs_4513_);
lean_dec_ref(v_e_4510_);
return v_res_4516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1(lean_object* v_fvarId_4517_, lean_object* v_e_4518_, size_t v_sz_4519_, size_t v_i_4520_, lean_object* v_bs_4521_){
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
lean_object* v_v_4523_; lean_object* v___x_4524_; lean_object* v_bs_x27_4525_; lean_object* v___y_4527_; 
v_v_4523_ = lean_array_uget(v_bs_4521_, v_i_4520_);
v___x_4524_ = lean_unsigned_to_nat(0u);
v_bs_x27_4525_ = lean_array_uset(v_bs_4521_, v_i_4520_, v___x_4524_);
if (!lean_is_scalar(v_v_4523_))
{
lean_object* v_val_4532_; lean_object* v___x_4534_; uint8_t v_isShared_4535_; uint8_t v_isSharedCheck_4540_; 
v_val_4532_ = lean_ctor_get(v_v_4523_, 0);
v_isSharedCheck_4540_ = !lean_is_exclusive(v_v_4523_);
if (v_isSharedCheck_4540_ == 0)
{
v___x_4534_ = v_v_4523_;
v_isShared_4535_ = v_isSharedCheck_4540_;
goto v_resetjp_4533_;
}
else
{
lean_inc(v_val_4532_);
lean_dec(v_v_4523_);
v___x_4534_ = lean_box(0);
v_isShared_4535_ = v_isSharedCheck_4540_;
goto v_resetjp_4533_;
}
v_resetjp_4533_:
{
lean_object* v___x_4536_; lean_object* v___x_4538_; 
lean_inc(v_fvarId_4517_);
v___x_4536_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4517_, v_e_4518_, v_val_4532_);
if (v_isShared_4535_ == 0)
{
lean_ctor_set(v___x_4534_, 0, v___x_4536_);
v___x_4538_ = v___x_4534_;
goto v_reusejp_4537_;
}
else
{
lean_object* v_reuseFailAlloc_4539_; 
v_reuseFailAlloc_4539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4539_, 0, v___x_4536_);
v___x_4538_ = v_reuseFailAlloc_4539_;
goto v_reusejp_4537_;
}
v_reusejp_4537_:
{
v___y_4527_ = v___x_4538_;
goto v___jp_4526_;
}
}
}
else
{
v___y_4527_ = v_v_4523_;
goto v___jp_4526_;
}
v___jp_4526_:
{
size_t v___x_4528_; size_t v___x_4529_; lean_object* v___x_4530_; lean_object* v___x_4531_; 
v___x_4528_ = ((size_t)1ULL);
v___x_4529_ = lean_usize_add(v_i_4520_, v___x_4528_);
v___x_4530_ = lean_array_uset(v_bs_x27_4525_, v_i_4520_, v___y_4527_);
v___x_4531_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4517_, v_e_4518_, v_sz_4519_, v___x_4529_, v___x_4530_);
return v___x_4531_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1___boxed(lean_object* v_fvarId_4541_, lean_object* v_e_4542_, lean_object* v_sz_4543_, lean_object* v_i_4544_, lean_object* v_bs_4545_){
_start:
{
size_t v_sz_boxed_4546_; size_t v_i_boxed_4547_; lean_object* v_res_4548_; 
v_sz_boxed_4546_ = lean_unbox_usize(v_sz_4543_);
lean_dec(v_sz_4543_);
v_i_boxed_4547_ = lean_unbox_usize(v_i_4544_);
lean_dec(v_i_4544_);
v_res_4548_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1(v_fvarId_4541_, v_e_4542_, v_sz_boxed_4546_, v_i_boxed_4547_, v_bs_4545_);
lean_dec_ref(v_e_4542_);
return v_res_4548_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5(lean_object* v_fvarId_4549_, lean_object* v_e_4550_, size_t v_sz_4551_, size_t v_i_4552_, lean_object* v_bs_4553_){
_start:
{
uint8_t v___x_4554_; 
v___x_4554_ = lean_usize_dec_lt(v_i_4552_, v_sz_4551_);
if (v___x_4554_ == 0)
{
lean_dec(v_fvarId_4549_);
return v_bs_4553_;
}
else
{
lean_object* v_v_4555_; lean_object* v___x_4556_; lean_object* v_bs_x27_4557_; lean_object* v___x_4558_; size_t v___x_4559_; size_t v___x_4560_; lean_object* v___x_4561_; 
v_v_4555_ = lean_array_uget(v_bs_4553_, v_i_4552_);
v___x_4556_ = lean_unsigned_to_nat(0u);
v_bs_x27_4557_ = lean_array_uset(v_bs_4553_, v_i_4552_, v___x_4556_);
lean_inc(v_fvarId_4549_);
v___x_4558_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__4(v_fvarId_4549_, v_e_4550_, v_v_4555_);
v___x_4559_ = ((size_t)1ULL);
v___x_4560_ = lean_usize_add(v_i_4552_, v___x_4559_);
v___x_4561_ = lean_array_uset(v_bs_x27_4557_, v_i_4552_, v___x_4558_);
v_i_4552_ = v___x_4560_;
v_bs_4553_ = v___x_4561_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__4(lean_object* v_fvarId_4563_, lean_object* v_e_4564_, lean_object* v_x_4565_){
_start:
{
if (lean_ptr_tag(v_x_4565_) == 0)
{
lean_object* v_cs_4566_; lean_object* v___x_4568_; uint8_t v_isShared_4569_; uint8_t v_isSharedCheck_4576_; 
v_cs_4566_ = lean_ctor_get(v_x_4565_, 0);
v_isSharedCheck_4576_ = !lean_is_exclusive(v_x_4565_);
if (v_isSharedCheck_4576_ == 0)
{
v___x_4568_ = v_x_4565_;
v_isShared_4569_ = v_isSharedCheck_4576_;
goto v_resetjp_4567_;
}
else
{
lean_inc(v_cs_4566_);
lean_dec(v_x_4565_);
v___x_4568_ = lean_box(0);
v_isShared_4569_ = v_isSharedCheck_4576_;
goto v_resetjp_4567_;
}
v_resetjp_4567_:
{
size_t v_sz_4570_; size_t v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4574_; 
v_sz_4570_ = lean_array_size(v_cs_4566_);
v___x_4571_ = ((size_t)0ULL);
v___x_4572_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5(v_fvarId_4563_, v_e_4564_, v_sz_4570_, v___x_4571_, v_cs_4566_);
if (v_isShared_4569_ == 0)
{
lean_ctor_set(v___x_4568_, 0, v___x_4572_);
v___x_4574_ = v___x_4568_;
goto v_reusejp_4573_;
}
else
{
lean_object* v_reuseFailAlloc_4575_; 
v_reuseFailAlloc_4575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4575_, 0, v___x_4572_);
v___x_4574_ = v_reuseFailAlloc_4575_;
goto v_reusejp_4573_;
}
v_reusejp_4573_:
{
return v___x_4574_;
}
}
}
else
{
lean_object* v_vs_4577_; lean_object* v___x_4579_; uint8_t v_isShared_4580_; uint8_t v_isSharedCheck_4587_; 
v_vs_4577_ = lean_ctor_get(v_x_4565_, 0);
v_isSharedCheck_4587_ = !lean_is_exclusive(v_x_4565_);
if (v_isSharedCheck_4587_ == 0)
{
v___x_4579_ = v_x_4565_;
v_isShared_4580_ = v_isSharedCheck_4587_;
goto v_resetjp_4578_;
}
else
{
lean_inc(v_vs_4577_);
lean_dec(v_x_4565_);
v___x_4579_ = lean_box(0);
v_isShared_4580_ = v_isSharedCheck_4587_;
goto v_resetjp_4578_;
}
v_resetjp_4578_:
{
size_t v_sz_4581_; size_t v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4585_; 
v_sz_4581_ = lean_array_size(v_vs_4577_);
v___x_4582_ = ((size_t)0ULL);
v___x_4583_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4563_, v_e_4564_, v_sz_4581_, v___x_4582_, v_vs_4577_);
if (v_isShared_4580_ == 0)
{
lean_ctor_set(v___x_4579_, 0, v___x_4583_);
v___x_4585_ = v___x_4579_;
goto v_reusejp_4584_;
}
else
{
lean_object* v_reuseFailAlloc_4586_; 
v_reuseFailAlloc_4586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4586_, 0, v___x_4583_);
v___x_4585_ = v_reuseFailAlloc_4586_;
goto v_reusejp_4584_;
}
v_reusejp_4584_:
{
return v___x_4585_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__4___boxed(lean_object* v_fvarId_4588_, lean_object* v_e_4589_, lean_object* v_x_4590_){
_start:
{
lean_object* v_res_4591_; 
v_res_4591_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__4(v_fvarId_4588_, v_e_4589_, v_x_4590_);
lean_dec_ref(v_e_4589_);
return v_res_4591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5___boxed(lean_object* v_fvarId_4592_, lean_object* v_e_4593_, lean_object* v_sz_4594_, lean_object* v_i_4595_, lean_object* v_bs_4596_){
_start:
{
size_t v_sz_boxed_4597_; size_t v_i_boxed_4598_; lean_object* v_res_4599_; 
v_sz_boxed_4597_ = lean_unbox_usize(v_sz_4594_);
lean_dec(v_sz_4594_);
v_i_boxed_4598_ = lean_unbox_usize(v_i_4595_);
lean_dec(v_i_4595_);
v_res_4599_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5(v_fvarId_4592_, v_e_4593_, v_sz_boxed_4597_, v_i_boxed_4598_, v_bs_4596_);
lean_dec_ref(v_e_4593_);
return v_res_4599_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2(lean_object* v_fvarId_4600_, lean_object* v_e_4601_, lean_object* v_x_4602_){
_start:
{
if (lean_ptr_tag(v_x_4602_) == 0)
{
lean_object* v_cs_4603_; lean_object* v___x_4605_; uint8_t v_isShared_4606_; uint8_t v_isSharedCheck_4613_; 
v_cs_4603_ = lean_ctor_get(v_x_4602_, 0);
v_isSharedCheck_4613_ = !lean_is_exclusive(v_x_4602_);
if (v_isSharedCheck_4613_ == 0)
{
v___x_4605_ = v_x_4602_;
v_isShared_4606_ = v_isSharedCheck_4613_;
goto v_resetjp_4604_;
}
else
{
lean_inc(v_cs_4603_);
lean_dec(v_x_4602_);
v___x_4605_ = lean_box(0);
v_isShared_4606_ = v_isSharedCheck_4613_;
goto v_resetjp_4604_;
}
v_resetjp_4604_:
{
size_t v_sz_4607_; size_t v___x_4608_; lean_object* v___x_4609_; lean_object* v___x_4611_; 
v_sz_4607_ = lean_array_size(v_cs_4603_);
v___x_4608_ = ((size_t)0ULL);
v___x_4609_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2_spec__5(v_fvarId_4600_, v_e_4601_, v_sz_4607_, v___x_4608_, v_cs_4603_);
if (v_isShared_4606_ == 0)
{
lean_ctor_set(v___x_4605_, 0, v___x_4609_);
v___x_4611_ = v___x_4605_;
goto v_reusejp_4610_;
}
else
{
lean_object* v_reuseFailAlloc_4612_; 
v_reuseFailAlloc_4612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4612_, 0, v___x_4609_);
v___x_4611_ = v_reuseFailAlloc_4612_;
goto v_reusejp_4610_;
}
v_reusejp_4610_:
{
return v___x_4611_;
}
}
}
else
{
lean_object* v_vs_4614_; lean_object* v___x_4616_; uint8_t v_isShared_4617_; uint8_t v_isSharedCheck_4624_; 
v_vs_4614_ = lean_ctor_get(v_x_4602_, 0);
v_isSharedCheck_4624_ = !lean_is_exclusive(v_x_4602_);
if (v_isSharedCheck_4624_ == 0)
{
v___x_4616_ = v_x_4602_;
v_isShared_4617_ = v_isSharedCheck_4624_;
goto v_resetjp_4615_;
}
else
{
lean_inc(v_vs_4614_);
lean_dec(v_x_4602_);
v___x_4616_ = lean_box(0);
v_isShared_4617_ = v_isSharedCheck_4624_;
goto v_resetjp_4615_;
}
v_resetjp_4615_:
{
size_t v_sz_4618_; size_t v___x_4619_; lean_object* v___x_4620_; lean_object* v___x_4622_; 
v_sz_4618_ = lean_array_size(v_vs_4614_);
v___x_4619_ = ((size_t)0ULL);
v___x_4620_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4600_, v_e_4601_, v_sz_4618_, v___x_4619_, v_vs_4614_);
if (v_isShared_4617_ == 0)
{
lean_ctor_set(v___x_4616_, 0, v___x_4620_);
v___x_4622_ = v___x_4616_;
goto v_reusejp_4621_;
}
else
{
lean_object* v_reuseFailAlloc_4623_; 
v_reuseFailAlloc_4623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4623_, 0, v___x_4620_);
v___x_4622_ = v_reuseFailAlloc_4623_;
goto v_reusejp_4621_;
}
v_reusejp_4621_:
{
return v___x_4622_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2___boxed(lean_object* v_fvarId_4625_, lean_object* v_e_4626_, lean_object* v_x_4627_){
_start:
{
lean_object* v_res_4628_; 
v_res_4628_ = l_Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2(v_fvarId_4625_, v_e_4626_, v_x_4627_);
lean_dec_ref(v_e_4626_);
return v_res_4628_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0(lean_object* v_f_4629_, lean_object* v_x_4630_){
_start:
{
lean_object* v___x_4631_; 
v___x_4631_ = lean_apply_1(v_f_4629_, v_x_4630_);
return v___x_4631_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg(lean_object* v_f_4632_, lean_object* v_as_4633_, lean_object* v_i_4634_, lean_object* v_acc_4635_){
_start:
{
lean_object* v___x_4636_; uint8_t v___x_4637_; 
v___x_4636_ = lean_array_get_size(v_as_4633_);
v___x_4637_ = lean_nat_dec_eq(v_i_4634_, v___x_4636_);
if (v___x_4637_ == 0)
{
lean_object* v___x_4638_; lean_object* v___x_4639_; lean_object* v___x_4640_; lean_object* v___x_4641_; lean_object* v___x_4642_; 
v___x_4638_ = lean_array_fget_borrowed(v_as_4633_, v_i_4634_);
lean_inc(v_f_4632_);
lean_inc(v___x_4638_);
v___x_4639_ = lean_apply_1(v_f_4632_, v___x_4638_);
v___x_4640_ = lean_unsigned_to_nat(1u);
v___x_4641_ = lean_nat_add(v_i_4634_, v___x_4640_);
lean_dec(v_i_4634_);
v___x_4642_ = lean_array_push(v_acc_4635_, v___x_4639_);
v_i_4634_ = v___x_4641_;
v_acc_4635_ = v___x_4642_;
goto _start;
}
else
{
lean_dec(v_i_4634_);
lean_dec(v_f_4632_);
return v_acc_4635_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg___boxed(lean_object* v_f_4644_, lean_object* v_as_4645_, lean_object* v_i_4646_, lean_object* v_acc_4647_){
_start:
{
lean_object* v_res_4648_; 
v_res_4648_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg(v_f_4644_, v_as_4645_, v_i_4646_, v_acc_4647_);
lean_dec_ref(v_as_4645_);
return v_res_4648_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_f_4649_, lean_object* v_as_4650_){
_start:
{
lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; 
v___x_4651_ = lean_unsigned_to_nat(0u);
v___x_4652_ = lean_array_get_size(v_as_4650_);
v___x_4653_ = lean_mk_empty_array_with_capacity(v___x_4652_);
v___x_4654_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg(v_f_4649_, v_as_4650_, v___x_4651_, v___x_4653_);
return v___x_4654_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg___boxed(lean_object* v_f_4655_, lean_object* v_as_4656_){
_start:
{
lean_object* v_res_4657_; 
v_res_4657_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg(v_f_4655_, v_as_4656_);
lean_dec_ref(v_as_4656_);
return v_res_4657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_f_4658_, size_t v_sz_4659_, size_t v_i_4660_, lean_object* v_bs_4661_){
_start:
{
uint8_t v___x_4662_; 
v___x_4662_ = lean_usize_dec_lt(v_i_4660_, v_sz_4659_);
if (v___x_4662_ == 0)
{
lean_dec(v_f_4658_);
return v_bs_4661_;
}
else
{
lean_object* v_v_4663_; lean_object* v___x_4664_; lean_object* v_bs_x27_4665_; lean_object* v___y_4667_; 
v_v_4663_ = lean_array_uget(v_bs_4661_, v_i_4660_);
v___x_4664_ = lean_unsigned_to_nat(0u);
v_bs_x27_4665_ = lean_array_uset(v_bs_4661_, v_i_4660_, v___x_4664_);
switch(lean_obj_tag(v_v_4663_))
{
case 0:
{
lean_object* v_key_4672_; lean_object* v_val_4673_; lean_object* v___x_4675_; uint8_t v_isShared_4676_; uint8_t v_isSharedCheck_4681_; 
v_key_4672_ = lean_ctor_get(v_v_4663_, 0);
v_val_4673_ = lean_ctor_get(v_v_4663_, 1);
v_isSharedCheck_4681_ = !lean_is_exclusive(v_v_4663_);
if (v_isSharedCheck_4681_ == 0)
{
v___x_4675_ = v_v_4663_;
v_isShared_4676_ = v_isSharedCheck_4681_;
goto v_resetjp_4674_;
}
else
{
lean_inc(v_val_4673_);
lean_inc(v_key_4672_);
lean_dec(v_v_4663_);
v___x_4675_ = lean_box(0);
v_isShared_4676_ = v_isSharedCheck_4681_;
goto v_resetjp_4674_;
}
v_resetjp_4674_:
{
lean_object* v___x_4677_; lean_object* v___x_4679_; 
lean_inc(v_f_4658_);
v___x_4677_ = lean_apply_1(v_f_4658_, v_val_4673_);
if (v_isShared_4676_ == 0)
{
lean_ctor_set(v___x_4675_, 1, v___x_4677_);
v___x_4679_ = v___x_4675_;
goto v_reusejp_4678_;
}
else
{
lean_object* v_reuseFailAlloc_4680_; 
v_reuseFailAlloc_4680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4680_, 0, v_key_4672_);
lean_ctor_set(v_reuseFailAlloc_4680_, 1, v___x_4677_);
v___x_4679_ = v_reuseFailAlloc_4680_;
goto v_reusejp_4678_;
}
v_reusejp_4678_:
{
v___y_4667_ = v___x_4679_;
goto v___jp_4666_;
}
}
}
case 1:
{
lean_object* v_node_4682_; lean_object* v___x_4684_; uint8_t v_isShared_4685_; uint8_t v_isSharedCheck_4690_; 
v_node_4682_ = lean_ctor_get(v_v_4663_, 0);
v_isSharedCheck_4690_ = !lean_is_exclusive(v_v_4663_);
if (v_isSharedCheck_4690_ == 0)
{
v___x_4684_ = v_v_4663_;
v_isShared_4685_ = v_isSharedCheck_4690_;
goto v_resetjp_4683_;
}
else
{
lean_inc(v_node_4682_);
lean_dec(v_v_4663_);
v___x_4684_ = lean_box(0);
v_isShared_4685_ = v_isSharedCheck_4690_;
goto v_resetjp_4683_;
}
v_resetjp_4683_:
{
lean_object* v___x_4686_; lean_object* v___x_4688_; 
lean_inc(v_f_4658_);
v___x_4686_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4658_, v_node_4682_);
if (v_isShared_4685_ == 0)
{
lean_ctor_set(v___x_4684_, 0, v___x_4686_);
v___x_4688_ = v___x_4684_;
goto v_reusejp_4687_;
}
else
{
lean_object* v_reuseFailAlloc_4689_; 
v_reuseFailAlloc_4689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4689_, 0, v___x_4686_);
v___x_4688_ = v_reuseFailAlloc_4689_;
goto v_reusejp_4687_;
}
v_reusejp_4687_:
{
v___y_4667_ = v___x_4688_;
goto v___jp_4666_;
}
}
}
case 2:
{
lean_object* v___x_4691_; 
v___x_4691_ = lean_box(2);
v___y_4667_ = v___x_4691_;
goto v___jp_4666_;
}
default: LEAN_UNREACHABLE();
}
v___jp_4666_:
{
size_t v___x_4668_; size_t v___x_4669_; lean_object* v___x_4670_; 
v___x_4668_ = ((size_t)1ULL);
v___x_4669_ = lean_usize_add(v_i_4660_, v___x_4668_);
v___x_4670_ = lean_array_uset(v_bs_x27_4665_, v_i_4660_, v___y_4667_);
v_i_4660_ = v___x_4669_;
v_bs_4661_ = v___x_4670_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(lean_object* v_f_4692_, lean_object* v_n_4693_){
_start:
{
if (lean_ptr_tag(v_n_4693_) == 0)
{
lean_object* v_es_4694_; lean_object* v___x_4696_; uint8_t v_isShared_4697_; uint8_t v_isSharedCheck_4704_; 
v_es_4694_ = lean_ctor_get(v_n_4693_, 0);
v_isSharedCheck_4704_ = !lean_is_exclusive(v_n_4693_);
if (v_isSharedCheck_4704_ == 0)
{
v___x_4696_ = v_n_4693_;
v_isShared_4697_ = v_isSharedCheck_4704_;
goto v_resetjp_4695_;
}
else
{
lean_inc(v_es_4694_);
lean_dec(v_n_4693_);
v___x_4696_ = lean_box(0);
v_isShared_4697_ = v_isSharedCheck_4704_;
goto v_resetjp_4695_;
}
v_resetjp_4695_:
{
size_t v_sz_4698_; size_t v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4702_; 
v_sz_4698_ = lean_array_size(v_es_4694_);
v___x_4699_ = ((size_t)0ULL);
v___x_4700_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4692_, v_sz_4698_, v___x_4699_, v_es_4694_);
if (v_isShared_4697_ == 0)
{
lean_ctor_set(v___x_4696_, 0, v___x_4700_);
v___x_4702_ = v___x_4696_;
goto v_reusejp_4701_;
}
else
{
lean_object* v_reuseFailAlloc_4703_; 
v_reuseFailAlloc_4703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4703_, 0, v___x_4700_);
v___x_4702_ = v_reuseFailAlloc_4703_;
goto v_reusejp_4701_;
}
v_reusejp_4701_:
{
return v___x_4702_;
}
}
}
else
{
lean_object* v_ks_4705_; lean_object* v_vs_4706_; lean_object* v___x_4708_; uint8_t v_isShared_4709_; uint8_t v_isSharedCheck_4714_; 
v_ks_4705_ = lean_ctor_get(v_n_4693_, 0);
v_vs_4706_ = lean_ctor_get(v_n_4693_, 1);
v_isSharedCheck_4714_ = !lean_is_exclusive(v_n_4693_);
if (v_isSharedCheck_4714_ == 0)
{
v___x_4708_ = v_n_4693_;
v_isShared_4709_ = v_isSharedCheck_4714_;
goto v_resetjp_4707_;
}
else
{
lean_inc(v_vs_4706_);
lean_inc(v_ks_4705_);
lean_dec(v_n_4693_);
v___x_4708_ = lean_box(0);
v_isShared_4709_ = v_isSharedCheck_4714_;
goto v_resetjp_4707_;
}
v_resetjp_4707_:
{
lean_object* v_val_4710_; lean_object* v___x_4712_; 
v_val_4710_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg(v_f_4692_, v_vs_4706_);
lean_dec_ref(v_vs_4706_);
if (v_isShared_4709_ == 0)
{
lean_ctor_set(v___x_4708_, 1, v_val_4710_);
v___x_4712_ = v___x_4708_;
goto v_reusejp_4711_;
}
else
{
lean_object* v_reuseFailAlloc_4713_; 
v_reuseFailAlloc_4713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4713_, 0, v_ks_4705_);
lean_ctor_set(v_reuseFailAlloc_4713_, 1, v_val_4710_);
v___x_4712_ = v_reuseFailAlloc_4713_;
goto v_reusejp_4711_;
}
v_reusejp_4711_:
{
return v___x_4712_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_f_4715_, lean_object* v_sz_4716_, lean_object* v_i_4717_, lean_object* v_bs_4718_){
_start:
{
size_t v_sz_boxed_4719_; size_t v_i_boxed_4720_; lean_object* v_res_4721_; 
v_sz_boxed_4719_ = lean_unbox_usize(v_sz_4716_);
lean_dec(v_sz_4716_);
v_i_boxed_4720_ = lean_unbox_usize(v_i_4717_);
lean_dec(v_i_4717_);
v_res_4721_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4715_, v_sz_boxed_4719_, v_i_boxed_4720_, v_bs_4718_);
return v_res_4721_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(lean_object* v_pm_4722_, lean_object* v_f_4723_){
_start:
{
lean_object* v___f_4724_; lean_object* v___x_4725_; 
v___f_4724_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4724_, 0, v_f_4723_);
v___x_4725_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v___f_4724_, v_pm_4722_);
return v___x_4725_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId(lean_object* v_fvarId_4730_, lean_object* v_e_4731_, lean_object* v_lctx_4732_){
_start:
{
lean_object* v_lctx_4733_; lean_object* v_fvarIdToDecl_4734_; lean_object* v_decls_4735_; lean_object* v_auxDeclToFullName_4736_; lean_object* v___x_4738_; uint8_t v_isShared_4739_; uint8_t v_isSharedCheck_4766_; 
v_lctx_4733_ = l_Lean_LocalContext_erase(v_lctx_4732_, v_fvarId_4730_);
v_fvarIdToDecl_4734_ = lean_ctor_get(v_lctx_4733_, 0);
v_decls_4735_ = lean_ctor_get(v_lctx_4733_, 1);
v_auxDeclToFullName_4736_ = lean_ctor_get(v_lctx_4733_, 2);
v_isSharedCheck_4766_ = !lean_is_exclusive(v_lctx_4733_);
if (v_isSharedCheck_4766_ == 0)
{
v___x_4738_ = v_lctx_4733_;
v_isShared_4739_ = v_isSharedCheck_4766_;
goto v_resetjp_4737_;
}
else
{
lean_inc(v_auxDeclToFullName_4736_);
lean_inc(v_decls_4735_);
lean_inc(v_fvarIdToDecl_4734_);
lean_dec(v_lctx_4733_);
v___x_4738_ = lean_box(0);
v_isShared_4739_ = v_isSharedCheck_4766_;
goto v_resetjp_4737_;
}
v_resetjp_4737_:
{
lean_object* v___f_4740_; lean_object* v___x_4741_; lean_object* v___y_4743_; uint8_t v___x_4762_; 
lean_inc_ref(v_e_4731_);
lean_inc(v_fvarId_4730_);
v___f_4740_ = lean_alloc_closure((void*)(l_Lean_LocalContext_replaceFVarId___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4740_, 0, v_fvarId_4730_);
lean_closure_set(v___f_4740_, 1, v_e_4731_);
v___x_4741_ = l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(v_fvarIdToDecl_4734_, v___f_4740_);
v___x_4762_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_decls_4735_);
if (v___x_4762_ == 0)
{
lean_object* v_root_4763_; lean_object* v___x_4764_; 
v_root_4763_ = lean_ctor_get(v_decls_4735_, 0);
lean_inc_ref(v_root_4763_);
lean_inc(v_fvarId_4730_);
v___x_4764_ = l_Lean_PersistentArray_mapMAux___at___00Lean_LocalContext_replaceFVarId_spec__2(v_fvarId_4730_, v_e_4731_, v_root_4763_);
v___y_4743_ = v___x_4764_;
goto v___jp_4742_;
}
else
{
lean_object* v___x_4765_; 
v___x_4765_ = ((lean_object*)(l_Lean_LocalContext_replaceFVarId___closed__1));
v___y_4743_ = v___x_4765_;
goto v___jp_4742_;
}
v___jp_4742_:
{
lean_object* v_tail_4744_; lean_object* v_size_4745_; size_t v_shift_4746_; lean_object* v_tailOff_4747_; lean_object* v___x_4749_; uint8_t v_isShared_4750_; uint8_t v_isSharedCheck_4760_; 
v_tail_4744_ = lean_ctor_get(v_decls_4735_, 1);
v_size_4745_ = lean_ctor_get(v_decls_4735_, 2);
v_shift_4746_ = lean_ctor_get_usize(v_decls_4735_, 4);
v_tailOff_4747_ = lean_ctor_get(v_decls_4735_, 3);
v_isSharedCheck_4760_ = !lean_is_exclusive(v_decls_4735_);
if (v_isSharedCheck_4760_ == 0)
{
lean_object* v_unused_4761_; 
v_unused_4761_ = lean_ctor_get(v_decls_4735_, 0);
lean_dec(v_unused_4761_);
v___x_4749_ = v_decls_4735_;
v_isShared_4750_ = v_isSharedCheck_4760_;
goto v_resetjp_4748_;
}
else
{
lean_inc(v_tailOff_4747_);
lean_inc(v_size_4745_);
lean_inc(v_tail_4744_);
lean_dec(v_decls_4735_);
v___x_4749_ = lean_box(0);
v_isShared_4750_ = v_isSharedCheck_4760_;
goto v_resetjp_4748_;
}
v_resetjp_4748_:
{
size_t v_sz_4751_; size_t v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4755_; 
v_sz_4751_ = lean_array_size(v_tail_4744_);
v___x_4752_ = ((size_t)0ULL);
v___x_4753_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_replaceFVarId_spec__1(v_fvarId_4730_, v_e_4731_, v_sz_4751_, v___x_4752_, v_tail_4744_);
lean_dec_ref(v_e_4731_);
if (v_isShared_4750_ == 0)
{
lean_ctor_set(v___x_4749_, 1, v___x_4753_);
lean_ctor_set(v___x_4749_, 0, v___y_4743_);
v___x_4755_ = v___x_4749_;
goto v_reusejp_4754_;
}
else
{
lean_object* v_reuseFailAlloc_4759_; 
v_reuseFailAlloc_4759_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_4759_, 0, v___y_4743_);
lean_ctor_set(v_reuseFailAlloc_4759_, 1, v___x_4753_);
lean_ctor_set(v_reuseFailAlloc_4759_, 2, v_size_4745_);
lean_ctor_set(v_reuseFailAlloc_4759_, 3, v_tailOff_4747_);
lean_ctor_set_usize(v_reuseFailAlloc_4759_, 4, v_shift_4746_);
v___x_4755_ = v_reuseFailAlloc_4759_;
goto v_reusejp_4754_;
}
v_reusejp_4754_:
{
lean_object* v___x_4757_; 
if (v_isShared_4739_ == 0)
{
lean_ctor_set(v___x_4738_, 1, v___x_4755_);
lean_ctor_set(v___x_4738_, 0, v___x_4741_);
v___x_4757_ = v___x_4738_;
goto v_reusejp_4756_;
}
else
{
lean_object* v_reuseFailAlloc_4758_; 
v_reuseFailAlloc_4758_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4758_, 0, v___x_4741_);
lean_ctor_set(v_reuseFailAlloc_4758_, 1, v___x_4755_);
lean_ctor_set(v_reuseFailAlloc_4758_, 2, v_auxDeclToFullName_4736_);
v___x_4757_ = v_reuseFailAlloc_4758_;
goto v_reusejp_4756_;
}
v_reusejp_4756_:
{
return v___x_4757_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0(lean_object* v_00_u03b2_4767_, lean_object* v_00_u03c3_4768_, lean_object* v_pm_4769_, lean_object* v_f_4770_){
_start:
{
lean_object* v___x_4771_; 
v___x_4771_ = l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(v_pm_4769_, v_f_4770_);
return v___x_4771_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0___redArg(lean_object* v_pm_4772_, lean_object* v_f_4773_){
_start:
{
lean_object* v___x_4774_; 
v___x_4774_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4773_, v_pm_4772_);
return v___x_4774_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0(lean_object* v_00_u03b2_4775_, lean_object* v_00_u03c3_4776_, lean_object* v_pm_4777_, lean_object* v_f_4778_){
_start:
{
lean_object* v___x_4779_; 
v___x_4779_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4778_, v_pm_4777_);
return v___x_4779_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4780_, lean_object* v_00_u03b2_4781_, lean_object* v_00_u03c3_4782_, lean_object* v_f_4783_, lean_object* v_n_4784_){
_start:
{
lean_object* v___x_4785_; 
v___x_4785_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4783_, v_n_4784_);
return v___x_4785_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_4786_, lean_object* v_00_u03b2_4787_, lean_object* v_00_u03c3_4788_, lean_object* v_f_4789_, size_t v_sz_4790_, size_t v_i_4791_, lean_object* v_bs_4792_){
_start:
{
lean_object* v___x_4793_; 
v___x_4793_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4789_, v_sz_4790_, v_i_4791_, v_bs_4792_);
return v___x_4793_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_4794_, lean_object* v_00_u03b2_4795_, lean_object* v_00_u03c3_4796_, lean_object* v_f_4797_, lean_object* v_sz_4798_, lean_object* v_i_4799_, lean_object* v_bs_4800_){
_start:
{
size_t v_sz_boxed_4801_; size_t v_i_boxed_4802_; lean_object* v_res_4803_; 
v_sz_boxed_4801_ = lean_unbox_usize(v_sz_4798_);
lean_dec(v_sz_4798_);
v_i_boxed_4802_ = lean_unbox_usize(v_i_4799_);
lean_dec(v_i_4799_);
v_res_4803_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(v_00_u03b1_4794_, v_00_u03b2_4795_, v_00_u03c3_4796_, v_f_4797_, v_sz_boxed_4801_, v_i_boxed_4802_, v_bs_4800_);
return v_res_4803_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b1_4804_, lean_object* v_00_u03b2_4805_, lean_object* v_f_4806_, lean_object* v_as_4807_){
_start:
{
lean_object* v___x_4808_; 
v___x_4808_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___redArg(v_f_4806_, v_as_4807_);
return v___x_4808_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v_00_u03b1_4809_, lean_object* v_00_u03b2_4810_, lean_object* v_f_4811_, lean_object* v_as_4812_){
_start:
{
lean_object* v_res_4813_; 
v_res_4813_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5(v_00_u03b1_4809_, v_00_u03b2_4810_, v_f_4811_, v_as_4812_);
lean_dec_ref(v_as_4812_);
return v_res_4813_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9(lean_object* v_00_u03b1_4814_, lean_object* v_00_u03b2_4815_, lean_object* v_f_4816_, lean_object* v_as_4817_, lean_object* v_i_4818_, lean_object* v_acc_4819_, lean_object* v_hle_4820_){
_start:
{
lean_object* v___x_4821_; 
v___x_4821_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___redArg(v_f_4816_, v_as_4817_, v_i_4818_, v_acc_4819_);
return v___x_4821_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9___boxed(lean_object* v_00_u03b1_4822_, lean_object* v_00_u03b2_4823_, lean_object* v_f_4824_, lean_object* v_as_4825_, lean_object* v_i_4826_, lean_object* v_acc_4827_, lean_object* v_hle_4828_){
_start:
{
lean_object* v_res_4829_; 
v_res_4829_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__5_spec__9(v_00_u03b1_4822_, v_00_u03b2_4823_, v_f_4824_, v_as_4825_, v_i_4826_, v_acc_4827_, v_hle_4828_);
lean_dec_ref(v_as_4825_);
return v_res_4829_;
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
