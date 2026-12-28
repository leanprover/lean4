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
lean_object* l_Lean_PersistentArray_anyM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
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
lean_object* l_Lean_PersistentArray_set___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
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
uint8_t l_Lean_getSanitizeNames(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
default: 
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
default: 
{
uint64_t v___x_144_; 
v___x_144_ = 2ULL;
return v___x_144_;
}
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
default: 
{
lean_object* v___x_722_; 
v___x_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_722_, 0, v_x_676_);
lean_ctor_set(v___x_722_, 1, v_x_677_);
v___y_692_ = v___x_722_;
goto v___jp_691_;
}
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_971_, lean_object* v_vals_972_, lean_object* v_i_973_, lean_object* v_k_974_){
_start:
{
lean_object* v___x_975_; uint8_t v___x_976_; 
v___x_975_ = lean_array_get_size(v_keys_971_);
v___x_976_ = lean_nat_dec_lt(v_i_973_, v___x_975_);
if (v___x_976_ == 0)
{
lean_object* v___x_977_; 
lean_dec(v_i_973_);
v___x_977_ = lean_box(0);
return v___x_977_;
}
else
{
lean_object* v_k_x27_978_; uint8_t v___x_979_; 
v_k_x27_978_ = lean_array_fget_borrowed(v_keys_971_, v_i_973_);
v___x_979_ = l_Lean_instBEqFVarId_beq(v_k_974_, v_k_x27_978_);
if (v___x_979_ == 0)
{
lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_980_ = lean_unsigned_to_nat(1u);
v___x_981_ = lean_nat_add(v_i_973_, v___x_980_);
lean_dec(v_i_973_);
v_i_973_ = v___x_981_;
goto _start;
}
else
{
lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_983_ = lean_array_fget_borrowed(v_vals_972_, v_i_973_);
lean_dec(v_i_973_);
lean_inc(v___x_983_);
v___x_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_984_, 0, v___x_983_);
return v___x_984_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_985_, lean_object* v_vals_986_, lean_object* v_i_987_, lean_object* v_k_988_){
_start:
{
lean_object* v_res_989_; 
v_res_989_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_985_, v_vals_986_, v_i_987_, v_k_988_);
lean_dec(v_k_988_);
lean_dec_ref(v_vals_986_);
lean_dec_ref(v_keys_985_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_990_, size_t v_x_991_, lean_object* v_x_992_){
_start:
{
if (lean_ptr_tag(v_x_990_) == 0)
{
lean_object* v_es_993_; lean_object* v___x_994_; size_t v___x_995_; size_t v___x_996_; lean_object* v_j_997_; lean_object* v___x_998_; 
v_es_993_ = lean_ctor_get(v_x_990_, 0);
v___x_994_ = lean_box(2);
v___x_995_ = ((size_t)31ULL);
v___x_996_ = lean_usize_land(v_x_991_, v___x_995_);
v_j_997_ = lean_usize_to_nat(v___x_996_);
v___x_998_ = lean_array_get_borrowed(v___x_994_, v_es_993_, v_j_997_);
lean_dec(v_j_997_);
switch(lean_obj_tag(v___x_998_))
{
case 0:
{
lean_object* v_key_999_; lean_object* v_val_1000_; uint8_t v___x_1001_; 
v_key_999_ = lean_ctor_get(v___x_998_, 0);
v_val_1000_ = lean_ctor_get(v___x_998_, 1);
v___x_1001_ = l_Lean_instBEqFVarId_beq(v_x_992_, v_key_999_);
if (v___x_1001_ == 0)
{
lean_object* v___x_1002_; 
v___x_1002_ = lean_box(0);
return v___x_1002_;
}
else
{
lean_object* v___x_1003_; 
lean_inc(v_val_1000_);
v___x_1003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1003_, 0, v_val_1000_);
return v___x_1003_;
}
}
case 1:
{
lean_object* v_node_1004_; size_t v___x_1005_; size_t v___x_1006_; 
v_node_1004_ = lean_ctor_get(v___x_998_, 0);
v___x_1005_ = ((size_t)5ULL);
v___x_1006_ = lean_usize_shift_right(v_x_991_, v___x_1005_);
v_x_990_ = v_node_1004_;
v_x_991_ = v___x_1006_;
goto _start;
}
default: 
{
lean_object* v___x_1008_; 
v___x_1008_ = lean_box(0);
return v___x_1008_;
}
}
}
else
{
lean_object* v_ks_1009_; lean_object* v_vs_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v_ks_1009_ = lean_ctor_get(v_x_990_, 0);
v_vs_1010_ = lean_ctor_get(v_x_990_, 1);
v___x_1011_ = lean_unsigned_to_nat(0u);
v___x_1012_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1009_, v_vs_1010_, v___x_1011_, v_x_992_);
return v___x_1012_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1013_, lean_object* v_x_1014_, lean_object* v_x_1015_){
_start:
{
size_t v_x_135__boxed_1016_; lean_object* v_res_1017_; 
v_x_135__boxed_1016_ = lean_unbox_usize(v_x_1014_);
lean_dec(v_x_1014_);
v_res_1017_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1013_, v_x_135__boxed_1016_, v_x_1015_);
lean_dec(v_x_1015_);
lean_dec_ref(v_x_1013_);
return v_res_1017_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(lean_object* v_x_1018_, lean_object* v_x_1019_){
_start:
{
uint64_t v___x_1020_; size_t v___x_1021_; lean_object* v___x_1022_; 
v___x_1020_ = l_Lean_instHashableFVarId_hash(v_x_1019_);
v___x_1021_ = lean_uint64_to_usize(v___x_1020_);
v___x_1022_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1018_, v___x_1021_, v_x_1019_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg___boxed(lean_object* v_x_1023_, lean_object* v_x_1024_){
_start:
{
lean_object* v_res_1025_; 
v_res_1025_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_x_1023_, v_x_1024_);
lean_dec(v_x_1024_);
lean_dec_ref(v_x_1023_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_find(lean_object* v_lctx_1026_, lean_object* v_fvarId_1027_){
_start:
{
lean_object* v_fvarIdToDecl_1028_; lean_object* v___x_1029_; 
v_fvarIdToDecl_1028_ = lean_ctor_get(v_lctx_1026_, 0);
v___x_1029_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_1028_, v_fvarId_1027_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_find_x3f___boxed(lean_object* v_lctx_1030_, lean_object* v_fvarId_1031_){
_start:
{
lean_object* v_res_1032_; 
v_res_1032_ = lean_local_ctx_find(v_lctx_1030_, v_fvarId_1031_);
lean_dec(v_fvarId_1031_);
lean_dec_ref(v_lctx_1030_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0(lean_object* v_00_u03b2_1033_, lean_object* v_x_1034_, lean_object* v_x_1035_){
_start:
{
lean_object* v___x_1036_; 
v___x_1036_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_x_1034_, v_x_1035_);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_1037_, lean_object* v_x_1038_, lean_object* v_x_1039_){
_start:
{
lean_object* v_res_1040_; 
v_res_1040_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0(v_00_u03b2_1037_, v_x_1038_, v_x_1039_);
lean_dec(v_x_1039_);
lean_dec_ref(v_x_1038_);
return v_res_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1041_, lean_object* v_x_1042_, size_t v_x_1043_, lean_object* v_x_1044_){
_start:
{
lean_object* v___x_1045_; 
v___x_1045_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1042_, v_x_1043_, v_x_1044_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1046_, lean_object* v_x_1047_, lean_object* v_x_1048_, lean_object* v_x_1049_){
_start:
{
size_t v_x_204__boxed_1050_; lean_object* v_res_1051_; 
v_x_204__boxed_1050_ = lean_unbox_usize(v_x_1048_);
lean_dec(v_x_1048_);
v_res_1051_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0(v_00_u03b2_1046_, v_x_1047_, v_x_204__boxed_1050_, v_x_1049_);
lean_dec(v_x_1049_);
lean_dec_ref(v_x_1047_);
return v_res_1051_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1052_, lean_object* v_keys_1053_, lean_object* v_vals_1054_, lean_object* v_heq_1055_, lean_object* v_i_1056_, lean_object* v_k_1057_){
_start:
{
lean_object* v___x_1058_; 
v___x_1058_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1053_, v_vals_1054_, v_i_1056_, v_k_1057_);
return v___x_1058_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1059_, lean_object* v_keys_1060_, lean_object* v_vals_1061_, lean_object* v_heq_1062_, lean_object* v_i_1063_, lean_object* v_k_1064_){
_start:
{
lean_object* v_res_1065_; 
v_res_1065_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1059_, v_keys_1060_, v_vals_1061_, v_heq_1062_, v_i_1063_, v_k_1064_);
lean_dec(v_k_1064_);
lean_dec_ref(v_vals_1061_);
lean_dec_ref(v_keys_1060_);
return v_res_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFVar_x3f(lean_object* v_lctx_1066_, lean_object* v_e_1067_){
_start:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1068_ = l_Lean_Expr_fvarId_x21(v_e_1067_);
v___x_1069_ = lean_local_ctx_find(v_lctx_1066_, v___x_1068_);
lean_dec(v___x_1068_);
return v___x_1069_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFVar_x3f___boxed(lean_object* v_lctx_1070_, lean_object* v_e_1071_){
_start:
{
lean_object* v_res_1072_; 
v_res_1072_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_1070_, v_e_1071_);
lean_dec_ref(v_e_1071_);
lean_dec_ref(v_lctx_1070_);
return v_res_1072_;
}
}
static lean_object* _init_l_Lean_LocalContext_get_x21___closed__2(void){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1075_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__1));
v___x_1076_ = lean_unsigned_to_nat(14u);
v___x_1077_ = lean_unsigned_to_nat(357u);
v___x_1078_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__0));
v___x_1079_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_1080_ = l_mkPanicMessageWithDecl(v___x_1079_, v___x_1078_, v___x_1077_, v___x_1076_, v___x_1075_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_get_x21(lean_object* v_lctx_1081_, lean_object* v_fvarId_1082_){
_start:
{
lean_object* v___x_1083_; 
v___x_1083_ = lean_local_ctx_find(v_lctx_1081_, v_fvarId_1082_);
if (!lean_is_scalar(v___x_1083_))
{
lean_object* v_val_1086_; 
v_val_1086_ = lean_ctor_get(v___x_1083_, 0);
lean_inc(v_val_1086_);
lean_dec_ref_known(v___x_1083_, 1);
return v_val_1086_;
}
else
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = lean_obj_once(&l_Lean_LocalContext_get_x21___closed__2, &l_Lean_LocalContext_get_x21___closed__2_once, _init_l_Lean_LocalContext_get_x21___closed__2);
v___x_1085_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_1084_);
return v___x_1085_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_get_x21___boxed(lean_object* v_lctx_1087_, lean_object* v_fvarId_1088_){
_start:
{
lean_object* v_res_1089_; 
v_res_1089_ = l_Lean_LocalContext_get_x21(v_lctx_1087_, v_fvarId_1088_);
lean_dec(v_fvarId_1088_);
lean_dec_ref(v_lctx_1087_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVar_x21(lean_object* v_lctx_1090_, lean_object* v_e_1091_){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1092_ = l_Lean_Expr_fvarId_x21(v_e_1091_);
v___x_1093_ = l_Lean_LocalContext_get_x21(v_lctx_1090_, v___x_1092_);
lean_dec(v___x_1092_);
return v___x_1093_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVar_x21___boxed(lean_object* v_lctx_1094_, lean_object* v_e_1095_){
_start:
{
lean_object* v_res_1096_; 
v_res_1096_ = l_Lean_LocalContext_getFVar_x21(v_lctx_1094_, v_e_1095_);
lean_dec_ref(v_e_1095_);
lean_dec_ref(v_lctx_1094_);
return v_res_1096_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1097_, lean_object* v_i_1098_, lean_object* v_k_1099_){
_start:
{
lean_object* v___x_1100_; uint8_t v___x_1101_; 
v___x_1100_ = lean_array_get_size(v_keys_1097_);
v___x_1101_ = lean_nat_dec_lt(v_i_1098_, v___x_1100_);
if (v___x_1101_ == 0)
{
lean_dec(v_i_1098_);
return v___x_1101_;
}
else
{
lean_object* v_k_x27_1102_; uint8_t v___x_1103_; 
v_k_x27_1102_ = lean_array_fget_borrowed(v_keys_1097_, v_i_1098_);
v___x_1103_ = l_Lean_instBEqFVarId_beq(v_k_1099_, v_k_x27_1102_);
if (v___x_1103_ == 0)
{
lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1104_ = lean_unsigned_to_nat(1u);
v___x_1105_ = lean_nat_add(v_i_1098_, v___x_1104_);
lean_dec(v_i_1098_);
v_i_1098_ = v___x_1105_;
goto _start;
}
else
{
lean_dec(v_i_1098_);
return v___x_1101_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1107_, lean_object* v_i_1108_, lean_object* v_k_1109_){
_start:
{
uint8_t v_res_1110_; lean_object* v_r_1111_; 
v_res_1110_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_keys_1107_, v_i_1108_, v_k_1109_);
lean_dec(v_k_1109_);
lean_dec_ref(v_keys_1107_);
v_r_1111_ = lean_box(v_res_1110_);
return v_r_1111_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(lean_object* v_x_1112_, size_t v_x_1113_, lean_object* v_x_1114_){
_start:
{
if (lean_ptr_tag(v_x_1112_) == 0)
{
lean_object* v_es_1115_; lean_object* v___x_1116_; size_t v___x_1117_; size_t v___x_1118_; lean_object* v_j_1119_; lean_object* v___x_1120_; 
v_es_1115_ = lean_ctor_get(v_x_1112_, 0);
v___x_1116_ = lean_box(2);
v___x_1117_ = ((size_t)31ULL);
v___x_1118_ = lean_usize_land(v_x_1113_, v___x_1117_);
v_j_1119_ = lean_usize_to_nat(v___x_1118_);
v___x_1120_ = lean_array_get_borrowed(v___x_1116_, v_es_1115_, v_j_1119_);
lean_dec(v_j_1119_);
switch(lean_obj_tag(v___x_1120_))
{
case 0:
{
lean_object* v_key_1121_; uint8_t v___x_1122_; 
v_key_1121_ = lean_ctor_get(v___x_1120_, 0);
v___x_1122_ = l_Lean_instBEqFVarId_beq(v_x_1114_, v_key_1121_);
return v___x_1122_;
}
case 1:
{
lean_object* v_node_1123_; size_t v___x_1124_; size_t v___x_1125_; 
v_node_1123_ = lean_ctor_get(v___x_1120_, 0);
v___x_1124_ = ((size_t)5ULL);
v___x_1125_ = lean_usize_shift_right(v_x_1113_, v___x_1124_);
v_x_1112_ = v_node_1123_;
v_x_1113_ = v___x_1125_;
goto _start;
}
default: 
{
uint8_t v___x_1127_; 
v___x_1127_ = 0;
return v___x_1127_;
}
}
}
else
{
lean_object* v_ks_1128_; lean_object* v___x_1129_; uint8_t v___x_1130_; 
v_ks_1128_ = lean_ctor_get(v_x_1112_, 0);
v___x_1129_ = lean_unsigned_to_nat(0u);
v___x_1130_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_ks_1128_, v___x_1129_, v_x_1114_);
return v___x_1130_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg___boxed(lean_object* v_x_1131_, lean_object* v_x_1132_, lean_object* v_x_1133_){
_start:
{
size_t v_x_119__boxed_1134_; uint8_t v_res_1135_; lean_object* v_r_1136_; 
v_x_119__boxed_1134_ = lean_unbox_usize(v_x_1132_);
lean_dec(v_x_1132_);
v_res_1135_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1131_, v_x_119__boxed_1134_, v_x_1133_);
lean_dec(v_x_1133_);
lean_dec_ref(v_x_1131_);
v_r_1136_ = lean_box(v_res_1135_);
return v_r_1136_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(lean_object* v_x_1137_, lean_object* v_x_1138_){
_start:
{
uint64_t v___x_1139_; size_t v___x_1140_; uint8_t v___x_1141_; 
v___x_1139_ = l_Lean_instHashableFVarId_hash(v_x_1138_);
v___x_1140_ = lean_uint64_to_usize(v___x_1139_);
v___x_1141_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1137_, v___x_1140_, v_x_1138_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg___boxed(lean_object* v_x_1142_, lean_object* v_x_1143_){
_start:
{
uint8_t v_res_1144_; lean_object* v_r_1145_; 
v_res_1144_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_x_1142_, v_x_1143_);
lean_dec(v_x_1143_);
lean_dec_ref(v_x_1142_);
v_r_1145_ = lean_box(v_res_1144_);
return v_r_1145_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_contains(lean_object* v_lctx_1146_, lean_object* v_fvarId_1147_){
_start:
{
lean_object* v_fvarIdToDecl_1148_; uint8_t v___x_1149_; 
v_fvarIdToDecl_1148_ = lean_ctor_get(v_lctx_1146_, 0);
v___x_1149_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_fvarIdToDecl_1148_, v_fvarId_1147_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_contains___boxed(lean_object* v_lctx_1150_, lean_object* v_fvarId_1151_){
_start:
{
uint8_t v_res_1152_; lean_object* v_r_1153_; 
v_res_1152_ = l_Lean_LocalContext_contains(v_lctx_1150_, v_fvarId_1151_);
lean_dec(v_fvarId_1151_);
lean_dec_ref(v_lctx_1150_);
v_r_1153_ = lean_box(v_res_1152_);
return v_r_1153_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0(lean_object* v_00_u03b2_1154_, lean_object* v_x_1155_, lean_object* v_x_1156_){
_start:
{
uint8_t v___x_1157_; 
v___x_1157_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_x_1155_, v_x_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___boxed(lean_object* v_00_u03b2_1158_, lean_object* v_x_1159_, lean_object* v_x_1160_){
_start:
{
uint8_t v_res_1161_; lean_object* v_r_1162_; 
v_res_1161_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0(v_00_u03b2_1158_, v_x_1159_, v_x_1160_);
lean_dec(v_x_1160_);
lean_dec_ref(v_x_1159_);
v_r_1162_ = lean_box(v_res_1161_);
return v_r_1162_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0(lean_object* v_00_u03b2_1163_, lean_object* v_x_1164_, size_t v_x_1165_, lean_object* v_x_1166_){
_start:
{
uint8_t v___x_1167_; 
v___x_1167_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1164_, v_x_1165_, v_x_1166_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1168_, lean_object* v_x_1169_, lean_object* v_x_1170_, lean_object* v_x_1171_){
_start:
{
size_t v_x_182__boxed_1172_; uint8_t v_res_1173_; lean_object* v_r_1174_; 
v_x_182__boxed_1172_ = lean_unbox_usize(v_x_1170_);
lean_dec(v_x_1170_);
v_res_1173_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0(v_00_u03b2_1168_, v_x_1169_, v_x_182__boxed_1172_, v_x_1171_);
lean_dec(v_x_1171_);
lean_dec_ref(v_x_1169_);
v_r_1174_ = lean_box(v_res_1173_);
return v_r_1174_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1175_, lean_object* v_keys_1176_, lean_object* v_vals_1177_, lean_object* v_heq_1178_, lean_object* v_i_1179_, lean_object* v_k_1180_){
_start:
{
uint8_t v___x_1181_; 
v___x_1181_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_keys_1176_, v_i_1179_, v_k_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1182_, lean_object* v_keys_1183_, lean_object* v_vals_1184_, lean_object* v_heq_1185_, lean_object* v_i_1186_, lean_object* v_k_1187_){
_start:
{
uint8_t v_res_1188_; lean_object* v_r_1189_; 
v_res_1188_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1(v_00_u03b2_1182_, v_keys_1183_, v_vals_1184_, v_heq_1185_, v_i_1186_, v_k_1187_);
lean_dec(v_k_1187_);
lean_dec_ref(v_vals_1184_);
lean_dec_ref(v_keys_1183_);
v_r_1189_ = lean_box(v_res_1188_);
return v_r_1189_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_containsFVar(lean_object* v_lctx_1190_, lean_object* v_e_1191_){
_start:
{
lean_object* v___x_1192_; uint8_t v___x_1193_; 
v___x_1192_ = l_Lean_Expr_fvarId_x21(v_e_1191_);
v___x_1193_ = l_Lean_LocalContext_contains(v_lctx_1190_, v___x_1192_);
lean_dec(v___x_1192_);
return v___x_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_containsFVar___boxed(lean_object* v_lctx_1194_, lean_object* v_e_1195_){
_start:
{
uint8_t v_res_1196_; lean_object* v_r_1197_; 
v_res_1196_ = l_Lean_LocalContext_containsFVar(v_lctx_1194_, v_e_1195_);
lean_dec_ref(v_e_1195_);
lean_dec_ref(v_lctx_1194_);
v_r_1197_ = lean_box(v_res_1196_);
return v_r_1197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(lean_object* v_as_1198_, size_t v_i_1199_, size_t v_stop_1200_, lean_object* v_b_1201_){
_start:
{
lean_object* v___y_1203_; uint8_t v___x_1207_; 
v___x_1207_ = lean_usize_dec_eq(v_i_1199_, v_stop_1200_);
if (v___x_1207_ == 0)
{
lean_object* v___x_1208_; 
v___x_1208_ = lean_array_uget_borrowed(v_as_1198_, v_i_1199_);
if (!lean_is_scalar(v___x_1208_))
{
lean_object* v_val_1209_; lean_object* v_fvarId_1210_; lean_object* v___x_1211_; 
v_val_1209_ = lean_ctor_get(v___x_1208_, 0);
v_fvarId_1210_ = lean_ctor_get(v_val_1209_, 1);
lean_inc(v_fvarId_1210_);
v___x_1211_ = lean_array_push(v_b_1201_, v_fvarId_1210_);
v___y_1203_ = v___x_1211_;
goto v___jp_1202_;
}
else
{
v___y_1203_ = v_b_1201_;
goto v___jp_1202_;
}
}
else
{
return v_b_1201_;
}
v___jp_1202_:
{
size_t v___x_1204_; size_t v___x_1205_; 
v___x_1204_ = ((size_t)1ULL);
v___x_1205_ = lean_usize_add(v_i_1199_, v___x_1204_);
v_i_1199_ = v___x_1205_;
v_b_1201_ = v___y_1203_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1___boxed(lean_object* v_as_1212_, lean_object* v_i_1213_, lean_object* v_stop_1214_, lean_object* v_b_1215_){
_start:
{
size_t v_i_boxed_1216_; size_t v_stop_boxed_1217_; lean_object* v_res_1218_; 
v_i_boxed_1216_ = lean_unbox_usize(v_i_1213_);
lean_dec(v_i_1213_);
v_stop_boxed_1217_ = lean_unbox_usize(v_stop_1214_);
lean_dec(v_stop_1214_);
v_res_1218_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_as_1212_, v_i_boxed_1216_, v_stop_boxed_1217_, v_b_1215_);
lean_dec_ref(v_as_1212_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(lean_object* v_x_1219_, lean_object* v_x_1220_){
_start:
{
if (lean_ptr_tag(v_x_1219_) == 0)
{
lean_object* v_cs_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; uint8_t v___x_1224_; 
v_cs_1221_ = lean_ctor_get(v_x_1219_, 0);
v___x_1222_ = lean_unsigned_to_nat(0u);
v___x_1223_ = lean_array_get_size(v_cs_1221_);
v___x_1224_ = lean_nat_dec_lt(v___x_1222_, v___x_1223_);
if (v___x_1224_ == 0)
{
return v_x_1220_;
}
else
{
size_t v___x_1225_; size_t v___x_1226_; lean_object* v___x_1227_; 
v___x_1225_ = ((size_t)0ULL);
v___x_1226_ = lean_usize_of_nat(v___x_1223_);
v___x_1227_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_cs_1221_, v___x_1225_, v___x_1226_, v_x_1220_);
return v___x_1227_;
}
}
else
{
lean_object* v_vs_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; uint8_t v___x_1231_; 
v_vs_1228_ = lean_ctor_get(v_x_1219_, 0);
v___x_1229_ = lean_unsigned_to_nat(0u);
v___x_1230_ = lean_array_get_size(v_vs_1228_);
v___x_1231_ = lean_nat_dec_lt(v___x_1229_, v___x_1230_);
if (v___x_1231_ == 0)
{
return v_x_1220_;
}
else
{
size_t v___x_1232_; size_t v___x_1233_; lean_object* v___x_1234_; 
v___x_1232_ = ((size_t)0ULL);
v___x_1233_ = lean_usize_of_nat(v___x_1230_);
v___x_1234_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_vs_1228_, v___x_1232_, v___x_1233_, v_x_1220_);
return v___x_1234_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(lean_object* v_as_1235_, size_t v_i_1236_, size_t v_stop_1237_, lean_object* v_b_1238_){
_start:
{
uint8_t v___x_1239_; 
v___x_1239_ = lean_usize_dec_eq(v_i_1236_, v_stop_1237_);
if (v___x_1239_ == 0)
{
lean_object* v___x_1240_; lean_object* v___x_1241_; size_t v___x_1242_; size_t v___x_1243_; 
v___x_1240_ = lean_array_uget_borrowed(v_as_1235_, v_i_1236_);
v___x_1241_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v___x_1240_, v_b_1238_);
v___x_1242_ = ((size_t)1ULL);
v___x_1243_ = lean_usize_add(v_i_1236_, v___x_1242_);
v_i_1236_ = v___x_1243_;
v_b_1238_ = v___x_1241_;
goto _start;
}
else
{
return v_b_1238_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1___boxed(lean_object* v_as_1245_, lean_object* v_i_1246_, lean_object* v_stop_1247_, lean_object* v_b_1248_){
_start:
{
size_t v_i_boxed_1249_; size_t v_stop_boxed_1250_; lean_object* v_res_1251_; 
v_i_boxed_1249_ = lean_unbox_usize(v_i_1246_);
lean_dec(v_i_1246_);
v_stop_boxed_1250_ = lean_unbox_usize(v_stop_1247_);
lean_dec(v_stop_1247_);
v_res_1251_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_as_1245_, v_i_boxed_1249_, v_stop_boxed_1250_, v_b_1248_);
lean_dec_ref(v_as_1245_);
return v_res_1251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2___boxed(lean_object* v_x_1252_, lean_object* v_x_1253_){
_start:
{
lean_object* v_res_1254_; 
v_res_1254_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v_x_1252_, v_x_1253_);
lean_dec_ref(v_x_1252_);
return v_res_1254_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1255_; 
v___x_1255_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(lean_object* v_x_1256_, size_t v_x_1257_, size_t v_x_1258_, lean_object* v_x_1259_){
_start:
{
if (lean_ptr_tag(v_x_1256_) == 0)
{
lean_object* v_cs_1260_; lean_object* v___x_1261_; size_t v___x_1262_; lean_object* v_j_1263_; lean_object* v___x_1264_; size_t v___x_1265_; size_t v___x_1266_; size_t v___x_1267_; size_t v___x_1268_; size_t v___x_1269_; size_t v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; uint8_t v___x_1275_; 
v_cs_1260_ = lean_ctor_get(v_x_1256_, 0);
v___x_1261_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_1262_ = lean_usize_shift_right(v_x_1257_, v_x_1258_);
v_j_1263_ = lean_usize_to_nat(v___x_1262_);
v___x_1264_ = lean_array_get_borrowed(v___x_1261_, v_cs_1260_, v_j_1263_);
v___x_1265_ = ((size_t)1ULL);
v___x_1266_ = lean_usize_shift_left(v___x_1265_, v_x_1258_);
v___x_1267_ = lean_usize_sub(v___x_1266_, v___x_1265_);
v___x_1268_ = lean_usize_land(v_x_1257_, v___x_1267_);
v___x_1269_ = ((size_t)5ULL);
v___x_1270_ = lean_usize_sub(v_x_1258_, v___x_1269_);
v___x_1271_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v___x_1264_, v___x_1268_, v___x_1270_, v_x_1259_);
v___x_1272_ = lean_unsigned_to_nat(1u);
v___x_1273_ = lean_nat_add(v_j_1263_, v___x_1272_);
lean_dec(v_j_1263_);
v___x_1274_ = lean_array_get_size(v_cs_1260_);
v___x_1275_ = lean_nat_dec_lt(v___x_1273_, v___x_1274_);
if (v___x_1275_ == 0)
{
lean_dec(v___x_1273_);
return v___x_1271_;
}
else
{
size_t v___x_1276_; size_t v___x_1277_; lean_object* v___x_1278_; 
v___x_1276_ = lean_usize_of_nat(v___x_1273_);
lean_dec(v___x_1273_);
v___x_1277_ = lean_usize_of_nat(v___x_1274_);
v___x_1278_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_cs_1260_, v___x_1276_, v___x_1277_, v___x_1271_);
return v___x_1278_;
}
}
else
{
lean_object* v_vs_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; uint8_t v___x_1282_; 
v_vs_1279_ = lean_ctor_get(v_x_1256_, 0);
v___x_1280_ = lean_usize_to_nat(v_x_1257_);
v___x_1281_ = lean_array_get_size(v_vs_1279_);
v___x_1282_ = lean_nat_dec_lt(v___x_1280_, v___x_1281_);
if (v___x_1282_ == 0)
{
lean_dec(v___x_1280_);
return v_x_1259_;
}
else
{
size_t v___x_1283_; size_t v___x_1284_; lean_object* v___x_1285_; 
v___x_1283_ = lean_usize_of_nat(v___x_1280_);
lean_dec(v___x_1280_);
v___x_1284_ = lean_usize_of_nat(v___x_1281_);
v___x_1285_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_vs_1279_, v___x_1283_, v___x_1284_, v_x_1259_);
return v___x_1285_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___boxed(lean_object* v_x_1286_, lean_object* v_x_1287_, lean_object* v_x_1288_, lean_object* v_x_1289_){
_start:
{
size_t v_x_817__boxed_1290_; size_t v_x_818__boxed_1291_; lean_object* v_res_1292_; 
v_x_817__boxed_1290_ = lean_unbox_usize(v_x_1287_);
lean_dec(v_x_1287_);
v_x_818__boxed_1291_ = lean_unbox_usize(v_x_1288_);
lean_dec(v_x_1288_);
v_res_1292_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v_x_1286_, v_x_817__boxed_1290_, v_x_818__boxed_1291_, v_x_1289_);
lean_dec_ref(v_x_1286_);
return v_res_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(lean_object* v_t_1293_, lean_object* v_init_1294_, lean_object* v_start_1295_){
_start:
{
lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1296_ = lean_unsigned_to_nat(0u);
v___x_1297_ = lean_nat_dec_eq(v_start_1295_, v___x_1296_);
if (v___x_1297_ == 0)
{
lean_object* v_root_1298_; lean_object* v_tail_1299_; size_t v_shift_1300_; lean_object* v_tailOff_1301_; uint8_t v___x_1302_; 
v_root_1298_ = lean_ctor_get(v_t_1293_, 0);
v_tail_1299_ = lean_ctor_get(v_t_1293_, 1);
v_shift_1300_ = lean_ctor_get_usize(v_t_1293_, 4);
v_tailOff_1301_ = lean_ctor_get(v_t_1293_, 3);
v___x_1302_ = lean_nat_dec_le(v_tailOff_1301_, v_start_1295_);
if (v___x_1302_ == 0)
{
size_t v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; uint8_t v___x_1306_; 
v___x_1303_ = lean_usize_of_nat(v_start_1295_);
v___x_1304_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v_root_1298_, v___x_1303_, v_shift_1300_, v_init_1294_);
v___x_1305_ = lean_array_get_size(v_tail_1299_);
v___x_1306_ = lean_nat_dec_lt(v___x_1296_, v___x_1305_);
if (v___x_1306_ == 0)
{
return v___x_1304_;
}
else
{
size_t v___x_1307_; size_t v___x_1308_; lean_object* v___x_1309_; 
v___x_1307_ = ((size_t)0ULL);
v___x_1308_ = lean_usize_of_nat(v___x_1305_);
v___x_1309_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1299_, v___x_1307_, v___x_1308_, v___x_1304_);
return v___x_1309_;
}
}
else
{
lean_object* v___x_1310_; lean_object* v___x_1311_; uint8_t v___x_1312_; 
v___x_1310_ = lean_nat_sub(v_start_1295_, v_tailOff_1301_);
v___x_1311_ = lean_array_get_size(v_tail_1299_);
v___x_1312_ = lean_nat_dec_lt(v___x_1310_, v___x_1311_);
if (v___x_1312_ == 0)
{
lean_dec(v___x_1310_);
return v_init_1294_;
}
else
{
size_t v___x_1313_; size_t v___x_1314_; lean_object* v___x_1315_; 
v___x_1313_ = lean_usize_of_nat(v___x_1310_);
lean_dec(v___x_1310_);
v___x_1314_ = lean_usize_of_nat(v___x_1311_);
v___x_1315_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1299_, v___x_1313_, v___x_1314_, v_init_1294_);
return v___x_1315_;
}
}
}
else
{
lean_object* v_root_1316_; lean_object* v_tail_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; uint8_t v___x_1320_; 
v_root_1316_ = lean_ctor_get(v_t_1293_, 0);
v_tail_1317_ = lean_ctor_get(v_t_1293_, 1);
v___x_1318_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v_root_1316_, v_init_1294_);
v___x_1319_ = lean_array_get_size(v_tail_1317_);
v___x_1320_ = lean_nat_dec_lt(v___x_1296_, v___x_1319_);
if (v___x_1320_ == 0)
{
return v___x_1318_;
}
else
{
size_t v___x_1321_; size_t v___x_1322_; lean_object* v___x_1323_; 
v___x_1321_ = ((size_t)0ULL);
v___x_1322_ = lean_usize_of_nat(v___x_1319_);
v___x_1323_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1317_, v___x_1321_, v___x_1322_, v___x_1318_);
return v___x_1323_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0___boxed(lean_object* v_t_1324_, lean_object* v_init_1325_, lean_object* v_start_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(v_t_1324_, v_init_1325_, v_start_1326_);
lean_dec(v_start_1326_);
lean_dec_ref(v_t_1324_);
return v_res_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVarIds(lean_object* v_lctx_1330_){
_start:
{
lean_object* v_decls_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; 
v_decls_1331_ = lean_ctor_get(v_lctx_1330_, 1);
v___x_1332_ = lean_unsigned_to_nat(0u);
v___x_1333_ = ((lean_object*)(l_Lean_LocalContext_getFVarIds___closed__0));
v___x_1334_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(v_decls_1331_, v___x_1333_, v___x_1332_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVarIds___boxed(lean_object* v_lctx_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l_Lean_LocalContext_getFVarIds(v_lctx_1335_);
lean_dec_ref(v_lctx_1335_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(size_t v_sz_1337_, size_t v_i_1338_, lean_object* v_bs_1339_){
_start:
{
uint8_t v___x_1340_; 
v___x_1340_ = lean_usize_dec_lt(v_i_1338_, v_sz_1337_);
if (v___x_1340_ == 0)
{
return v_bs_1339_;
}
else
{
lean_object* v_v_1341_; lean_object* v___x_1342_; lean_object* v_bs_x27_1343_; lean_object* v___x_1344_; size_t v___x_1345_; size_t v___x_1346_; lean_object* v___x_1347_; 
v_v_1341_ = lean_array_uget(v_bs_1339_, v_i_1338_);
v___x_1342_ = lean_unsigned_to_nat(0u);
v_bs_x27_1343_ = lean_array_uset(v_bs_1339_, v_i_1338_, v___x_1342_);
v___x_1344_ = l_Lean_mkFVar(v_v_1341_);
v___x_1345_ = ((size_t)1ULL);
v___x_1346_ = lean_usize_add(v_i_1338_, v___x_1345_);
v___x_1347_ = lean_array_uset(v_bs_x27_1343_, v_i_1338_, v___x_1344_);
v_i_1338_ = v___x_1346_;
v_bs_1339_ = v___x_1347_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0___boxed(lean_object* v_sz_1349_, lean_object* v_i_1350_, lean_object* v_bs_1351_){
_start:
{
size_t v_sz_boxed_1352_; size_t v_i_boxed_1353_; lean_object* v_res_1354_; 
v_sz_boxed_1352_ = lean_unbox_usize(v_sz_1349_);
lean_dec(v_sz_1349_);
v_i_boxed_1353_ = lean_unbox_usize(v_i_1350_);
lean_dec(v_i_1350_);
v_res_1354_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(v_sz_boxed_1352_, v_i_boxed_1353_, v_bs_1351_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVars(lean_object* v_lctx_1355_){
_start:
{
lean_object* v___x_1356_; size_t v_sz_1357_; size_t v___x_1358_; lean_object* v___x_1359_; 
v___x_1356_ = l_Lean_LocalContext_getFVarIds(v_lctx_1355_);
v_sz_1357_ = lean_array_size(v___x_1356_);
v___x_1358_ = ((size_t)0ULL);
v___x_1359_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(v_sz_1357_, v___x_1358_, v___x_1356_);
return v___x_1359_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVars___boxed(lean_object* v_lctx_1360_){
_start:
{
lean_object* v_res_1361_; 
v_res_1361_ = l_Lean_LocalContext_getFVars(v_lctx_1360_);
lean_dec_ref(v_lctx_1360_);
return v_res_1361_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(lean_object* v_a_1362_){
_start:
{
lean_object* v_size_1363_; lean_object* v___x_1364_; uint8_t v___x_1365_; 
v_size_1363_ = lean_ctor_get(v_a_1362_, 2);
v___x_1364_ = lean_unsigned_to_nat(0u);
v___x_1365_ = lean_nat_dec_eq(v_size_1363_, v___x_1364_);
if (v___x_1365_ == 0)
{
lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1366_ = lean_box(0);
v___x_1367_ = lean_unsigned_to_nat(1u);
v___x_1368_ = lean_nat_sub(v_size_1363_, v___x_1367_);
v___x_1369_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1366_, v_a_1362_, v___x_1368_);
lean_dec(v___x_1368_);
if (!lean_is_scalar(v___x_1369_))
{
lean_dec_ref_known(v___x_1369_, 1);
return v_a_1362_;
}
else
{
lean_object* v___x_1370_; 
v___x_1370_ = l_Lean_PersistentArray_pop___redArg(v_a_1362_);
v_a_1362_ = v___x_1370_;
goto _start;
}
}
else
{
return v_a_1362_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(lean_object* v_k_1372_, lean_object* v_t_1373_){
_start:
{
if (!lean_is_scalar(v_t_1373_))
{
lean_object* v_k_1374_; lean_object* v_v_1375_; lean_object* v_l_1376_; lean_object* v_r_1377_; lean_object* v___x_1379_; uint8_t v_isShared_1380_; uint8_t v_isSharedCheck_2031_; 
v_k_1374_ = lean_ctor_get(v_t_1373_, 1);
v_v_1375_ = lean_ctor_get(v_t_1373_, 2);
v_l_1376_ = lean_ctor_get(v_t_1373_, 3);
v_r_1377_ = lean_ctor_get(v_t_1373_, 4);
v_isSharedCheck_2031_ = !lean_is_exclusive(v_t_1373_);
if (v_isSharedCheck_2031_ == 0)
{
lean_object* v_unused_2032_; 
v_unused_2032_ = lean_ctor_get(v_t_1373_, 0);
lean_dec(v_unused_2032_);
v___x_1379_ = v_t_1373_;
v_isShared_1380_ = v_isSharedCheck_2031_;
goto v_resetjp_1378_;
}
else
{
lean_inc(v_r_1377_);
lean_inc(v_l_1376_);
lean_inc(v_v_1375_);
lean_inc(v_k_1374_);
lean_dec(v_t_1373_);
v___x_1379_ = lean_box(0);
v_isShared_1380_ = v_isSharedCheck_2031_;
goto v_resetjp_1378_;
}
v_resetjp_1378_:
{
uint8_t v___x_1381_; 
v___x_1381_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1372_, v_k_1374_);
switch(v___x_1381_)
{
case 0:
{
lean_object* v_impl_1382_; lean_object* v___x_1383_; 
v_impl_1382_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_1372_, v_l_1376_);
v___x_1383_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1382_))
{
if (!lean_is_scalar(v_r_1377_))
{
lean_object* v_size_1384_; lean_object* v_size_1385_; lean_object* v_k_1386_; lean_object* v_v_1387_; lean_object* v_l_1388_; lean_object* v_r_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; 
v_size_1384_ = lean_ctor_get(v_impl_1382_, 0);
v_size_1385_ = lean_ctor_get(v_r_1377_, 0);
v_k_1386_ = lean_ctor_get(v_r_1377_, 1);
v_v_1387_ = lean_ctor_get(v_r_1377_, 2);
v_l_1388_ = lean_ctor_get(v_r_1377_, 3);
lean_inc(v_l_1388_);
v_r_1389_ = lean_ctor_get(v_r_1377_, 4);
v___x_1390_ = lean_unsigned_to_nat(3u);
v___x_1391_ = lean_nat_mul(v___x_1390_, v_size_1384_);
v___x_1392_ = lean_nat_dec_lt(v___x_1391_, v_size_1385_);
lean_dec(v___x_1391_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1396_; 
lean_dec(v_l_1388_);
v___x_1393_ = lean_nat_add(v___x_1383_, v_size_1384_);
v___x_1394_ = lean_nat_add(v___x_1393_, v_size_1385_);
lean_dec(v___x_1393_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 3, v_impl_1382_);
lean_ctor_set(v___x_1379_, 0, v___x_1394_);
v___x_1396_ = v___x_1379_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v___x_1394_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1397_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1397_, 3, v_impl_1382_);
lean_ctor_set(v_reuseFailAlloc_1397_, 4, v_r_1377_);
v___x_1396_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
return v___x_1396_;
}
}
else
{
lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1461_; 
lean_inc(v_r_1389_);
lean_inc(v_v_1387_);
lean_inc(v_k_1386_);
lean_inc(v_size_1385_);
v_isSharedCheck_1461_ = !lean_is_exclusive(v_r_1377_);
if (v_isSharedCheck_1461_ == 0)
{
lean_object* v_unused_1462_; lean_object* v_unused_1463_; lean_object* v_unused_1464_; lean_object* v_unused_1465_; lean_object* v_unused_1466_; 
v_unused_1462_ = lean_ctor_get(v_r_1377_, 4);
lean_dec(v_unused_1462_);
v_unused_1463_ = lean_ctor_get(v_r_1377_, 3);
lean_dec(v_unused_1463_);
v_unused_1464_ = lean_ctor_get(v_r_1377_, 2);
lean_dec(v_unused_1464_);
v_unused_1465_ = lean_ctor_get(v_r_1377_, 1);
lean_dec(v_unused_1465_);
v_unused_1466_ = lean_ctor_get(v_r_1377_, 0);
lean_dec(v_unused_1466_);
v___x_1399_ = v_r_1377_;
v_isShared_1400_ = v_isSharedCheck_1461_;
goto v_resetjp_1398_;
}
else
{
lean_dec(v_r_1377_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1461_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v_size_1401_; lean_object* v_k_1402_; lean_object* v_v_1403_; lean_object* v_l_1404_; lean_object* v_r_1405_; lean_object* v_size_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; uint8_t v___x_1409_; 
v_size_1401_ = lean_ctor_get(v_l_1388_, 0);
v_k_1402_ = lean_ctor_get(v_l_1388_, 1);
v_v_1403_ = lean_ctor_get(v_l_1388_, 2);
v_l_1404_ = lean_ctor_get(v_l_1388_, 3);
v_r_1405_ = lean_ctor_get(v_l_1388_, 4);
v_size_1406_ = lean_ctor_get(v_r_1389_, 0);
v___x_1407_ = lean_unsigned_to_nat(2u);
v___x_1408_ = lean_nat_mul(v___x_1407_, v_size_1406_);
v___x_1409_ = lean_nat_dec_lt(v_size_1401_, v___x_1408_);
lean_dec(v___x_1408_);
if (v___x_1409_ == 0)
{
lean_object* v___x_1411_; uint8_t v_isShared_1412_; uint8_t v_isSharedCheck_1437_; 
lean_inc(v_r_1405_);
lean_inc(v_l_1404_);
lean_inc(v_v_1403_);
lean_inc(v_k_1402_);
v_isSharedCheck_1437_ = !lean_is_exclusive(v_l_1388_);
if (v_isSharedCheck_1437_ == 0)
{
lean_object* v_unused_1438_; lean_object* v_unused_1439_; lean_object* v_unused_1440_; lean_object* v_unused_1441_; lean_object* v_unused_1442_; 
v_unused_1438_ = lean_ctor_get(v_l_1388_, 4);
lean_dec(v_unused_1438_);
v_unused_1439_ = lean_ctor_get(v_l_1388_, 3);
lean_dec(v_unused_1439_);
v_unused_1440_ = lean_ctor_get(v_l_1388_, 2);
lean_dec(v_unused_1440_);
v_unused_1441_ = lean_ctor_get(v_l_1388_, 1);
lean_dec(v_unused_1441_);
v_unused_1442_ = lean_ctor_get(v_l_1388_, 0);
lean_dec(v_unused_1442_);
v___x_1411_ = v_l_1388_;
v_isShared_1412_ = v_isSharedCheck_1437_;
goto v_resetjp_1410_;
}
else
{
lean_dec(v_l_1388_);
v___x_1411_ = lean_box(0);
v_isShared_1412_ = v_isSharedCheck_1437_;
goto v_resetjp_1410_;
}
v_resetjp_1410_:
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___y_1416_; lean_object* v___y_1417_; lean_object* v___y_1418_; lean_object* v___y_1427_; 
v___x_1413_ = lean_nat_add(v___x_1383_, v_size_1384_);
v___x_1414_ = lean_nat_add(v___x_1413_, v_size_1385_);
lean_dec(v_size_1385_);
if (!lean_is_scalar(v_l_1404_))
{
lean_object* v_size_1435_; 
v_size_1435_ = lean_ctor_get(v_l_1404_, 0);
lean_inc(v_size_1435_);
v___y_1427_ = v_size_1435_;
goto v___jp_1426_;
}
else
{
lean_object* v___x_1436_; 
v___x_1436_ = lean_unsigned_to_nat(0u);
v___y_1427_ = v___x_1436_;
goto v___jp_1426_;
}
v___jp_1415_:
{
lean_object* v___x_1419_; lean_object* v___x_1421_; 
v___x_1419_ = lean_nat_add(v___y_1416_, v___y_1418_);
lean_dec(v___y_1418_);
lean_dec(v___y_1416_);
if (v_isShared_1412_ == 0)
{
lean_ctor_set(v___x_1411_, 4, v_r_1389_);
lean_ctor_set(v___x_1411_, 3, v_r_1405_);
lean_ctor_set(v___x_1411_, 2, v_v_1387_);
lean_ctor_set(v___x_1411_, 1, v_k_1386_);
lean_ctor_set(v___x_1411_, 0, v___x_1419_);
v___x_1421_ = v___x_1411_;
goto v_reusejp_1420_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v___x_1419_);
lean_ctor_set(v_reuseFailAlloc_1425_, 1, v_k_1386_);
lean_ctor_set(v_reuseFailAlloc_1425_, 2, v_v_1387_);
lean_ctor_set(v_reuseFailAlloc_1425_, 3, v_r_1405_);
lean_ctor_set(v_reuseFailAlloc_1425_, 4, v_r_1389_);
v___x_1421_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1420_;
}
v_reusejp_1420_:
{
lean_object* v___x_1423_; 
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 4, v___x_1421_);
lean_ctor_set(v___x_1399_, 3, v___y_1417_);
lean_ctor_set(v___x_1399_, 2, v_v_1403_);
lean_ctor_set(v___x_1399_, 1, v_k_1402_);
lean_ctor_set(v___x_1399_, 0, v___x_1414_);
v___x_1423_ = v___x_1399_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1414_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v_k_1402_);
lean_ctor_set(v_reuseFailAlloc_1424_, 2, v_v_1403_);
lean_ctor_set(v_reuseFailAlloc_1424_, 3, v___y_1417_);
lean_ctor_set(v_reuseFailAlloc_1424_, 4, v___x_1421_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
v___jp_1426_:
{
lean_object* v___x_1428_; lean_object* v___x_1430_; 
v___x_1428_ = lean_nat_add(v___x_1413_, v___y_1427_);
lean_dec(v___y_1427_);
lean_dec(v___x_1413_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_l_1404_);
lean_ctor_set(v___x_1379_, 3, v_impl_1382_);
lean_ctor_set(v___x_1379_, 0, v___x_1428_);
v___x_1430_ = v___x_1379_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1428_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1434_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1434_, 3, v_impl_1382_);
lean_ctor_set(v_reuseFailAlloc_1434_, 4, v_l_1404_);
v___x_1430_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
lean_object* v___x_1431_; 
v___x_1431_ = lean_nat_add(v___x_1383_, v_size_1406_);
if (!lean_is_scalar(v_r_1405_))
{
lean_object* v_size_1432_; 
v_size_1432_ = lean_ctor_get(v_r_1405_, 0);
lean_inc(v_size_1432_);
v___y_1416_ = v___x_1431_;
v___y_1417_ = v___x_1430_;
v___y_1418_ = v_size_1432_;
goto v___jp_1415_;
}
else
{
lean_object* v___x_1433_; 
v___x_1433_ = lean_unsigned_to_nat(0u);
v___y_1416_ = v___x_1431_;
v___y_1417_ = v___x_1430_;
v___y_1418_ = v___x_1433_;
goto v___jp_1415_;
}
}
}
}
}
else
{
lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1447_; 
lean_del_object(v___x_1379_);
v___x_1443_ = lean_nat_add(v___x_1383_, v_size_1384_);
v___x_1444_ = lean_nat_add(v___x_1443_, v_size_1385_);
lean_dec(v_size_1385_);
v___x_1445_ = lean_nat_add(v___x_1443_, v_size_1401_);
lean_dec(v___x_1443_);
lean_inc_ref(v_impl_1382_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 4, v_l_1388_);
lean_ctor_set(v___x_1399_, 3, v_impl_1382_);
lean_ctor_set(v___x_1399_, 2, v_v_1375_);
lean_ctor_set(v___x_1399_, 1, v_k_1374_);
lean_ctor_set(v___x_1399_, 0, v___x_1445_);
v___x_1447_ = v___x_1399_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v___x_1445_);
lean_ctor_set(v_reuseFailAlloc_1460_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1460_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1460_, 3, v_impl_1382_);
lean_ctor_set(v_reuseFailAlloc_1460_, 4, v_l_1388_);
v___x_1447_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1454_; 
v_isSharedCheck_1454_ = !lean_is_exclusive(v_impl_1382_);
if (v_isSharedCheck_1454_ == 0)
{
lean_object* v_unused_1455_; lean_object* v_unused_1456_; lean_object* v_unused_1457_; lean_object* v_unused_1458_; lean_object* v_unused_1459_; 
v_unused_1455_ = lean_ctor_get(v_impl_1382_, 4);
lean_dec(v_unused_1455_);
v_unused_1456_ = lean_ctor_get(v_impl_1382_, 3);
lean_dec(v_unused_1456_);
v_unused_1457_ = lean_ctor_get(v_impl_1382_, 2);
lean_dec(v_unused_1457_);
v_unused_1458_ = lean_ctor_get(v_impl_1382_, 1);
lean_dec(v_unused_1458_);
v_unused_1459_ = lean_ctor_get(v_impl_1382_, 0);
lean_dec(v_unused_1459_);
v___x_1449_ = v_impl_1382_;
v_isShared_1450_ = v_isSharedCheck_1454_;
goto v_resetjp_1448_;
}
else
{
lean_dec(v_impl_1382_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1454_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
lean_object* v___x_1452_; 
if (v_isShared_1450_ == 0)
{
lean_ctor_set(v___x_1449_, 4, v_r_1389_);
lean_ctor_set(v___x_1449_, 3, v___x_1447_);
lean_ctor_set(v___x_1449_, 2, v_v_1387_);
lean_ctor_set(v___x_1449_, 1, v_k_1386_);
lean_ctor_set(v___x_1449_, 0, v___x_1444_);
v___x_1452_ = v___x_1449_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1453_; 
v_reuseFailAlloc_1453_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1453_, 0, v___x_1444_);
lean_ctor_set(v_reuseFailAlloc_1453_, 1, v_k_1386_);
lean_ctor_set(v_reuseFailAlloc_1453_, 2, v_v_1387_);
lean_ctor_set(v_reuseFailAlloc_1453_, 3, v___x_1447_);
lean_ctor_set(v_reuseFailAlloc_1453_, 4, v_r_1389_);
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
else
{
lean_object* v_size_1467_; lean_object* v___x_1468_; lean_object* v___x_1470_; 
v_size_1467_ = lean_ctor_get(v_impl_1382_, 0);
v___x_1468_ = lean_nat_add(v___x_1383_, v_size_1467_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 3, v_impl_1382_);
lean_ctor_set(v___x_1379_, 0, v___x_1468_);
v___x_1470_ = v___x_1379_;
goto v_reusejp_1469_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v___x_1468_);
lean_ctor_set(v_reuseFailAlloc_1471_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1471_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1471_, 3, v_impl_1382_);
lean_ctor_set(v_reuseFailAlloc_1471_, 4, v_r_1377_);
v___x_1470_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1469_;
}
v_reusejp_1469_:
{
return v___x_1470_;
}
}
}
else
{
if (!lean_is_scalar(v_r_1377_))
{
lean_object* v_l_1472_; 
v_l_1472_ = lean_ctor_get(v_r_1377_, 3);
lean_inc(v_l_1472_);
if (!lean_is_scalar(v_l_1472_))
{
lean_object* v_r_1473_; 
v_r_1473_ = lean_ctor_get(v_r_1377_, 4);
lean_inc(v_r_1473_);
if (!lean_is_scalar(v_r_1473_))
{
lean_object* v_size_1474_; lean_object* v_k_1475_; lean_object* v_v_1476_; lean_object* v___x_1478_; uint8_t v_isShared_1479_; uint8_t v_isSharedCheck_1489_; 
v_size_1474_ = lean_ctor_get(v_r_1377_, 0);
v_k_1475_ = lean_ctor_get(v_r_1377_, 1);
v_v_1476_ = lean_ctor_get(v_r_1377_, 2);
v_isSharedCheck_1489_ = !lean_is_exclusive(v_r_1377_);
if (v_isSharedCheck_1489_ == 0)
{
lean_object* v_unused_1490_; lean_object* v_unused_1491_; 
v_unused_1490_ = lean_ctor_get(v_r_1377_, 4);
lean_dec(v_unused_1490_);
v_unused_1491_ = lean_ctor_get(v_r_1377_, 3);
lean_dec(v_unused_1491_);
v___x_1478_ = v_r_1377_;
v_isShared_1479_ = v_isSharedCheck_1489_;
goto v_resetjp_1477_;
}
else
{
lean_inc(v_v_1476_);
lean_inc(v_k_1475_);
lean_inc(v_size_1474_);
lean_dec(v_r_1377_);
v___x_1478_ = lean_box(0);
v_isShared_1479_ = v_isSharedCheck_1489_;
goto v_resetjp_1477_;
}
v_resetjp_1477_:
{
lean_object* v_size_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1484_; 
v_size_1480_ = lean_ctor_get(v_l_1472_, 0);
v___x_1481_ = lean_nat_add(v___x_1383_, v_size_1474_);
lean_dec(v_size_1474_);
v___x_1482_ = lean_nat_add(v___x_1383_, v_size_1480_);
if (v_isShared_1479_ == 0)
{
lean_ctor_set(v___x_1478_, 4, v_l_1472_);
lean_ctor_set(v___x_1478_, 3, v_impl_1382_);
lean_ctor_set(v___x_1478_, 2, v_v_1375_);
lean_ctor_set(v___x_1478_, 1, v_k_1374_);
lean_ctor_set(v___x_1478_, 0, v___x_1482_);
v___x_1484_ = v___x_1478_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1482_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1488_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1488_, 3, v_impl_1382_);
lean_ctor_set(v_reuseFailAlloc_1488_, 4, v_l_1472_);
v___x_1484_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
lean_object* v___x_1486_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_r_1473_);
lean_ctor_set(v___x_1379_, 3, v___x_1484_);
lean_ctor_set(v___x_1379_, 2, v_v_1476_);
lean_ctor_set(v___x_1379_, 1, v_k_1475_);
lean_ctor_set(v___x_1379_, 0, v___x_1481_);
v___x_1486_ = v___x_1379_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v___x_1481_);
lean_ctor_set(v_reuseFailAlloc_1487_, 1, v_k_1475_);
lean_ctor_set(v_reuseFailAlloc_1487_, 2, v_v_1476_);
lean_ctor_set(v_reuseFailAlloc_1487_, 3, v___x_1484_);
lean_ctor_set(v_reuseFailAlloc_1487_, 4, v_r_1473_);
v___x_1486_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
return v___x_1486_;
}
}
}
}
else
{
lean_object* v_k_1492_; lean_object* v_v_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1516_; 
v_k_1492_ = lean_ctor_get(v_r_1377_, 1);
v_v_1493_ = lean_ctor_get(v_r_1377_, 2);
v_isSharedCheck_1516_ = !lean_is_exclusive(v_r_1377_);
if (v_isSharedCheck_1516_ == 0)
{
lean_object* v_unused_1517_; lean_object* v_unused_1518_; lean_object* v_unused_1519_; 
v_unused_1517_ = lean_ctor_get(v_r_1377_, 4);
lean_dec(v_unused_1517_);
v_unused_1518_ = lean_ctor_get(v_r_1377_, 3);
lean_dec(v_unused_1518_);
v_unused_1519_ = lean_ctor_get(v_r_1377_, 0);
lean_dec(v_unused_1519_);
v___x_1495_ = v_r_1377_;
v_isShared_1496_ = v_isSharedCheck_1516_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_v_1493_);
lean_inc(v_k_1492_);
lean_dec(v_r_1377_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1516_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v_k_1497_; lean_object* v_v_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1512_; 
v_k_1497_ = lean_ctor_get(v_l_1472_, 1);
v_v_1498_ = lean_ctor_get(v_l_1472_, 2);
v_isSharedCheck_1512_ = !lean_is_exclusive(v_l_1472_);
if (v_isSharedCheck_1512_ == 0)
{
lean_object* v_unused_1513_; lean_object* v_unused_1514_; lean_object* v_unused_1515_; 
v_unused_1513_ = lean_ctor_get(v_l_1472_, 4);
lean_dec(v_unused_1513_);
v_unused_1514_ = lean_ctor_get(v_l_1472_, 3);
lean_dec(v_unused_1514_);
v_unused_1515_ = lean_ctor_get(v_l_1472_, 0);
lean_dec(v_unused_1515_);
v___x_1500_ = v_l_1472_;
v_isShared_1501_ = v_isSharedCheck_1512_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_v_1498_);
lean_inc(v_k_1497_);
lean_dec(v_l_1472_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1512_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1502_; lean_object* v___x_1504_; 
v___x_1502_ = lean_unsigned_to_nat(3u);
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 4, v_r_1473_);
lean_ctor_set(v___x_1500_, 3, v_r_1473_);
lean_ctor_set(v___x_1500_, 2, v_v_1375_);
lean_ctor_set(v___x_1500_, 1, v_k_1374_);
lean_ctor_set(v___x_1500_, 0, v___x_1383_);
v___x_1504_ = v___x_1500_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v___x_1383_);
lean_ctor_set(v_reuseFailAlloc_1511_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1511_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1511_, 3, v_r_1473_);
lean_ctor_set(v_reuseFailAlloc_1511_, 4, v_r_1473_);
v___x_1504_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
lean_object* v___x_1506_; 
if (v_isShared_1496_ == 0)
{
lean_ctor_set(v___x_1495_, 3, v_r_1473_);
lean_ctor_set(v___x_1495_, 0, v___x_1383_);
v___x_1506_ = v___x_1495_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1383_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_k_1492_);
lean_ctor_set(v_reuseFailAlloc_1510_, 2, v_v_1493_);
lean_ctor_set(v_reuseFailAlloc_1510_, 3, v_r_1473_);
lean_ctor_set(v_reuseFailAlloc_1510_, 4, v_r_1473_);
v___x_1506_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
lean_object* v___x_1508_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v___x_1506_);
lean_ctor_set(v___x_1379_, 3, v___x_1504_);
lean_ctor_set(v___x_1379_, 2, v_v_1498_);
lean_ctor_set(v___x_1379_, 1, v_k_1497_);
lean_ctor_set(v___x_1379_, 0, v___x_1502_);
v___x_1508_ = v___x_1379_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___x_1502_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v_k_1497_);
lean_ctor_set(v_reuseFailAlloc_1509_, 2, v_v_1498_);
lean_ctor_set(v_reuseFailAlloc_1509_, 3, v___x_1504_);
lean_ctor_set(v_reuseFailAlloc_1509_, 4, v___x_1506_);
v___x_1508_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
return v___x_1508_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1520_; 
v_r_1520_ = lean_ctor_get(v_r_1377_, 4);
lean_inc(v_r_1520_);
if (!lean_is_scalar(v_r_1520_))
{
lean_object* v_k_1521_; lean_object* v_v_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1533_; 
v_k_1521_ = lean_ctor_get(v_r_1377_, 1);
v_v_1522_ = lean_ctor_get(v_r_1377_, 2);
v_isSharedCheck_1533_ = !lean_is_exclusive(v_r_1377_);
if (v_isSharedCheck_1533_ == 0)
{
lean_object* v_unused_1534_; lean_object* v_unused_1535_; lean_object* v_unused_1536_; 
v_unused_1534_ = lean_ctor_get(v_r_1377_, 4);
lean_dec(v_unused_1534_);
v_unused_1535_ = lean_ctor_get(v_r_1377_, 3);
lean_dec(v_unused_1535_);
v_unused_1536_ = lean_ctor_get(v_r_1377_, 0);
lean_dec(v_unused_1536_);
v___x_1524_ = v_r_1377_;
v_isShared_1525_ = v_isSharedCheck_1533_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_v_1522_);
lean_inc(v_k_1521_);
lean_dec(v_r_1377_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1533_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v___x_1526_; lean_object* v___x_1528_; 
v___x_1526_ = lean_unsigned_to_nat(3u);
if (v_isShared_1525_ == 0)
{
lean_ctor_set(v___x_1524_, 4, v_l_1472_);
lean_ctor_set(v___x_1524_, 2, v_v_1375_);
lean_ctor_set(v___x_1524_, 1, v_k_1374_);
lean_ctor_set(v___x_1524_, 0, v___x_1383_);
v___x_1528_ = v___x_1524_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1532_; 
v_reuseFailAlloc_1532_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1532_, 0, v___x_1383_);
lean_ctor_set(v_reuseFailAlloc_1532_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1532_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1532_, 3, v_l_1472_);
lean_ctor_set(v_reuseFailAlloc_1532_, 4, v_l_1472_);
v___x_1528_ = v_reuseFailAlloc_1532_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
lean_object* v___x_1530_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_r_1520_);
lean_ctor_set(v___x_1379_, 3, v___x_1528_);
lean_ctor_set(v___x_1379_, 2, v_v_1522_);
lean_ctor_set(v___x_1379_, 1, v_k_1521_);
lean_ctor_set(v___x_1379_, 0, v___x_1526_);
v___x_1530_ = v___x_1379_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1531_; 
v_reuseFailAlloc_1531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1531_, 0, v___x_1526_);
lean_ctor_set(v_reuseFailAlloc_1531_, 1, v_k_1521_);
lean_ctor_set(v_reuseFailAlloc_1531_, 2, v_v_1522_);
lean_ctor_set(v_reuseFailAlloc_1531_, 3, v___x_1528_);
lean_ctor_set(v_reuseFailAlloc_1531_, 4, v_r_1520_);
v___x_1530_ = v_reuseFailAlloc_1531_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
return v___x_1530_;
}
}
}
}
else
{
lean_object* v_size_1537_; lean_object* v_k_1538_; lean_object* v_v_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1550_; 
v_size_1537_ = lean_ctor_get(v_r_1377_, 0);
v_k_1538_ = lean_ctor_get(v_r_1377_, 1);
v_v_1539_ = lean_ctor_get(v_r_1377_, 2);
v_isSharedCheck_1550_ = !lean_is_exclusive(v_r_1377_);
if (v_isSharedCheck_1550_ == 0)
{
lean_object* v_unused_1551_; lean_object* v_unused_1552_; 
v_unused_1551_ = lean_ctor_get(v_r_1377_, 4);
lean_dec(v_unused_1551_);
v_unused_1552_ = lean_ctor_get(v_r_1377_, 3);
lean_dec(v_unused_1552_);
v___x_1541_ = v_r_1377_;
v_isShared_1542_ = v_isSharedCheck_1550_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_v_1539_);
lean_inc(v_k_1538_);
lean_inc(v_size_1537_);
lean_dec(v_r_1377_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1550_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1544_; 
if (v_isShared_1542_ == 0)
{
lean_ctor_set(v___x_1541_, 3, v_r_1520_);
v___x_1544_ = v___x_1541_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v_size_1537_);
lean_ctor_set(v_reuseFailAlloc_1549_, 1, v_k_1538_);
lean_ctor_set(v_reuseFailAlloc_1549_, 2, v_v_1539_);
lean_ctor_set(v_reuseFailAlloc_1549_, 3, v_r_1520_);
lean_ctor_set(v_reuseFailAlloc_1549_, 4, v_r_1520_);
v___x_1544_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
lean_object* v___x_1545_; lean_object* v___x_1547_; 
v___x_1545_ = lean_unsigned_to_nat(2u);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v___x_1544_);
lean_ctor_set(v___x_1379_, 3, v_r_1520_);
lean_ctor_set(v___x_1379_, 0, v___x_1545_);
v___x_1547_ = v___x_1379_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1548_; 
v_reuseFailAlloc_1548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1548_, 0, v___x_1545_);
lean_ctor_set(v_reuseFailAlloc_1548_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1548_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1548_, 3, v_r_1520_);
lean_ctor_set(v_reuseFailAlloc_1548_, 4, v___x_1544_);
v___x_1547_ = v_reuseFailAlloc_1548_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
return v___x_1547_;
}
}
}
}
}
}
else
{
lean_object* v___x_1554_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 3, v_r_1377_);
lean_ctor_set(v___x_1379_, 0, v___x_1383_);
v___x_1554_ = v___x_1379_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1383_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1555_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1555_, 3, v_r_1377_);
lean_ctor_set(v_reuseFailAlloc_1555_, 4, v_r_1377_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
return v___x_1554_;
}
}
}
}
case 1:
{
lean_del_object(v___x_1379_);
lean_dec(v_v_1375_);
lean_dec(v_k_1374_);
if (!lean_is_scalar(v_l_1376_))
{
if (!lean_is_scalar(v_r_1377_))
{
lean_object* v_size_1556_; lean_object* v_k_1557_; lean_object* v_v_1558_; lean_object* v_l_1559_; lean_object* v_r_1560_; lean_object* v_size_1561_; lean_object* v_k_1562_; lean_object* v_v_1563_; lean_object* v_l_1564_; lean_object* v_r_1565_; lean_object* v___x_1566_; uint8_t v___x_1567_; 
v_size_1556_ = lean_ctor_get(v_l_1376_, 0);
v_k_1557_ = lean_ctor_get(v_l_1376_, 1);
v_v_1558_ = lean_ctor_get(v_l_1376_, 2);
v_l_1559_ = lean_ctor_get(v_l_1376_, 3);
v_r_1560_ = lean_ctor_get(v_l_1376_, 4);
lean_inc(v_r_1560_);
v_size_1561_ = lean_ctor_get(v_r_1377_, 0);
v_k_1562_ = lean_ctor_get(v_r_1377_, 1);
v_v_1563_ = lean_ctor_get(v_r_1377_, 2);
v_l_1564_ = lean_ctor_get(v_r_1377_, 3);
lean_inc(v_l_1564_);
v_r_1565_ = lean_ctor_get(v_r_1377_, 4);
v___x_1566_ = lean_unsigned_to_nat(1u);
v___x_1567_ = lean_nat_dec_lt(v_size_1556_, v_size_1561_);
if (v___x_1567_ == 0)
{
lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1703_; 
lean_inc(v_l_1559_);
lean_inc(v_v_1558_);
lean_inc(v_k_1557_);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_l_1376_);
if (v_isSharedCheck_1703_ == 0)
{
lean_object* v_unused_1704_; lean_object* v_unused_1705_; lean_object* v_unused_1706_; lean_object* v_unused_1707_; lean_object* v_unused_1708_; 
v_unused_1704_ = lean_ctor_get(v_l_1376_, 4);
lean_dec(v_unused_1704_);
v_unused_1705_ = lean_ctor_get(v_l_1376_, 3);
lean_dec(v_unused_1705_);
v_unused_1706_ = lean_ctor_get(v_l_1376_, 2);
lean_dec(v_unused_1706_);
v_unused_1707_ = lean_ctor_get(v_l_1376_, 1);
lean_dec(v_unused_1707_);
v_unused_1708_ = lean_ctor_get(v_l_1376_, 0);
lean_dec(v_unused_1708_);
v___x_1569_ = v_l_1376_;
v_isShared_1570_ = v_isSharedCheck_1703_;
goto v_resetjp_1568_;
}
else
{
lean_dec(v_l_1376_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1703_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
lean_object* v___x_1571_; lean_object* v_tree_1572_; 
v___x_1571_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1557_, v_v_1558_, v_l_1559_, v_r_1560_);
v_tree_1572_ = lean_ctor_get(v___x_1571_, 2);
if (!lean_is_scalar(v_tree_1572_))
{
lean_object* v_k_1573_; lean_object* v_v_1574_; lean_object* v_size_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; uint8_t v___x_1578_; 
lean_inc_ref(v_tree_1572_);
v_k_1573_ = lean_ctor_get(v___x_1571_, 0);
lean_inc(v_k_1573_);
v_v_1574_ = lean_ctor_get(v___x_1571_, 1);
lean_inc(v_v_1574_);
lean_dec_ref(v___x_1571_);
v_size_1575_ = lean_ctor_get(v_tree_1572_, 0);
v___x_1576_ = lean_unsigned_to_nat(3u);
v___x_1577_ = lean_nat_mul(v___x_1576_, v_size_1575_);
v___x_1578_ = lean_nat_dec_lt(v___x_1577_, v_size_1561_);
lean_dec(v___x_1577_);
if (v___x_1578_ == 0)
{
lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1582_; 
lean_dec(v_l_1564_);
v___x_1579_ = lean_nat_add(v___x_1566_, v_size_1575_);
v___x_1580_ = lean_nat_add(v___x_1579_, v_size_1561_);
lean_dec(v___x_1579_);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 4, v_r_1377_);
lean_ctor_set(v___x_1569_, 3, v_tree_1572_);
lean_ctor_set(v___x_1569_, 2, v_v_1574_);
lean_ctor_set(v___x_1569_, 1, v_k_1573_);
lean_ctor_set(v___x_1569_, 0, v___x_1580_);
v___x_1582_ = v___x_1569_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v___x_1580_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v_k_1573_);
lean_ctor_set(v_reuseFailAlloc_1583_, 2, v_v_1574_);
lean_ctor_set(v_reuseFailAlloc_1583_, 3, v_tree_1572_);
lean_ctor_set(v_reuseFailAlloc_1583_, 4, v_r_1377_);
v___x_1582_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
return v___x_1582_;
}
}
else
{
lean_object* v___x_1585_; uint8_t v_isShared_1586_; uint8_t v_isSharedCheck_1638_; 
lean_inc(v_r_1565_);
lean_inc(v_v_1563_);
lean_inc(v_k_1562_);
lean_inc(v_size_1561_);
v_isSharedCheck_1638_ = !lean_is_exclusive(v_r_1377_);
if (v_isSharedCheck_1638_ == 0)
{
lean_object* v_unused_1639_; lean_object* v_unused_1640_; lean_object* v_unused_1641_; lean_object* v_unused_1642_; lean_object* v_unused_1643_; 
v_unused_1639_ = lean_ctor_get(v_r_1377_, 4);
lean_dec(v_unused_1639_);
v_unused_1640_ = lean_ctor_get(v_r_1377_, 3);
lean_dec(v_unused_1640_);
v_unused_1641_ = lean_ctor_get(v_r_1377_, 2);
lean_dec(v_unused_1641_);
v_unused_1642_ = lean_ctor_get(v_r_1377_, 1);
lean_dec(v_unused_1642_);
v_unused_1643_ = lean_ctor_get(v_r_1377_, 0);
lean_dec(v_unused_1643_);
v___x_1585_ = v_r_1377_;
v_isShared_1586_ = v_isSharedCheck_1638_;
goto v_resetjp_1584_;
}
else
{
lean_dec(v_r_1377_);
v___x_1585_ = lean_box(0);
v_isShared_1586_ = v_isSharedCheck_1638_;
goto v_resetjp_1584_;
}
v_resetjp_1584_:
{
lean_object* v_size_1587_; lean_object* v_k_1588_; lean_object* v_v_1589_; lean_object* v_l_1590_; lean_object* v_r_1591_; lean_object* v_size_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; uint8_t v___x_1595_; 
v_size_1587_ = lean_ctor_get(v_l_1564_, 0);
v_k_1588_ = lean_ctor_get(v_l_1564_, 1);
v_v_1589_ = lean_ctor_get(v_l_1564_, 2);
v_l_1590_ = lean_ctor_get(v_l_1564_, 3);
v_r_1591_ = lean_ctor_get(v_l_1564_, 4);
v_size_1592_ = lean_ctor_get(v_r_1565_, 0);
v___x_1593_ = lean_unsigned_to_nat(2u);
v___x_1594_ = lean_nat_mul(v___x_1593_, v_size_1592_);
v___x_1595_ = lean_nat_dec_lt(v_size_1587_, v___x_1594_);
lean_dec(v___x_1594_);
if (v___x_1595_ == 0)
{
lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1623_; 
lean_inc(v_r_1591_);
lean_inc(v_l_1590_);
lean_inc(v_v_1589_);
lean_inc(v_k_1588_);
v_isSharedCheck_1623_ = !lean_is_exclusive(v_l_1564_);
if (v_isSharedCheck_1623_ == 0)
{
lean_object* v_unused_1624_; lean_object* v_unused_1625_; lean_object* v_unused_1626_; lean_object* v_unused_1627_; lean_object* v_unused_1628_; 
v_unused_1624_ = lean_ctor_get(v_l_1564_, 4);
lean_dec(v_unused_1624_);
v_unused_1625_ = lean_ctor_get(v_l_1564_, 3);
lean_dec(v_unused_1625_);
v_unused_1626_ = lean_ctor_get(v_l_1564_, 2);
lean_dec(v_unused_1626_);
v_unused_1627_ = lean_ctor_get(v_l_1564_, 1);
lean_dec(v_unused_1627_);
v_unused_1628_ = lean_ctor_get(v_l_1564_, 0);
lean_dec(v_unused_1628_);
v___x_1597_ = v_l_1564_;
v_isShared_1598_ = v_isSharedCheck_1623_;
goto v_resetjp_1596_;
}
else
{
lean_dec(v_l_1564_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1623_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___y_1602_; lean_object* v___y_1603_; lean_object* v___y_1604_; lean_object* v___y_1613_; 
v___x_1599_ = lean_nat_add(v___x_1566_, v_size_1575_);
v___x_1600_ = lean_nat_add(v___x_1599_, v_size_1561_);
lean_dec(v_size_1561_);
if (!lean_is_scalar(v_l_1590_))
{
lean_object* v_size_1621_; 
v_size_1621_ = lean_ctor_get(v_l_1590_, 0);
lean_inc(v_size_1621_);
v___y_1613_ = v_size_1621_;
goto v___jp_1612_;
}
else
{
lean_object* v___x_1622_; 
v___x_1622_ = lean_unsigned_to_nat(0u);
v___y_1613_ = v___x_1622_;
goto v___jp_1612_;
}
v___jp_1601_:
{
lean_object* v___x_1605_; lean_object* v___x_1607_; 
v___x_1605_ = lean_nat_add(v___y_1602_, v___y_1604_);
lean_dec(v___y_1604_);
lean_dec(v___y_1602_);
if (v_isShared_1598_ == 0)
{
lean_ctor_set(v___x_1597_, 4, v_r_1565_);
lean_ctor_set(v___x_1597_, 3, v_r_1591_);
lean_ctor_set(v___x_1597_, 2, v_v_1563_);
lean_ctor_set(v___x_1597_, 1, v_k_1562_);
lean_ctor_set(v___x_1597_, 0, v___x_1605_);
v___x_1607_ = v___x_1597_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v___x_1605_);
lean_ctor_set(v_reuseFailAlloc_1611_, 1, v_k_1562_);
lean_ctor_set(v_reuseFailAlloc_1611_, 2, v_v_1563_);
lean_ctor_set(v_reuseFailAlloc_1611_, 3, v_r_1591_);
lean_ctor_set(v_reuseFailAlloc_1611_, 4, v_r_1565_);
v___x_1607_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
lean_object* v___x_1609_; 
if (v_isShared_1586_ == 0)
{
lean_ctor_set(v___x_1585_, 4, v___x_1607_);
lean_ctor_set(v___x_1585_, 3, v___y_1603_);
lean_ctor_set(v___x_1585_, 2, v_v_1589_);
lean_ctor_set(v___x_1585_, 1, v_k_1588_);
lean_ctor_set(v___x_1585_, 0, v___x_1600_);
v___x_1609_ = v___x_1585_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v___x_1600_);
lean_ctor_set(v_reuseFailAlloc_1610_, 1, v_k_1588_);
lean_ctor_set(v_reuseFailAlloc_1610_, 2, v_v_1589_);
lean_ctor_set(v_reuseFailAlloc_1610_, 3, v___y_1603_);
lean_ctor_set(v_reuseFailAlloc_1610_, 4, v___x_1607_);
v___x_1609_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
return v___x_1609_;
}
}
}
v___jp_1612_:
{
lean_object* v___x_1614_; lean_object* v___x_1616_; 
v___x_1614_ = lean_nat_add(v___x_1599_, v___y_1613_);
lean_dec(v___y_1613_);
lean_dec(v___x_1599_);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 4, v_l_1590_);
lean_ctor_set(v___x_1569_, 3, v_tree_1572_);
lean_ctor_set(v___x_1569_, 2, v_v_1574_);
lean_ctor_set(v___x_1569_, 1, v_k_1573_);
lean_ctor_set(v___x_1569_, 0, v___x_1614_);
v___x_1616_ = v___x_1569_;
goto v_reusejp_1615_;
}
else
{
lean_object* v_reuseFailAlloc_1620_; 
v_reuseFailAlloc_1620_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1620_, 0, v___x_1614_);
lean_ctor_set(v_reuseFailAlloc_1620_, 1, v_k_1573_);
lean_ctor_set(v_reuseFailAlloc_1620_, 2, v_v_1574_);
lean_ctor_set(v_reuseFailAlloc_1620_, 3, v_tree_1572_);
lean_ctor_set(v_reuseFailAlloc_1620_, 4, v_l_1590_);
v___x_1616_ = v_reuseFailAlloc_1620_;
goto v_reusejp_1615_;
}
v_reusejp_1615_:
{
lean_object* v___x_1617_; 
v___x_1617_ = lean_nat_add(v___x_1566_, v_size_1592_);
if (!lean_is_scalar(v_r_1591_))
{
lean_object* v_size_1618_; 
v_size_1618_ = lean_ctor_get(v_r_1591_, 0);
lean_inc(v_size_1618_);
v___y_1602_ = v___x_1617_;
v___y_1603_ = v___x_1616_;
v___y_1604_ = v_size_1618_;
goto v___jp_1601_;
}
else
{
lean_object* v___x_1619_; 
v___x_1619_ = lean_unsigned_to_nat(0u);
v___y_1602_ = v___x_1617_;
v___y_1603_ = v___x_1616_;
v___y_1604_ = v___x_1619_;
goto v___jp_1601_;
}
}
}
}
}
else
{
lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1633_; 
v___x_1629_ = lean_nat_add(v___x_1566_, v_size_1575_);
v___x_1630_ = lean_nat_add(v___x_1629_, v_size_1561_);
lean_dec(v_size_1561_);
v___x_1631_ = lean_nat_add(v___x_1629_, v_size_1587_);
lean_dec(v___x_1629_);
if (v_isShared_1586_ == 0)
{
lean_ctor_set(v___x_1585_, 4, v_l_1564_);
lean_ctor_set(v___x_1585_, 3, v_tree_1572_);
lean_ctor_set(v___x_1585_, 2, v_v_1574_);
lean_ctor_set(v___x_1585_, 1, v_k_1573_);
lean_ctor_set(v___x_1585_, 0, v___x_1631_);
v___x_1633_ = v___x_1585_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v___x_1631_);
lean_ctor_set(v_reuseFailAlloc_1637_, 1, v_k_1573_);
lean_ctor_set(v_reuseFailAlloc_1637_, 2, v_v_1574_);
lean_ctor_set(v_reuseFailAlloc_1637_, 3, v_tree_1572_);
lean_ctor_set(v_reuseFailAlloc_1637_, 4, v_l_1564_);
v___x_1633_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
lean_object* v___x_1635_; 
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 4, v_r_1565_);
lean_ctor_set(v___x_1569_, 3, v___x_1633_);
lean_ctor_set(v___x_1569_, 2, v_v_1563_);
lean_ctor_set(v___x_1569_, 1, v_k_1562_);
lean_ctor_set(v___x_1569_, 0, v___x_1630_);
v___x_1635_ = v___x_1569_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v___x_1630_);
lean_ctor_set(v_reuseFailAlloc_1636_, 1, v_k_1562_);
lean_ctor_set(v_reuseFailAlloc_1636_, 2, v_v_1563_);
lean_ctor_set(v_reuseFailAlloc_1636_, 3, v___x_1633_);
lean_ctor_set(v_reuseFailAlloc_1636_, 4, v_r_1565_);
v___x_1635_ = v_reuseFailAlloc_1636_;
goto v_reusejp_1634_;
}
v_reusejp_1634_:
{
return v___x_1635_;
}
}
}
}
}
}
else
{
lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1697_; 
lean_inc(v_r_1565_);
lean_inc(v_v_1563_);
lean_inc(v_k_1562_);
lean_inc(v_size_1561_);
v_isSharedCheck_1697_ = !lean_is_exclusive(v_r_1377_);
if (v_isSharedCheck_1697_ == 0)
{
lean_object* v_unused_1698_; lean_object* v_unused_1699_; lean_object* v_unused_1700_; lean_object* v_unused_1701_; lean_object* v_unused_1702_; 
v_unused_1698_ = lean_ctor_get(v_r_1377_, 4);
lean_dec(v_unused_1698_);
v_unused_1699_ = lean_ctor_get(v_r_1377_, 3);
lean_dec(v_unused_1699_);
v_unused_1700_ = lean_ctor_get(v_r_1377_, 2);
lean_dec(v_unused_1700_);
v_unused_1701_ = lean_ctor_get(v_r_1377_, 1);
lean_dec(v_unused_1701_);
v_unused_1702_ = lean_ctor_get(v_r_1377_, 0);
lean_dec(v_unused_1702_);
v___x_1645_ = v_r_1377_;
v_isShared_1646_ = v_isSharedCheck_1697_;
goto v_resetjp_1644_;
}
else
{
lean_dec(v_r_1377_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1697_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
if (!lean_is_scalar(v_l_1564_))
{
if (!lean_is_scalar(v_r_1565_))
{
lean_object* v_k_1647_; lean_object* v_v_1648_; lean_object* v_size_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1653_; 
lean_inc(v_tree_1572_);
v_k_1647_ = lean_ctor_get(v___x_1571_, 0);
lean_inc(v_k_1647_);
v_v_1648_ = lean_ctor_get(v___x_1571_, 1);
lean_inc(v_v_1648_);
lean_dec_ref(v___x_1571_);
v_size_1649_ = lean_ctor_get(v_l_1564_, 0);
v___x_1650_ = lean_nat_add(v___x_1566_, v_size_1561_);
lean_dec(v_size_1561_);
v___x_1651_ = lean_nat_add(v___x_1566_, v_size_1649_);
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 4, v_l_1564_);
lean_ctor_set(v___x_1645_, 3, v_tree_1572_);
lean_ctor_set(v___x_1645_, 2, v_v_1648_);
lean_ctor_set(v___x_1645_, 1, v_k_1647_);
lean_ctor_set(v___x_1645_, 0, v___x_1651_);
v___x_1653_ = v___x_1645_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v___x_1651_);
lean_ctor_set(v_reuseFailAlloc_1657_, 1, v_k_1647_);
lean_ctor_set(v_reuseFailAlloc_1657_, 2, v_v_1648_);
lean_ctor_set(v_reuseFailAlloc_1657_, 3, v_tree_1572_);
lean_ctor_set(v_reuseFailAlloc_1657_, 4, v_l_1564_);
v___x_1653_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
lean_object* v___x_1655_; 
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 4, v_r_1565_);
lean_ctor_set(v___x_1569_, 3, v___x_1653_);
lean_ctor_set(v___x_1569_, 2, v_v_1563_);
lean_ctor_set(v___x_1569_, 1, v_k_1562_);
lean_ctor_set(v___x_1569_, 0, v___x_1650_);
v___x_1655_ = v___x_1569_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1650_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v_k_1562_);
lean_ctor_set(v_reuseFailAlloc_1656_, 2, v_v_1563_);
lean_ctor_set(v_reuseFailAlloc_1656_, 3, v___x_1653_);
lean_ctor_set(v_reuseFailAlloc_1656_, 4, v_r_1565_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
else
{
lean_object* v_k_1658_; lean_object* v_v_1659_; lean_object* v_k_1660_; lean_object* v_v_1661_; lean_object* v___x_1663_; uint8_t v_isShared_1664_; uint8_t v_isSharedCheck_1675_; 
lean_dec(v_size_1561_);
v_k_1658_ = lean_ctor_get(v___x_1571_, 0);
lean_inc(v_k_1658_);
v_v_1659_ = lean_ctor_get(v___x_1571_, 1);
lean_inc(v_v_1659_);
lean_dec_ref(v___x_1571_);
v_k_1660_ = lean_ctor_get(v_l_1564_, 1);
v_v_1661_ = lean_ctor_get(v_l_1564_, 2);
v_isSharedCheck_1675_ = !lean_is_exclusive(v_l_1564_);
if (v_isSharedCheck_1675_ == 0)
{
lean_object* v_unused_1676_; lean_object* v_unused_1677_; lean_object* v_unused_1678_; 
v_unused_1676_ = lean_ctor_get(v_l_1564_, 4);
lean_dec(v_unused_1676_);
v_unused_1677_ = lean_ctor_get(v_l_1564_, 3);
lean_dec(v_unused_1677_);
v_unused_1678_ = lean_ctor_get(v_l_1564_, 0);
lean_dec(v_unused_1678_);
v___x_1663_ = v_l_1564_;
v_isShared_1664_ = v_isSharedCheck_1675_;
goto v_resetjp_1662_;
}
else
{
lean_inc(v_v_1661_);
lean_inc(v_k_1660_);
lean_dec(v_l_1564_);
v___x_1663_ = lean_box(0);
v_isShared_1664_ = v_isSharedCheck_1675_;
goto v_resetjp_1662_;
}
v_resetjp_1662_:
{
lean_object* v___x_1665_; lean_object* v___x_1667_; 
v___x_1665_ = lean_unsigned_to_nat(3u);
if (v_isShared_1664_ == 0)
{
lean_ctor_set(v___x_1663_, 4, v_r_1565_);
lean_ctor_set(v___x_1663_, 3, v_r_1565_);
lean_ctor_set(v___x_1663_, 2, v_v_1659_);
lean_ctor_set(v___x_1663_, 1, v_k_1658_);
lean_ctor_set(v___x_1663_, 0, v___x_1566_);
v___x_1667_ = v___x_1663_;
goto v_reusejp_1666_;
}
else
{
lean_object* v_reuseFailAlloc_1674_; 
v_reuseFailAlloc_1674_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1674_, 0, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1674_, 1, v_k_1658_);
lean_ctor_set(v_reuseFailAlloc_1674_, 2, v_v_1659_);
lean_ctor_set(v_reuseFailAlloc_1674_, 3, v_r_1565_);
lean_ctor_set(v_reuseFailAlloc_1674_, 4, v_r_1565_);
v___x_1667_ = v_reuseFailAlloc_1674_;
goto v_reusejp_1666_;
}
v_reusejp_1666_:
{
lean_object* v___x_1669_; 
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 3, v_r_1565_);
lean_ctor_set(v___x_1645_, 0, v___x_1566_);
v___x_1669_ = v___x_1645_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1673_, 1, v_k_1562_);
lean_ctor_set(v_reuseFailAlloc_1673_, 2, v_v_1563_);
lean_ctor_set(v_reuseFailAlloc_1673_, 3, v_r_1565_);
lean_ctor_set(v_reuseFailAlloc_1673_, 4, v_r_1565_);
v___x_1669_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
lean_object* v___x_1671_; 
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 4, v___x_1669_);
lean_ctor_set(v___x_1569_, 3, v___x_1667_);
lean_ctor_set(v___x_1569_, 2, v_v_1661_);
lean_ctor_set(v___x_1569_, 1, v_k_1660_);
lean_ctor_set(v___x_1569_, 0, v___x_1665_);
v___x_1671_ = v___x_1569_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v___x_1665_);
lean_ctor_set(v_reuseFailAlloc_1672_, 1, v_k_1660_);
lean_ctor_set(v_reuseFailAlloc_1672_, 2, v_v_1661_);
lean_ctor_set(v_reuseFailAlloc_1672_, 3, v___x_1667_);
lean_ctor_set(v_reuseFailAlloc_1672_, 4, v___x_1669_);
v___x_1671_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
return v___x_1671_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1565_))
{
lean_object* v_k_1679_; lean_object* v_v_1680_; lean_object* v___x_1681_; lean_object* v___x_1683_; 
lean_dec(v_size_1561_);
v_k_1679_ = lean_ctor_get(v___x_1571_, 0);
lean_inc(v_k_1679_);
v_v_1680_ = lean_ctor_get(v___x_1571_, 1);
lean_inc(v_v_1680_);
lean_dec_ref(v___x_1571_);
v___x_1681_ = lean_unsigned_to_nat(3u);
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 4, v_l_1564_);
lean_ctor_set(v___x_1645_, 2, v_v_1680_);
lean_ctor_set(v___x_1645_, 1, v_k_1679_);
lean_ctor_set(v___x_1645_, 0, v___x_1566_);
v___x_1683_ = v___x_1645_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1687_, 1, v_k_1679_);
lean_ctor_set(v_reuseFailAlloc_1687_, 2, v_v_1680_);
lean_ctor_set(v_reuseFailAlloc_1687_, 3, v_l_1564_);
lean_ctor_set(v_reuseFailAlloc_1687_, 4, v_l_1564_);
v___x_1683_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
lean_object* v___x_1685_; 
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 4, v_r_1565_);
lean_ctor_set(v___x_1569_, 3, v___x_1683_);
lean_ctor_set(v___x_1569_, 2, v_v_1563_);
lean_ctor_set(v___x_1569_, 1, v_k_1562_);
lean_ctor_set(v___x_1569_, 0, v___x_1681_);
v___x_1685_ = v___x_1569_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v___x_1681_);
lean_ctor_set(v_reuseFailAlloc_1686_, 1, v_k_1562_);
lean_ctor_set(v_reuseFailAlloc_1686_, 2, v_v_1563_);
lean_ctor_set(v_reuseFailAlloc_1686_, 3, v___x_1683_);
lean_ctor_set(v_reuseFailAlloc_1686_, 4, v_r_1565_);
v___x_1685_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
return v___x_1685_;
}
}
}
else
{
lean_object* v_k_1688_; lean_object* v_v_1689_; lean_object* v___x_1691_; 
v_k_1688_ = lean_ctor_get(v___x_1571_, 0);
lean_inc(v_k_1688_);
v_v_1689_ = lean_ctor_get(v___x_1571_, 1);
lean_inc(v_v_1689_);
lean_dec_ref(v___x_1571_);
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 3, v_r_1565_);
v___x_1691_ = v___x_1645_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_size_1561_);
lean_ctor_set(v_reuseFailAlloc_1696_, 1, v_k_1562_);
lean_ctor_set(v_reuseFailAlloc_1696_, 2, v_v_1563_);
lean_ctor_set(v_reuseFailAlloc_1696_, 3, v_r_1565_);
lean_ctor_set(v_reuseFailAlloc_1696_, 4, v_r_1565_);
v___x_1691_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
lean_object* v___x_1692_; lean_object* v___x_1694_; 
v___x_1692_ = lean_unsigned_to_nat(2u);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 4, v___x_1691_);
lean_ctor_set(v___x_1569_, 3, v_r_1565_);
lean_ctor_set(v___x_1569_, 2, v_v_1689_);
lean_ctor_set(v___x_1569_, 1, v_k_1688_);
lean_ctor_set(v___x_1569_, 0, v___x_1692_);
v___x_1694_ = v___x_1569_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v___x_1692_);
lean_ctor_set(v_reuseFailAlloc_1695_, 1, v_k_1688_);
lean_ctor_set(v_reuseFailAlloc_1695_, 2, v_v_1689_);
lean_ctor_set(v_reuseFailAlloc_1695_, 3, v_r_1565_);
lean_ctor_set(v_reuseFailAlloc_1695_, 4, v___x_1691_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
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
lean_object* v___x_1710_; uint8_t v_isShared_1711_; uint8_t v_isSharedCheck_1861_; 
lean_inc(v_r_1565_);
lean_inc(v_v_1563_);
lean_inc(v_k_1562_);
v_isSharedCheck_1861_ = !lean_is_exclusive(v_r_1377_);
if (v_isSharedCheck_1861_ == 0)
{
lean_object* v_unused_1862_; lean_object* v_unused_1863_; lean_object* v_unused_1864_; lean_object* v_unused_1865_; lean_object* v_unused_1866_; 
v_unused_1862_ = lean_ctor_get(v_r_1377_, 4);
lean_dec(v_unused_1862_);
v_unused_1863_ = lean_ctor_get(v_r_1377_, 3);
lean_dec(v_unused_1863_);
v_unused_1864_ = lean_ctor_get(v_r_1377_, 2);
lean_dec(v_unused_1864_);
v_unused_1865_ = lean_ctor_get(v_r_1377_, 1);
lean_dec(v_unused_1865_);
v_unused_1866_ = lean_ctor_get(v_r_1377_, 0);
lean_dec(v_unused_1866_);
v___x_1710_ = v_r_1377_;
v_isShared_1711_ = v_isSharedCheck_1861_;
goto v_resetjp_1709_;
}
else
{
lean_dec(v_r_1377_);
v___x_1710_ = lean_box(0);
v_isShared_1711_ = v_isSharedCheck_1861_;
goto v_resetjp_1709_;
}
v_resetjp_1709_:
{
lean_object* v___x_1712_; lean_object* v_tree_1713_; 
v___x_1712_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1562_, v_v_1563_, v_l_1564_, v_r_1565_);
v_tree_1713_ = lean_ctor_get(v___x_1712_, 2);
lean_inc(v_tree_1713_);
if (!lean_is_scalar(v_tree_1713_))
{
lean_object* v_k_1714_; lean_object* v_v_1715_; lean_object* v_size_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; uint8_t v___x_1719_; 
v_k_1714_ = lean_ctor_get(v___x_1712_, 0);
lean_inc(v_k_1714_);
v_v_1715_ = lean_ctor_get(v___x_1712_, 1);
lean_inc(v_v_1715_);
lean_dec_ref(v___x_1712_);
v_size_1716_ = lean_ctor_get(v_tree_1713_, 0);
v___x_1717_ = lean_unsigned_to_nat(3u);
v___x_1718_ = lean_nat_mul(v___x_1717_, v_size_1716_);
v___x_1719_ = lean_nat_dec_lt(v___x_1718_, v_size_1556_);
lean_dec(v___x_1718_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1723_; 
lean_dec(v_r_1560_);
v___x_1720_ = lean_nat_add(v___x_1566_, v_size_1556_);
v___x_1721_ = lean_nat_add(v___x_1720_, v_size_1716_);
lean_dec(v___x_1720_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 4, v_tree_1713_);
lean_ctor_set(v___x_1710_, 3, v_l_1376_);
lean_ctor_set(v___x_1710_, 2, v_v_1715_);
lean_ctor_set(v___x_1710_, 1, v_k_1714_);
lean_ctor_set(v___x_1710_, 0, v___x_1721_);
v___x_1723_ = v___x_1710_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v___x_1721_);
lean_ctor_set(v_reuseFailAlloc_1724_, 1, v_k_1714_);
lean_ctor_set(v_reuseFailAlloc_1724_, 2, v_v_1715_);
lean_ctor_set(v_reuseFailAlloc_1724_, 3, v_l_1376_);
lean_ctor_set(v_reuseFailAlloc_1724_, 4, v_tree_1713_);
v___x_1723_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
return v___x_1723_;
}
}
else
{
lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1790_; 
lean_inc(v_l_1559_);
lean_inc(v_v_1558_);
lean_inc(v_k_1557_);
lean_inc(v_size_1556_);
v_isSharedCheck_1790_ = !lean_is_exclusive(v_l_1376_);
if (v_isSharedCheck_1790_ == 0)
{
lean_object* v_unused_1791_; lean_object* v_unused_1792_; lean_object* v_unused_1793_; lean_object* v_unused_1794_; lean_object* v_unused_1795_; 
v_unused_1791_ = lean_ctor_get(v_l_1376_, 4);
lean_dec(v_unused_1791_);
v_unused_1792_ = lean_ctor_get(v_l_1376_, 3);
lean_dec(v_unused_1792_);
v_unused_1793_ = lean_ctor_get(v_l_1376_, 2);
lean_dec(v_unused_1793_);
v_unused_1794_ = lean_ctor_get(v_l_1376_, 1);
lean_dec(v_unused_1794_);
v_unused_1795_ = lean_ctor_get(v_l_1376_, 0);
lean_dec(v_unused_1795_);
v___x_1726_ = v_l_1376_;
v_isShared_1727_ = v_isSharedCheck_1790_;
goto v_resetjp_1725_;
}
else
{
lean_dec(v_l_1376_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1790_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
lean_object* v_size_1728_; lean_object* v_size_1729_; lean_object* v_k_1730_; lean_object* v_v_1731_; lean_object* v_l_1732_; lean_object* v_r_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; uint8_t v___x_1736_; 
v_size_1728_ = lean_ctor_get(v_l_1559_, 0);
v_size_1729_ = lean_ctor_get(v_r_1560_, 0);
v_k_1730_ = lean_ctor_get(v_r_1560_, 1);
v_v_1731_ = lean_ctor_get(v_r_1560_, 2);
v_l_1732_ = lean_ctor_get(v_r_1560_, 3);
v_r_1733_ = lean_ctor_get(v_r_1560_, 4);
v___x_1734_ = lean_unsigned_to_nat(2u);
v___x_1735_ = lean_nat_mul(v___x_1734_, v_size_1728_);
v___x_1736_ = lean_nat_dec_lt(v_size_1729_, v___x_1735_);
lean_dec(v___x_1735_);
if (v___x_1736_ == 0)
{
lean_object* v___x_1738_; uint8_t v_isShared_1739_; uint8_t v_isSharedCheck_1774_; 
lean_inc(v_r_1733_);
lean_inc(v_l_1732_);
lean_inc(v_v_1731_);
lean_inc(v_k_1730_);
lean_del_object(v___x_1726_);
v_isSharedCheck_1774_ = !lean_is_exclusive(v_r_1560_);
if (v_isSharedCheck_1774_ == 0)
{
lean_object* v_unused_1775_; lean_object* v_unused_1776_; lean_object* v_unused_1777_; lean_object* v_unused_1778_; lean_object* v_unused_1779_; 
v_unused_1775_ = lean_ctor_get(v_r_1560_, 4);
lean_dec(v_unused_1775_);
v_unused_1776_ = lean_ctor_get(v_r_1560_, 3);
lean_dec(v_unused_1776_);
v_unused_1777_ = lean_ctor_get(v_r_1560_, 2);
lean_dec(v_unused_1777_);
v_unused_1778_ = lean_ctor_get(v_r_1560_, 1);
lean_dec(v_unused_1778_);
v_unused_1779_ = lean_ctor_get(v_r_1560_, 0);
lean_dec(v_unused_1779_);
v___x_1738_ = v_r_1560_;
v_isShared_1739_ = v_isSharedCheck_1774_;
goto v_resetjp_1737_;
}
else
{
lean_dec(v_r_1560_);
v___x_1738_ = lean_box(0);
v_isShared_1739_ = v_isSharedCheck_1774_;
goto v_resetjp_1737_;
}
v_resetjp_1737_:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___y_1743_; lean_object* v___y_1744_; lean_object* v___y_1745_; lean_object* v___x_1762_; lean_object* v___y_1764_; 
v___x_1740_ = lean_nat_add(v___x_1566_, v_size_1556_);
lean_dec(v_size_1556_);
v___x_1741_ = lean_nat_add(v___x_1740_, v_size_1716_);
lean_dec(v___x_1740_);
v___x_1762_ = lean_nat_add(v___x_1566_, v_size_1728_);
if (!lean_is_scalar(v_l_1732_))
{
lean_object* v_size_1772_; 
v_size_1772_ = lean_ctor_get(v_l_1732_, 0);
lean_inc(v_size_1772_);
v___y_1764_ = v_size_1772_;
goto v___jp_1763_;
}
else
{
lean_object* v___x_1773_; 
v___x_1773_ = lean_unsigned_to_nat(0u);
v___y_1764_ = v___x_1773_;
goto v___jp_1763_;
}
v___jp_1742_:
{
lean_object* v___x_1746_; lean_object* v___x_1748_; 
v___x_1746_ = lean_nat_add(v___y_1743_, v___y_1745_);
lean_dec(v___y_1745_);
lean_dec(v___y_1743_);
lean_inc_ref(v_tree_1713_);
if (v_isShared_1739_ == 0)
{
lean_ctor_set(v___x_1738_, 4, v_tree_1713_);
lean_ctor_set(v___x_1738_, 3, v_r_1733_);
lean_ctor_set(v___x_1738_, 2, v_v_1715_);
lean_ctor_set(v___x_1738_, 1, v_k_1714_);
lean_ctor_set(v___x_1738_, 0, v___x_1746_);
v___x_1748_ = v___x_1738_;
goto v_reusejp_1747_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v___x_1746_);
lean_ctor_set(v_reuseFailAlloc_1761_, 1, v_k_1714_);
lean_ctor_set(v_reuseFailAlloc_1761_, 2, v_v_1715_);
lean_ctor_set(v_reuseFailAlloc_1761_, 3, v_r_1733_);
lean_ctor_set(v_reuseFailAlloc_1761_, 4, v_tree_1713_);
v___x_1748_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1747_;
}
v_reusejp_1747_:
{
lean_object* v___x_1750_; uint8_t v_isShared_1751_; uint8_t v_isSharedCheck_1755_; 
v_isSharedCheck_1755_ = !lean_is_exclusive(v_tree_1713_);
if (v_isSharedCheck_1755_ == 0)
{
lean_object* v_unused_1756_; lean_object* v_unused_1757_; lean_object* v_unused_1758_; lean_object* v_unused_1759_; lean_object* v_unused_1760_; 
v_unused_1756_ = lean_ctor_get(v_tree_1713_, 4);
lean_dec(v_unused_1756_);
v_unused_1757_ = lean_ctor_get(v_tree_1713_, 3);
lean_dec(v_unused_1757_);
v_unused_1758_ = lean_ctor_get(v_tree_1713_, 2);
lean_dec(v_unused_1758_);
v_unused_1759_ = lean_ctor_get(v_tree_1713_, 1);
lean_dec(v_unused_1759_);
v_unused_1760_ = lean_ctor_get(v_tree_1713_, 0);
lean_dec(v_unused_1760_);
v___x_1750_ = v_tree_1713_;
v_isShared_1751_ = v_isSharedCheck_1755_;
goto v_resetjp_1749_;
}
else
{
lean_dec(v_tree_1713_);
v___x_1750_ = lean_box(0);
v_isShared_1751_ = v_isSharedCheck_1755_;
goto v_resetjp_1749_;
}
v_resetjp_1749_:
{
lean_object* v___x_1753_; 
if (v_isShared_1751_ == 0)
{
lean_ctor_set(v___x_1750_, 4, v___x_1748_);
lean_ctor_set(v___x_1750_, 3, v___y_1744_);
lean_ctor_set(v___x_1750_, 2, v_v_1731_);
lean_ctor_set(v___x_1750_, 1, v_k_1730_);
lean_ctor_set(v___x_1750_, 0, v___x_1741_);
v___x_1753_ = v___x_1750_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1754_; 
v_reuseFailAlloc_1754_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1754_, 0, v___x_1741_);
lean_ctor_set(v_reuseFailAlloc_1754_, 1, v_k_1730_);
lean_ctor_set(v_reuseFailAlloc_1754_, 2, v_v_1731_);
lean_ctor_set(v_reuseFailAlloc_1754_, 3, v___y_1744_);
lean_ctor_set(v_reuseFailAlloc_1754_, 4, v___x_1748_);
v___x_1753_ = v_reuseFailAlloc_1754_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
return v___x_1753_;
}
}
}
}
v___jp_1763_:
{
lean_object* v___x_1765_; lean_object* v___x_1767_; 
v___x_1765_ = lean_nat_add(v___x_1762_, v___y_1764_);
lean_dec(v___y_1764_);
lean_dec(v___x_1762_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 4, v_l_1732_);
lean_ctor_set(v___x_1710_, 3, v_l_1559_);
lean_ctor_set(v___x_1710_, 2, v_v_1558_);
lean_ctor_set(v___x_1710_, 1, v_k_1557_);
lean_ctor_set(v___x_1710_, 0, v___x_1765_);
v___x_1767_ = v___x_1710_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v___x_1765_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v_k_1557_);
lean_ctor_set(v_reuseFailAlloc_1771_, 2, v_v_1558_);
lean_ctor_set(v_reuseFailAlloc_1771_, 3, v_l_1559_);
lean_ctor_set(v_reuseFailAlloc_1771_, 4, v_l_1732_);
v___x_1767_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
lean_object* v___x_1768_; 
v___x_1768_ = lean_nat_add(v___x_1566_, v_size_1716_);
if (!lean_is_scalar(v_r_1733_))
{
lean_object* v_size_1769_; 
v_size_1769_ = lean_ctor_get(v_r_1733_, 0);
lean_inc(v_size_1769_);
v___y_1743_ = v___x_1768_;
v___y_1744_ = v___x_1767_;
v___y_1745_ = v_size_1769_;
goto v___jp_1742_;
}
else
{
lean_object* v___x_1770_; 
v___x_1770_ = lean_unsigned_to_nat(0u);
v___y_1743_ = v___x_1768_;
v___y_1744_ = v___x_1767_;
v___y_1745_ = v___x_1770_;
goto v___jp_1742_;
}
}
}
}
}
else
{
lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1785_; 
v___x_1780_ = lean_nat_add(v___x_1566_, v_size_1556_);
lean_dec(v_size_1556_);
v___x_1781_ = lean_nat_add(v___x_1780_, v_size_1716_);
lean_dec(v___x_1780_);
v___x_1782_ = lean_nat_add(v___x_1566_, v_size_1716_);
v___x_1783_ = lean_nat_add(v___x_1782_, v_size_1729_);
lean_dec(v___x_1782_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 4, v_tree_1713_);
lean_ctor_set(v___x_1710_, 3, v_r_1560_);
lean_ctor_set(v___x_1710_, 2, v_v_1715_);
lean_ctor_set(v___x_1710_, 1, v_k_1714_);
lean_ctor_set(v___x_1710_, 0, v___x_1783_);
v___x_1785_ = v___x_1710_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v___x_1783_);
lean_ctor_set(v_reuseFailAlloc_1789_, 1, v_k_1714_);
lean_ctor_set(v_reuseFailAlloc_1789_, 2, v_v_1715_);
lean_ctor_set(v_reuseFailAlloc_1789_, 3, v_r_1560_);
lean_ctor_set(v_reuseFailAlloc_1789_, 4, v_tree_1713_);
v___x_1785_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
lean_object* v___x_1787_; 
if (v_isShared_1727_ == 0)
{
lean_ctor_set(v___x_1726_, 4, v___x_1785_);
lean_ctor_set(v___x_1726_, 0, v___x_1781_);
v___x_1787_ = v___x_1726_;
goto v_reusejp_1786_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v___x_1781_);
lean_ctor_set(v_reuseFailAlloc_1788_, 1, v_k_1557_);
lean_ctor_set(v_reuseFailAlloc_1788_, 2, v_v_1558_);
lean_ctor_set(v_reuseFailAlloc_1788_, 3, v_l_1559_);
lean_ctor_set(v_reuseFailAlloc_1788_, 4, v___x_1785_);
v___x_1787_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1786_;
}
v_reusejp_1786_:
{
return v___x_1787_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_1559_))
{
lean_object* v___x_1797_; uint8_t v_isShared_1798_; uint8_t v_isSharedCheck_1819_; 
lean_inc_ref(v_l_1559_);
lean_inc(v_v_1558_);
lean_inc(v_k_1557_);
lean_inc(v_size_1556_);
v_isSharedCheck_1819_ = !lean_is_exclusive(v_l_1376_);
if (v_isSharedCheck_1819_ == 0)
{
lean_object* v_unused_1820_; lean_object* v_unused_1821_; lean_object* v_unused_1822_; lean_object* v_unused_1823_; lean_object* v_unused_1824_; 
v_unused_1820_ = lean_ctor_get(v_l_1376_, 4);
lean_dec(v_unused_1820_);
v_unused_1821_ = lean_ctor_get(v_l_1376_, 3);
lean_dec(v_unused_1821_);
v_unused_1822_ = lean_ctor_get(v_l_1376_, 2);
lean_dec(v_unused_1822_);
v_unused_1823_ = lean_ctor_get(v_l_1376_, 1);
lean_dec(v_unused_1823_);
v_unused_1824_ = lean_ctor_get(v_l_1376_, 0);
lean_dec(v_unused_1824_);
v___x_1797_ = v_l_1376_;
v_isShared_1798_ = v_isSharedCheck_1819_;
goto v_resetjp_1796_;
}
else
{
lean_dec(v_l_1376_);
v___x_1797_ = lean_box(0);
v_isShared_1798_ = v_isSharedCheck_1819_;
goto v_resetjp_1796_;
}
v_resetjp_1796_:
{
if (!lean_is_scalar(v_r_1560_))
{
lean_object* v_k_1799_; lean_object* v_v_1800_; lean_object* v_size_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1805_; 
v_k_1799_ = lean_ctor_get(v___x_1712_, 0);
lean_inc(v_k_1799_);
v_v_1800_ = lean_ctor_get(v___x_1712_, 1);
lean_inc(v_v_1800_);
lean_dec_ref(v___x_1712_);
v_size_1801_ = lean_ctor_get(v_r_1560_, 0);
v___x_1802_ = lean_nat_add(v___x_1566_, v_size_1556_);
lean_dec(v_size_1556_);
v___x_1803_ = lean_nat_add(v___x_1566_, v_size_1801_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 4, v_tree_1713_);
lean_ctor_set(v___x_1710_, 3, v_r_1560_);
lean_ctor_set(v___x_1710_, 2, v_v_1800_);
lean_ctor_set(v___x_1710_, 1, v_k_1799_);
lean_ctor_set(v___x_1710_, 0, v___x_1803_);
v___x_1805_ = v___x_1710_;
goto v_reusejp_1804_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v___x_1803_);
lean_ctor_set(v_reuseFailAlloc_1809_, 1, v_k_1799_);
lean_ctor_set(v_reuseFailAlloc_1809_, 2, v_v_1800_);
lean_ctor_set(v_reuseFailAlloc_1809_, 3, v_r_1560_);
lean_ctor_set(v_reuseFailAlloc_1809_, 4, v_tree_1713_);
v___x_1805_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1804_;
}
v_reusejp_1804_:
{
lean_object* v___x_1807_; 
if (v_isShared_1798_ == 0)
{
lean_ctor_set(v___x_1797_, 4, v___x_1805_);
lean_ctor_set(v___x_1797_, 0, v___x_1802_);
v___x_1807_ = v___x_1797_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v___x_1802_);
lean_ctor_set(v_reuseFailAlloc_1808_, 1, v_k_1557_);
lean_ctor_set(v_reuseFailAlloc_1808_, 2, v_v_1558_);
lean_ctor_set(v_reuseFailAlloc_1808_, 3, v_l_1559_);
lean_ctor_set(v_reuseFailAlloc_1808_, 4, v___x_1805_);
v___x_1807_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
return v___x_1807_;
}
}
}
else
{
lean_object* v_k_1810_; lean_object* v_v_1811_; lean_object* v___x_1812_; lean_object* v___x_1814_; 
lean_dec(v_size_1556_);
v_k_1810_ = lean_ctor_get(v___x_1712_, 0);
lean_inc(v_k_1810_);
v_v_1811_ = lean_ctor_get(v___x_1712_, 1);
lean_inc(v_v_1811_);
lean_dec_ref(v___x_1712_);
v___x_1812_ = lean_unsigned_to_nat(3u);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 4, v_r_1560_);
lean_ctor_set(v___x_1710_, 3, v_r_1560_);
lean_ctor_set(v___x_1710_, 2, v_v_1811_);
lean_ctor_set(v___x_1710_, 1, v_k_1810_);
lean_ctor_set(v___x_1710_, 0, v___x_1566_);
v___x_1814_ = v___x_1710_;
goto v_reusejp_1813_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1818_, 1, v_k_1810_);
lean_ctor_set(v_reuseFailAlloc_1818_, 2, v_v_1811_);
lean_ctor_set(v_reuseFailAlloc_1818_, 3, v_r_1560_);
lean_ctor_set(v_reuseFailAlloc_1818_, 4, v_r_1560_);
v___x_1814_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1813_;
}
v_reusejp_1813_:
{
lean_object* v___x_1816_; 
if (v_isShared_1798_ == 0)
{
lean_ctor_set(v___x_1797_, 4, v___x_1814_);
lean_ctor_set(v___x_1797_, 0, v___x_1812_);
v___x_1816_ = v___x_1797_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v___x_1812_);
lean_ctor_set(v_reuseFailAlloc_1817_, 1, v_k_1557_);
lean_ctor_set(v_reuseFailAlloc_1817_, 2, v_v_1558_);
lean_ctor_set(v_reuseFailAlloc_1817_, 3, v_l_1559_);
lean_ctor_set(v_reuseFailAlloc_1817_, 4, v___x_1814_);
v___x_1816_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
return v___x_1816_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_1560_))
{
lean_object* v___x_1826_; uint8_t v_isShared_1827_; uint8_t v_isSharedCheck_1849_; 
lean_inc(v_l_1559_);
lean_inc(v_v_1558_);
lean_inc(v_k_1557_);
v_isSharedCheck_1849_ = !lean_is_exclusive(v_l_1376_);
if (v_isSharedCheck_1849_ == 0)
{
lean_object* v_unused_1850_; lean_object* v_unused_1851_; lean_object* v_unused_1852_; lean_object* v_unused_1853_; lean_object* v_unused_1854_; 
v_unused_1850_ = lean_ctor_get(v_l_1376_, 4);
lean_dec(v_unused_1850_);
v_unused_1851_ = lean_ctor_get(v_l_1376_, 3);
lean_dec(v_unused_1851_);
v_unused_1852_ = lean_ctor_get(v_l_1376_, 2);
lean_dec(v_unused_1852_);
v_unused_1853_ = lean_ctor_get(v_l_1376_, 1);
lean_dec(v_unused_1853_);
v_unused_1854_ = lean_ctor_get(v_l_1376_, 0);
lean_dec(v_unused_1854_);
v___x_1826_ = v_l_1376_;
v_isShared_1827_ = v_isSharedCheck_1849_;
goto v_resetjp_1825_;
}
else
{
lean_dec(v_l_1376_);
v___x_1826_ = lean_box(0);
v_isShared_1827_ = v_isSharedCheck_1849_;
goto v_resetjp_1825_;
}
v_resetjp_1825_:
{
lean_object* v_k_1828_; lean_object* v_v_1829_; lean_object* v_k_1830_; lean_object* v_v_1831_; lean_object* v___x_1833_; uint8_t v_isShared_1834_; uint8_t v_isSharedCheck_1845_; 
v_k_1828_ = lean_ctor_get(v___x_1712_, 0);
lean_inc(v_k_1828_);
v_v_1829_ = lean_ctor_get(v___x_1712_, 1);
lean_inc(v_v_1829_);
lean_dec_ref(v___x_1712_);
v_k_1830_ = lean_ctor_get(v_r_1560_, 1);
v_v_1831_ = lean_ctor_get(v_r_1560_, 2);
v_isSharedCheck_1845_ = !lean_is_exclusive(v_r_1560_);
if (v_isSharedCheck_1845_ == 0)
{
lean_object* v_unused_1846_; lean_object* v_unused_1847_; lean_object* v_unused_1848_; 
v_unused_1846_ = lean_ctor_get(v_r_1560_, 4);
lean_dec(v_unused_1846_);
v_unused_1847_ = lean_ctor_get(v_r_1560_, 3);
lean_dec(v_unused_1847_);
v_unused_1848_ = lean_ctor_get(v_r_1560_, 0);
lean_dec(v_unused_1848_);
v___x_1833_ = v_r_1560_;
v_isShared_1834_ = v_isSharedCheck_1845_;
goto v_resetjp_1832_;
}
else
{
lean_inc(v_v_1831_);
lean_inc(v_k_1830_);
lean_dec(v_r_1560_);
v___x_1833_ = lean_box(0);
v_isShared_1834_ = v_isSharedCheck_1845_;
goto v_resetjp_1832_;
}
v_resetjp_1832_:
{
lean_object* v___x_1835_; lean_object* v___x_1837_; 
v___x_1835_ = lean_unsigned_to_nat(3u);
if (v_isShared_1834_ == 0)
{
lean_ctor_set(v___x_1833_, 4, v_l_1559_);
lean_ctor_set(v___x_1833_, 3, v_l_1559_);
lean_ctor_set(v___x_1833_, 2, v_v_1558_);
lean_ctor_set(v___x_1833_, 1, v_k_1557_);
lean_ctor_set(v___x_1833_, 0, v___x_1566_);
v___x_1837_ = v___x_1833_;
goto v_reusejp_1836_;
}
else
{
lean_object* v_reuseFailAlloc_1844_; 
v_reuseFailAlloc_1844_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1844_, 0, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1844_, 1, v_k_1557_);
lean_ctor_set(v_reuseFailAlloc_1844_, 2, v_v_1558_);
lean_ctor_set(v_reuseFailAlloc_1844_, 3, v_l_1559_);
lean_ctor_set(v_reuseFailAlloc_1844_, 4, v_l_1559_);
v___x_1837_ = v_reuseFailAlloc_1844_;
goto v_reusejp_1836_;
}
v_reusejp_1836_:
{
lean_object* v___x_1839_; 
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 4, v_l_1559_);
lean_ctor_set(v___x_1710_, 3, v_l_1559_);
lean_ctor_set(v___x_1710_, 2, v_v_1829_);
lean_ctor_set(v___x_1710_, 1, v_k_1828_);
lean_ctor_set(v___x_1710_, 0, v___x_1566_);
v___x_1839_ = v___x_1710_;
goto v_reusejp_1838_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1843_, 1, v_k_1828_);
lean_ctor_set(v_reuseFailAlloc_1843_, 2, v_v_1829_);
lean_ctor_set(v_reuseFailAlloc_1843_, 3, v_l_1559_);
lean_ctor_set(v_reuseFailAlloc_1843_, 4, v_l_1559_);
v___x_1839_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1838_;
}
v_reusejp_1838_:
{
lean_object* v___x_1841_; 
if (v_isShared_1827_ == 0)
{
lean_ctor_set(v___x_1826_, 4, v___x_1839_);
lean_ctor_set(v___x_1826_, 3, v___x_1837_);
lean_ctor_set(v___x_1826_, 2, v_v_1831_);
lean_ctor_set(v___x_1826_, 1, v_k_1830_);
lean_ctor_set(v___x_1826_, 0, v___x_1835_);
v___x_1841_ = v___x_1826_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v___x_1835_);
lean_ctor_set(v_reuseFailAlloc_1842_, 1, v_k_1830_);
lean_ctor_set(v_reuseFailAlloc_1842_, 2, v_v_1831_);
lean_ctor_set(v_reuseFailAlloc_1842_, 3, v___x_1837_);
lean_ctor_set(v_reuseFailAlloc_1842_, 4, v___x_1839_);
v___x_1841_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
return v___x_1841_;
}
}
}
}
}
}
else
{
lean_object* v_k_1855_; lean_object* v_v_1856_; lean_object* v___x_1857_; lean_object* v___x_1859_; 
v_k_1855_ = lean_ctor_get(v___x_1712_, 0);
lean_inc(v_k_1855_);
v_v_1856_ = lean_ctor_get(v___x_1712_, 1);
lean_inc(v_v_1856_);
lean_dec_ref(v___x_1712_);
v___x_1857_ = lean_unsigned_to_nat(2u);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 4, v_r_1560_);
lean_ctor_set(v___x_1710_, 3, v_l_1376_);
lean_ctor_set(v___x_1710_, 2, v_v_1856_);
lean_ctor_set(v___x_1710_, 1, v_k_1855_);
lean_ctor_set(v___x_1710_, 0, v___x_1857_);
v___x_1859_ = v___x_1710_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v___x_1857_);
lean_ctor_set(v_reuseFailAlloc_1860_, 1, v_k_1855_);
lean_ctor_set(v_reuseFailAlloc_1860_, 2, v_v_1856_);
lean_ctor_set(v_reuseFailAlloc_1860_, 3, v_l_1376_);
lean_ctor_set(v_reuseFailAlloc_1860_, 4, v_r_1560_);
v___x_1859_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
return v___x_1859_;
}
}
}
}
}
}
}
else
{
return v_l_1376_;
}
}
else
{
return v_r_1377_;
}
}
default: 
{
lean_object* v_impl_1867_; lean_object* v___x_1868_; 
v_impl_1867_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_1372_, v_r_1377_);
v___x_1868_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_1867_))
{
if (!lean_is_scalar(v_l_1376_))
{
lean_object* v_size_1869_; lean_object* v_size_1870_; lean_object* v_k_1871_; lean_object* v_v_1872_; lean_object* v_l_1873_; lean_object* v_r_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; uint8_t v___x_1877_; 
v_size_1869_ = lean_ctor_get(v_impl_1867_, 0);
v_size_1870_ = lean_ctor_get(v_l_1376_, 0);
v_k_1871_ = lean_ctor_get(v_l_1376_, 1);
v_v_1872_ = lean_ctor_get(v_l_1376_, 2);
v_l_1873_ = lean_ctor_get(v_l_1376_, 3);
v_r_1874_ = lean_ctor_get(v_l_1376_, 4);
lean_inc(v_r_1874_);
v___x_1875_ = lean_unsigned_to_nat(3u);
v___x_1876_ = lean_nat_mul(v___x_1875_, v_size_1869_);
v___x_1877_ = lean_nat_dec_lt(v___x_1876_, v_size_1870_);
lean_dec(v___x_1876_);
if (v___x_1877_ == 0)
{
lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1881_; 
lean_dec(v_r_1874_);
v___x_1878_ = lean_nat_add(v___x_1868_, v_size_1870_);
v___x_1879_ = lean_nat_add(v___x_1878_, v_size_1869_);
lean_dec(v___x_1878_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_impl_1867_);
lean_ctor_set(v___x_1379_, 0, v___x_1879_);
v___x_1881_ = v___x_1379_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v___x_1879_);
lean_ctor_set(v_reuseFailAlloc_1882_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1882_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1882_, 3, v_l_1376_);
lean_ctor_set(v_reuseFailAlloc_1882_, 4, v_impl_1867_);
v___x_1881_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
return v___x_1881_;
}
}
else
{
lean_object* v___x_1884_; uint8_t v_isShared_1885_; uint8_t v_isSharedCheck_1948_; 
lean_inc(v_l_1873_);
lean_inc(v_v_1872_);
lean_inc(v_k_1871_);
lean_inc(v_size_1870_);
v_isSharedCheck_1948_ = !lean_is_exclusive(v_l_1376_);
if (v_isSharedCheck_1948_ == 0)
{
lean_object* v_unused_1949_; lean_object* v_unused_1950_; lean_object* v_unused_1951_; lean_object* v_unused_1952_; lean_object* v_unused_1953_; 
v_unused_1949_ = lean_ctor_get(v_l_1376_, 4);
lean_dec(v_unused_1949_);
v_unused_1950_ = lean_ctor_get(v_l_1376_, 3);
lean_dec(v_unused_1950_);
v_unused_1951_ = lean_ctor_get(v_l_1376_, 2);
lean_dec(v_unused_1951_);
v_unused_1952_ = lean_ctor_get(v_l_1376_, 1);
lean_dec(v_unused_1952_);
v_unused_1953_ = lean_ctor_get(v_l_1376_, 0);
lean_dec(v_unused_1953_);
v___x_1884_ = v_l_1376_;
v_isShared_1885_ = v_isSharedCheck_1948_;
goto v_resetjp_1883_;
}
else
{
lean_dec(v_l_1376_);
v___x_1884_ = lean_box(0);
v_isShared_1885_ = v_isSharedCheck_1948_;
goto v_resetjp_1883_;
}
v_resetjp_1883_:
{
lean_object* v_size_1886_; lean_object* v_size_1887_; lean_object* v_k_1888_; lean_object* v_v_1889_; lean_object* v_l_1890_; lean_object* v_r_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; uint8_t v___x_1894_; 
v_size_1886_ = lean_ctor_get(v_l_1873_, 0);
v_size_1887_ = lean_ctor_get(v_r_1874_, 0);
v_k_1888_ = lean_ctor_get(v_r_1874_, 1);
v_v_1889_ = lean_ctor_get(v_r_1874_, 2);
v_l_1890_ = lean_ctor_get(v_r_1874_, 3);
v_r_1891_ = lean_ctor_get(v_r_1874_, 4);
v___x_1892_ = lean_unsigned_to_nat(2u);
v___x_1893_ = lean_nat_mul(v___x_1892_, v_size_1886_);
v___x_1894_ = lean_nat_dec_lt(v_size_1887_, v___x_1893_);
lean_dec(v___x_1893_);
if (v___x_1894_ == 0)
{
lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1923_; 
lean_inc(v_r_1891_);
lean_inc(v_l_1890_);
lean_inc(v_v_1889_);
lean_inc(v_k_1888_);
v_isSharedCheck_1923_ = !lean_is_exclusive(v_r_1874_);
if (v_isSharedCheck_1923_ == 0)
{
lean_object* v_unused_1924_; lean_object* v_unused_1925_; lean_object* v_unused_1926_; lean_object* v_unused_1927_; lean_object* v_unused_1928_; 
v_unused_1924_ = lean_ctor_get(v_r_1874_, 4);
lean_dec(v_unused_1924_);
v_unused_1925_ = lean_ctor_get(v_r_1874_, 3);
lean_dec(v_unused_1925_);
v_unused_1926_ = lean_ctor_get(v_r_1874_, 2);
lean_dec(v_unused_1926_);
v_unused_1927_ = lean_ctor_get(v_r_1874_, 1);
lean_dec(v_unused_1927_);
v_unused_1928_ = lean_ctor_get(v_r_1874_, 0);
lean_dec(v_unused_1928_);
v___x_1896_ = v_r_1874_;
v_isShared_1897_ = v_isSharedCheck_1923_;
goto v_resetjp_1895_;
}
else
{
lean_dec(v_r_1874_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1923_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___y_1901_; lean_object* v___y_1902_; lean_object* v___y_1903_; lean_object* v___x_1911_; lean_object* v___y_1913_; 
v___x_1898_ = lean_nat_add(v___x_1868_, v_size_1870_);
lean_dec(v_size_1870_);
v___x_1899_ = lean_nat_add(v___x_1898_, v_size_1869_);
lean_dec(v___x_1898_);
v___x_1911_ = lean_nat_add(v___x_1868_, v_size_1886_);
if (!lean_is_scalar(v_l_1890_))
{
lean_object* v_size_1921_; 
v_size_1921_ = lean_ctor_get(v_l_1890_, 0);
lean_inc(v_size_1921_);
v___y_1913_ = v_size_1921_;
goto v___jp_1912_;
}
else
{
lean_object* v___x_1922_; 
v___x_1922_ = lean_unsigned_to_nat(0u);
v___y_1913_ = v___x_1922_;
goto v___jp_1912_;
}
v___jp_1900_:
{
lean_object* v___x_1904_; lean_object* v___x_1906_; 
v___x_1904_ = lean_nat_add(v___y_1901_, v___y_1903_);
lean_dec(v___y_1903_);
lean_dec(v___y_1901_);
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 4, v_impl_1867_);
lean_ctor_set(v___x_1896_, 3, v_r_1891_);
lean_ctor_set(v___x_1896_, 2, v_v_1375_);
lean_ctor_set(v___x_1896_, 1, v_k_1374_);
lean_ctor_set(v___x_1896_, 0, v___x_1904_);
v___x_1906_ = v___x_1896_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1910_; 
v_reuseFailAlloc_1910_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1910_, 0, v___x_1904_);
lean_ctor_set(v_reuseFailAlloc_1910_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1910_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1910_, 3, v_r_1891_);
lean_ctor_set(v_reuseFailAlloc_1910_, 4, v_impl_1867_);
v___x_1906_ = v_reuseFailAlloc_1910_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
lean_object* v___x_1908_; 
if (v_isShared_1885_ == 0)
{
lean_ctor_set(v___x_1884_, 4, v___x_1906_);
lean_ctor_set(v___x_1884_, 3, v___y_1902_);
lean_ctor_set(v___x_1884_, 2, v_v_1889_);
lean_ctor_set(v___x_1884_, 1, v_k_1888_);
lean_ctor_set(v___x_1884_, 0, v___x_1899_);
v___x_1908_ = v___x_1884_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v___x_1899_);
lean_ctor_set(v_reuseFailAlloc_1909_, 1, v_k_1888_);
lean_ctor_set(v_reuseFailAlloc_1909_, 2, v_v_1889_);
lean_ctor_set(v_reuseFailAlloc_1909_, 3, v___y_1902_);
lean_ctor_set(v_reuseFailAlloc_1909_, 4, v___x_1906_);
v___x_1908_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
return v___x_1908_;
}
}
}
v___jp_1912_:
{
lean_object* v___x_1914_; lean_object* v___x_1916_; 
v___x_1914_ = lean_nat_add(v___x_1911_, v___y_1913_);
lean_dec(v___y_1913_);
lean_dec(v___x_1911_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_l_1890_);
lean_ctor_set(v___x_1379_, 3, v_l_1873_);
lean_ctor_set(v___x_1379_, 2, v_v_1872_);
lean_ctor_set(v___x_1379_, 1, v_k_1871_);
lean_ctor_set(v___x_1379_, 0, v___x_1914_);
v___x_1916_ = v___x_1379_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v___x_1914_);
lean_ctor_set(v_reuseFailAlloc_1920_, 1, v_k_1871_);
lean_ctor_set(v_reuseFailAlloc_1920_, 2, v_v_1872_);
lean_ctor_set(v_reuseFailAlloc_1920_, 3, v_l_1873_);
lean_ctor_set(v_reuseFailAlloc_1920_, 4, v_l_1890_);
v___x_1916_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
lean_object* v___x_1917_; 
v___x_1917_ = lean_nat_add(v___x_1868_, v_size_1869_);
if (!lean_is_scalar(v_r_1891_))
{
lean_object* v_size_1918_; 
v_size_1918_ = lean_ctor_get(v_r_1891_, 0);
lean_inc(v_size_1918_);
v___y_1901_ = v___x_1917_;
v___y_1902_ = v___x_1916_;
v___y_1903_ = v_size_1918_;
goto v___jp_1900_;
}
else
{
lean_object* v___x_1919_; 
v___x_1919_ = lean_unsigned_to_nat(0u);
v___y_1901_ = v___x_1917_;
v___y_1902_ = v___x_1916_;
v___y_1903_ = v___x_1919_;
goto v___jp_1900_;
}
}
}
}
}
else
{
lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1934_; 
lean_del_object(v___x_1379_);
v___x_1929_ = lean_nat_add(v___x_1868_, v_size_1870_);
lean_dec(v_size_1870_);
v___x_1930_ = lean_nat_add(v___x_1929_, v_size_1869_);
lean_dec(v___x_1929_);
v___x_1931_ = lean_nat_add(v___x_1868_, v_size_1869_);
v___x_1932_ = lean_nat_add(v___x_1931_, v_size_1887_);
lean_dec(v___x_1931_);
lean_inc_ref(v_impl_1867_);
if (v_isShared_1885_ == 0)
{
lean_ctor_set(v___x_1884_, 4, v_impl_1867_);
lean_ctor_set(v___x_1884_, 3, v_r_1874_);
lean_ctor_set(v___x_1884_, 2, v_v_1375_);
lean_ctor_set(v___x_1884_, 1, v_k_1374_);
lean_ctor_set(v___x_1884_, 0, v___x_1932_);
v___x_1934_ = v___x_1884_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v___x_1932_);
lean_ctor_set(v_reuseFailAlloc_1947_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1947_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1947_, 3, v_r_1874_);
lean_ctor_set(v_reuseFailAlloc_1947_, 4, v_impl_1867_);
v___x_1934_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1941_; 
v_isSharedCheck_1941_ = !lean_is_exclusive(v_impl_1867_);
if (v_isSharedCheck_1941_ == 0)
{
lean_object* v_unused_1942_; lean_object* v_unused_1943_; lean_object* v_unused_1944_; lean_object* v_unused_1945_; lean_object* v_unused_1946_; 
v_unused_1942_ = lean_ctor_get(v_impl_1867_, 4);
lean_dec(v_unused_1942_);
v_unused_1943_ = lean_ctor_get(v_impl_1867_, 3);
lean_dec(v_unused_1943_);
v_unused_1944_ = lean_ctor_get(v_impl_1867_, 2);
lean_dec(v_unused_1944_);
v_unused_1945_ = lean_ctor_get(v_impl_1867_, 1);
lean_dec(v_unused_1945_);
v_unused_1946_ = lean_ctor_get(v_impl_1867_, 0);
lean_dec(v_unused_1946_);
v___x_1936_ = v_impl_1867_;
v_isShared_1937_ = v_isSharedCheck_1941_;
goto v_resetjp_1935_;
}
else
{
lean_dec(v_impl_1867_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1941_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___x_1939_; 
if (v_isShared_1937_ == 0)
{
lean_ctor_set(v___x_1936_, 4, v___x_1934_);
lean_ctor_set(v___x_1936_, 3, v_l_1873_);
lean_ctor_set(v___x_1936_, 2, v_v_1872_);
lean_ctor_set(v___x_1936_, 1, v_k_1871_);
lean_ctor_set(v___x_1936_, 0, v___x_1930_);
v___x_1939_ = v___x_1936_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v___x_1930_);
lean_ctor_set(v_reuseFailAlloc_1940_, 1, v_k_1871_);
lean_ctor_set(v_reuseFailAlloc_1940_, 2, v_v_1872_);
lean_ctor_set(v_reuseFailAlloc_1940_, 3, v_l_1873_);
lean_ctor_set(v_reuseFailAlloc_1940_, 4, v___x_1934_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
return v___x_1939_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1954_; lean_object* v___x_1955_; lean_object* v___x_1957_; 
v_size_1954_ = lean_ctor_get(v_impl_1867_, 0);
v___x_1955_ = lean_nat_add(v___x_1868_, v_size_1954_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_impl_1867_);
lean_ctor_set(v___x_1379_, 0, v___x_1955_);
v___x_1957_ = v___x_1379_;
goto v_reusejp_1956_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v___x_1955_);
lean_ctor_set(v_reuseFailAlloc_1958_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1958_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1958_, 3, v_l_1376_);
lean_ctor_set(v_reuseFailAlloc_1958_, 4, v_impl_1867_);
v___x_1957_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1956_;
}
v_reusejp_1956_:
{
return v___x_1957_;
}
}
}
else
{
if (!lean_is_scalar(v_l_1376_))
{
lean_object* v_l_1959_; 
v_l_1959_ = lean_ctor_get(v_l_1376_, 3);
if (!lean_is_scalar(v_l_1959_))
{
lean_object* v_r_1960_; 
lean_inc_ref(v_l_1959_);
v_r_1960_ = lean_ctor_get(v_l_1376_, 4);
lean_inc(v_r_1960_);
if (!lean_is_scalar(v_r_1960_))
{
lean_object* v_size_1961_; lean_object* v_k_1962_; lean_object* v_v_1963_; lean_object* v___x_1965_; uint8_t v_isShared_1966_; uint8_t v_isSharedCheck_1976_; 
v_size_1961_ = lean_ctor_get(v_l_1376_, 0);
v_k_1962_ = lean_ctor_get(v_l_1376_, 1);
v_v_1963_ = lean_ctor_get(v_l_1376_, 2);
v_isSharedCheck_1976_ = !lean_is_exclusive(v_l_1376_);
if (v_isSharedCheck_1976_ == 0)
{
lean_object* v_unused_1977_; lean_object* v_unused_1978_; 
v_unused_1977_ = lean_ctor_get(v_l_1376_, 4);
lean_dec(v_unused_1977_);
v_unused_1978_ = lean_ctor_get(v_l_1376_, 3);
lean_dec(v_unused_1978_);
v___x_1965_ = v_l_1376_;
v_isShared_1966_ = v_isSharedCheck_1976_;
goto v_resetjp_1964_;
}
else
{
lean_inc(v_v_1963_);
lean_inc(v_k_1962_);
lean_inc(v_size_1961_);
lean_dec(v_l_1376_);
v___x_1965_ = lean_box(0);
v_isShared_1966_ = v_isSharedCheck_1976_;
goto v_resetjp_1964_;
}
v_resetjp_1964_:
{
lean_object* v_size_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1971_; 
v_size_1967_ = lean_ctor_get(v_r_1960_, 0);
v___x_1968_ = lean_nat_add(v___x_1868_, v_size_1961_);
lean_dec(v_size_1961_);
v___x_1969_ = lean_nat_add(v___x_1868_, v_size_1967_);
if (v_isShared_1966_ == 0)
{
lean_ctor_set(v___x_1965_, 4, v_impl_1867_);
lean_ctor_set(v___x_1965_, 3, v_r_1960_);
lean_ctor_set(v___x_1965_, 2, v_v_1375_);
lean_ctor_set(v___x_1965_, 1, v_k_1374_);
lean_ctor_set(v___x_1965_, 0, v___x_1969_);
v___x_1971_ = v___x_1965_;
goto v_reusejp_1970_;
}
else
{
lean_object* v_reuseFailAlloc_1975_; 
v_reuseFailAlloc_1975_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1975_, 0, v___x_1969_);
lean_ctor_set(v_reuseFailAlloc_1975_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1975_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1975_, 3, v_r_1960_);
lean_ctor_set(v_reuseFailAlloc_1975_, 4, v_impl_1867_);
v___x_1971_ = v_reuseFailAlloc_1975_;
goto v_reusejp_1970_;
}
v_reusejp_1970_:
{
lean_object* v___x_1973_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v___x_1971_);
lean_ctor_set(v___x_1379_, 3, v_l_1959_);
lean_ctor_set(v___x_1379_, 2, v_v_1963_);
lean_ctor_set(v___x_1379_, 1, v_k_1962_);
lean_ctor_set(v___x_1379_, 0, v___x_1968_);
v___x_1973_ = v___x_1379_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v___x_1968_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v_k_1962_);
lean_ctor_set(v_reuseFailAlloc_1974_, 2, v_v_1963_);
lean_ctor_set(v_reuseFailAlloc_1974_, 3, v_l_1959_);
lean_ctor_set(v_reuseFailAlloc_1974_, 4, v___x_1971_);
v___x_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
return v___x_1973_;
}
}
}
}
else
{
lean_object* v_k_1979_; lean_object* v_v_1980_; lean_object* v___x_1982_; uint8_t v_isShared_1983_; uint8_t v_isSharedCheck_1991_; 
v_k_1979_ = lean_ctor_get(v_l_1376_, 1);
v_v_1980_ = lean_ctor_get(v_l_1376_, 2);
v_isSharedCheck_1991_ = !lean_is_exclusive(v_l_1376_);
if (v_isSharedCheck_1991_ == 0)
{
lean_object* v_unused_1992_; lean_object* v_unused_1993_; lean_object* v_unused_1994_; 
v_unused_1992_ = lean_ctor_get(v_l_1376_, 4);
lean_dec(v_unused_1992_);
v_unused_1993_ = lean_ctor_get(v_l_1376_, 3);
lean_dec(v_unused_1993_);
v_unused_1994_ = lean_ctor_get(v_l_1376_, 0);
lean_dec(v_unused_1994_);
v___x_1982_ = v_l_1376_;
v_isShared_1983_ = v_isSharedCheck_1991_;
goto v_resetjp_1981_;
}
else
{
lean_inc(v_v_1980_);
lean_inc(v_k_1979_);
lean_dec(v_l_1376_);
v___x_1982_ = lean_box(0);
v_isShared_1983_ = v_isSharedCheck_1991_;
goto v_resetjp_1981_;
}
v_resetjp_1981_:
{
lean_object* v___x_1984_; lean_object* v___x_1986_; 
v___x_1984_ = lean_unsigned_to_nat(3u);
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 3, v_r_1960_);
lean_ctor_set(v___x_1982_, 2, v_v_1375_);
lean_ctor_set(v___x_1982_, 1, v_k_1374_);
lean_ctor_set(v___x_1982_, 0, v___x_1868_);
v___x_1986_ = v___x_1982_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v___x_1868_);
lean_ctor_set(v_reuseFailAlloc_1990_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_1990_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_1990_, 3, v_r_1960_);
lean_ctor_set(v_reuseFailAlloc_1990_, 4, v_r_1960_);
v___x_1986_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
lean_object* v___x_1988_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v___x_1986_);
lean_ctor_set(v___x_1379_, 3, v_l_1959_);
lean_ctor_set(v___x_1379_, 2, v_v_1980_);
lean_ctor_set(v___x_1379_, 1, v_k_1979_);
lean_ctor_set(v___x_1379_, 0, v___x_1984_);
v___x_1988_ = v___x_1379_;
goto v_reusejp_1987_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v___x_1984_);
lean_ctor_set(v_reuseFailAlloc_1989_, 1, v_k_1979_);
lean_ctor_set(v_reuseFailAlloc_1989_, 2, v_v_1980_);
lean_ctor_set(v_reuseFailAlloc_1989_, 3, v_l_1959_);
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
}
else
{
lean_object* v_r_1995_; 
v_r_1995_ = lean_ctor_get(v_l_1376_, 4);
lean_inc(v_r_1995_);
if (!lean_is_scalar(v_r_1995_))
{
lean_object* v_k_1996_; lean_object* v_v_1997_; lean_object* v___x_1999_; uint8_t v_isShared_2000_; uint8_t v_isSharedCheck_2020_; 
lean_inc(v_l_1959_);
v_k_1996_ = lean_ctor_get(v_l_1376_, 1);
v_v_1997_ = lean_ctor_get(v_l_1376_, 2);
v_isSharedCheck_2020_ = !lean_is_exclusive(v_l_1376_);
if (v_isSharedCheck_2020_ == 0)
{
lean_object* v_unused_2021_; lean_object* v_unused_2022_; lean_object* v_unused_2023_; 
v_unused_2021_ = lean_ctor_get(v_l_1376_, 4);
lean_dec(v_unused_2021_);
v_unused_2022_ = lean_ctor_get(v_l_1376_, 3);
lean_dec(v_unused_2022_);
v_unused_2023_ = lean_ctor_get(v_l_1376_, 0);
lean_dec(v_unused_2023_);
v___x_1999_ = v_l_1376_;
v_isShared_2000_ = v_isSharedCheck_2020_;
goto v_resetjp_1998_;
}
else
{
lean_inc(v_v_1997_);
lean_inc(v_k_1996_);
lean_dec(v_l_1376_);
v___x_1999_ = lean_box(0);
v_isShared_2000_ = v_isSharedCheck_2020_;
goto v_resetjp_1998_;
}
v_resetjp_1998_:
{
lean_object* v_k_2001_; lean_object* v_v_2002_; lean_object* v___x_2004_; uint8_t v_isShared_2005_; uint8_t v_isSharedCheck_2016_; 
v_k_2001_ = lean_ctor_get(v_r_1995_, 1);
v_v_2002_ = lean_ctor_get(v_r_1995_, 2);
v_isSharedCheck_2016_ = !lean_is_exclusive(v_r_1995_);
if (v_isSharedCheck_2016_ == 0)
{
lean_object* v_unused_2017_; lean_object* v_unused_2018_; lean_object* v_unused_2019_; 
v_unused_2017_ = lean_ctor_get(v_r_1995_, 4);
lean_dec(v_unused_2017_);
v_unused_2018_ = lean_ctor_get(v_r_1995_, 3);
lean_dec(v_unused_2018_);
v_unused_2019_ = lean_ctor_get(v_r_1995_, 0);
lean_dec(v_unused_2019_);
v___x_2004_ = v_r_1995_;
v_isShared_2005_ = v_isSharedCheck_2016_;
goto v_resetjp_2003_;
}
else
{
lean_inc(v_v_2002_);
lean_inc(v_k_2001_);
lean_dec(v_r_1995_);
v___x_2004_ = lean_box(0);
v_isShared_2005_ = v_isSharedCheck_2016_;
goto v_resetjp_2003_;
}
v_resetjp_2003_:
{
lean_object* v___x_2006_; lean_object* v___x_2008_; 
v___x_2006_ = lean_unsigned_to_nat(3u);
if (v_isShared_2005_ == 0)
{
lean_ctor_set(v___x_2004_, 4, v_l_1959_);
lean_ctor_set(v___x_2004_, 3, v_l_1959_);
lean_ctor_set(v___x_2004_, 2, v_v_1997_);
lean_ctor_set(v___x_2004_, 1, v_k_1996_);
lean_ctor_set(v___x_2004_, 0, v___x_1868_);
v___x_2008_ = v___x_2004_;
goto v_reusejp_2007_;
}
else
{
lean_object* v_reuseFailAlloc_2015_; 
v_reuseFailAlloc_2015_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2015_, 0, v___x_1868_);
lean_ctor_set(v_reuseFailAlloc_2015_, 1, v_k_1996_);
lean_ctor_set(v_reuseFailAlloc_2015_, 2, v_v_1997_);
lean_ctor_set(v_reuseFailAlloc_2015_, 3, v_l_1959_);
lean_ctor_set(v_reuseFailAlloc_2015_, 4, v_l_1959_);
v___x_2008_ = v_reuseFailAlloc_2015_;
goto v_reusejp_2007_;
}
v_reusejp_2007_:
{
lean_object* v___x_2010_; 
if (v_isShared_2000_ == 0)
{
lean_ctor_set(v___x_1999_, 4, v_l_1959_);
lean_ctor_set(v___x_1999_, 2, v_v_1375_);
lean_ctor_set(v___x_1999_, 1, v_k_1374_);
lean_ctor_set(v___x_1999_, 0, v___x_1868_);
v___x_2010_ = v___x_1999_;
goto v_reusejp_2009_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v___x_1868_);
lean_ctor_set(v_reuseFailAlloc_2014_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_2014_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_2014_, 3, v_l_1959_);
lean_ctor_set(v_reuseFailAlloc_2014_, 4, v_l_1959_);
v___x_2010_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2009_;
}
v_reusejp_2009_:
{
lean_object* v___x_2012_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v___x_2010_);
lean_ctor_set(v___x_1379_, 3, v___x_2008_);
lean_ctor_set(v___x_1379_, 2, v_v_2002_);
lean_ctor_set(v___x_1379_, 1, v_k_2001_);
lean_ctor_set(v___x_1379_, 0, v___x_2006_);
v___x_2012_ = v___x_1379_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v___x_2006_);
lean_ctor_set(v_reuseFailAlloc_2013_, 1, v_k_2001_);
lean_ctor_set(v_reuseFailAlloc_2013_, 2, v_v_2002_);
lean_ctor_set(v_reuseFailAlloc_2013_, 3, v___x_2008_);
lean_ctor_set(v_reuseFailAlloc_2013_, 4, v___x_2010_);
v___x_2012_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
return v___x_2012_;
}
}
}
}
}
}
else
{
lean_object* v___x_2024_; lean_object* v___x_2026_; 
v___x_2024_ = lean_unsigned_to_nat(2u);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_r_1995_);
lean_ctor_set(v___x_1379_, 0, v___x_2024_);
v___x_2026_ = v___x_1379_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v___x_2024_);
lean_ctor_set(v_reuseFailAlloc_2027_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_2027_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_2027_, 3, v_l_1376_);
lean_ctor_set(v_reuseFailAlloc_2027_, 4, v_r_1995_);
v___x_2026_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
return v___x_2026_;
}
}
}
}
else
{
lean_object* v___x_2029_; 
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 4, v_l_1376_);
lean_ctor_set(v___x_1379_, 0, v___x_1868_);
v___x_2029_ = v___x_1379_;
goto v_reusejp_2028_;
}
else
{
lean_object* v_reuseFailAlloc_2030_; 
v_reuseFailAlloc_2030_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2030_, 0, v___x_1868_);
lean_ctor_set(v_reuseFailAlloc_2030_, 1, v_k_1374_);
lean_ctor_set(v_reuseFailAlloc_2030_, 2, v_v_1375_);
lean_ctor_set(v_reuseFailAlloc_2030_, 3, v_l_1376_);
lean_ctor_set(v_reuseFailAlloc_2030_, 4, v_l_1376_);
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
else
{
return v_t_1373_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg___boxed(lean_object* v_k_2033_, lean_object* v_t_2034_){
_start:
{
lean_object* v_res_2035_; 
v_res_2035_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_2033_, v_t_2034_);
lean_dec(v_k_2033_);
return v_res_2035_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(lean_object* v_xs_2036_, lean_object* v_v_2037_, lean_object* v_i_2038_){
_start:
{
lean_object* v___x_2039_; uint8_t v___x_2040_; 
v___x_2039_ = lean_array_get_size(v_xs_2036_);
v___x_2040_ = lean_nat_dec_lt(v_i_2038_, v___x_2039_);
if (v___x_2040_ == 0)
{
lean_object* v___x_2041_; 
lean_dec(v_i_2038_);
v___x_2041_ = lean_box(0);
return v___x_2041_;
}
else
{
lean_object* v___x_2042_; uint8_t v___x_2043_; 
v___x_2042_ = lean_array_fget_borrowed(v_xs_2036_, v_i_2038_);
v___x_2043_ = l_Lean_instBEqFVarId_beq(v___x_2042_, v_v_2037_);
if (v___x_2043_ == 0)
{
lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2044_ = lean_unsigned_to_nat(1u);
v___x_2045_ = lean_nat_add(v_i_2038_, v___x_2044_);
lean_dec(v_i_2038_);
v_i_2038_ = v___x_2045_;
goto _start;
}
else
{
lean_object* v___x_2047_; 
v___x_2047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2047_, 0, v_i_2038_);
return v___x_2047_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_xs_2048_, lean_object* v_v_2049_, lean_object* v_i_2050_){
_start:
{
lean_object* v_res_2051_; 
v_res_2051_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(v_xs_2048_, v_v_2049_, v_i_2050_);
lean_dec(v_v_2049_);
lean_dec_ref(v_xs_2048_);
return v_res_2051_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(lean_object* v_xs_2052_, lean_object* v_v_2053_){
_start:
{
lean_object* v___x_2054_; lean_object* v___x_2055_; 
v___x_2054_ = lean_unsigned_to_nat(0u);
v___x_2055_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(v_xs_2052_, v_v_2053_, v___x_2054_);
return v___x_2055_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1___boxed(lean_object* v_xs_2056_, lean_object* v_v_2057_){
_start:
{
lean_object* v_res_2058_; 
v_res_2058_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(v_xs_2056_, v_v_2057_);
lean_dec(v_v_2057_);
lean_dec_ref(v_xs_2056_);
return v_res_2058_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(lean_object* v_x_2059_, size_t v_x_2060_, lean_object* v_x_2061_){
_start:
{
if (lean_ptr_tag(v_x_2059_) == 0)
{
lean_object* v_es_2062_; lean_object* v___x_2063_; size_t v___x_2064_; size_t v___x_2065_; lean_object* v_j_2066_; lean_object* v_entry_2067_; 
v_es_2062_ = lean_ctor_get(v_x_2059_, 0);
v___x_2063_ = lean_box(2);
v___x_2064_ = ((size_t)31ULL);
v___x_2065_ = lean_usize_land(v_x_2060_, v___x_2064_);
v_j_2066_ = lean_usize_to_nat(v___x_2065_);
v_entry_2067_ = lean_array_get(v___x_2063_, v_es_2062_, v_j_2066_);
switch(lean_obj_tag(v_entry_2067_))
{
case 0:
{
lean_object* v_key_2068_; uint8_t v___x_2069_; 
v_key_2068_ = lean_ctor_get(v_entry_2067_, 0);
lean_inc(v_key_2068_);
lean_dec_ref_known(v_entry_2067_, 2);
v___x_2069_ = l_Lean_instBEqFVarId_beq(v_x_2061_, v_key_2068_);
lean_dec(v_key_2068_);
if (v___x_2069_ == 0)
{
lean_dec(v_j_2066_);
return v_x_2059_;
}
else
{
lean_object* v___x_2071_; uint8_t v_isShared_2072_; uint8_t v_isSharedCheck_2077_; 
lean_inc_ref(v_es_2062_);
v_isSharedCheck_2077_ = !lean_is_exclusive(v_x_2059_);
if (v_isSharedCheck_2077_ == 0)
{
lean_object* v_unused_2078_; 
v_unused_2078_ = lean_ctor_get(v_x_2059_, 0);
lean_dec(v_unused_2078_);
v___x_2071_ = v_x_2059_;
v_isShared_2072_ = v_isSharedCheck_2077_;
goto v_resetjp_2070_;
}
else
{
lean_dec(v_x_2059_);
v___x_2071_ = lean_box(0);
v_isShared_2072_ = v_isSharedCheck_2077_;
goto v_resetjp_2070_;
}
v_resetjp_2070_:
{
lean_object* v___x_2073_; lean_object* v___x_2075_; 
v___x_2073_ = lean_array_set(v_es_2062_, v_j_2066_, v___x_2063_);
lean_dec(v_j_2066_);
if (v_isShared_2072_ == 0)
{
lean_ctor_set(v___x_2071_, 0, v___x_2073_);
v___x_2075_ = v___x_2071_;
goto v_reusejp_2074_;
}
else
{
lean_object* v_reuseFailAlloc_2076_; 
v_reuseFailAlloc_2076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2076_, 0, v___x_2073_);
v___x_2075_ = v_reuseFailAlloc_2076_;
goto v_reusejp_2074_;
}
v_reusejp_2074_:
{
return v___x_2075_;
}
}
}
}
case 1:
{
lean_object* v___x_2080_; uint8_t v_isShared_2081_; uint8_t v_isSharedCheck_2113_; 
lean_inc_ref(v_es_2062_);
v_isSharedCheck_2113_ = !lean_is_exclusive(v_x_2059_);
if (v_isSharedCheck_2113_ == 0)
{
lean_object* v_unused_2114_; 
v_unused_2114_ = lean_ctor_get(v_x_2059_, 0);
lean_dec(v_unused_2114_);
v___x_2080_ = v_x_2059_;
v_isShared_2081_ = v_isSharedCheck_2113_;
goto v_resetjp_2079_;
}
else
{
lean_dec(v_x_2059_);
v___x_2080_ = lean_box(0);
v_isShared_2081_ = v_isSharedCheck_2113_;
goto v_resetjp_2079_;
}
v_resetjp_2079_:
{
lean_object* v_node_2082_; lean_object* v___x_2084_; uint8_t v_isShared_2085_; uint8_t v_isSharedCheck_2112_; 
v_node_2082_ = lean_ctor_get(v_entry_2067_, 0);
v_isSharedCheck_2112_ = !lean_is_exclusive(v_entry_2067_);
if (v_isSharedCheck_2112_ == 0)
{
v___x_2084_ = v_entry_2067_;
v_isShared_2085_ = v_isSharedCheck_2112_;
goto v_resetjp_2083_;
}
else
{
lean_inc(v_node_2082_);
lean_dec(v_entry_2067_);
v___x_2084_ = lean_box(0);
v_isShared_2085_ = v_isSharedCheck_2112_;
goto v_resetjp_2083_;
}
v_resetjp_2083_:
{
size_t v___x_2086_; lean_object* v_entries_2087_; size_t v___x_2088_; lean_object* v_newNode_2089_; lean_object* v___x_2090_; 
v___x_2086_ = ((size_t)5ULL);
v_entries_2087_ = lean_array_set(v_es_2062_, v_j_2066_, v___x_2063_);
v___x_2088_ = lean_usize_shift_right(v_x_2060_, v___x_2086_);
v_newNode_2089_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_node_2082_, v___x_2088_, v_x_2061_);
lean_inc_ref(v_newNode_2089_);
v___x_2090_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_2089_);
if (!lean_is_scalar(v___x_2090_))
{
lean_object* v_val_2098_; lean_object* v_fst_2099_; lean_object* v_snd_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2111_; 
lean_dec_ref(v_newNode_2089_);
lean_del_object(v___x_2084_);
v_val_2098_ = lean_ctor_get(v___x_2090_, 0);
lean_inc(v_val_2098_);
lean_dec_ref_known(v___x_2090_, 1);
v_fst_2099_ = lean_ctor_get(v_val_2098_, 0);
v_snd_2100_ = lean_ctor_get(v_val_2098_, 1);
v_isSharedCheck_2111_ = !lean_is_exclusive(v_val_2098_);
if (v_isSharedCheck_2111_ == 0)
{
v___x_2102_ = v_val_2098_;
v_isShared_2103_ = v_isSharedCheck_2111_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_snd_2100_);
lean_inc(v_fst_2099_);
lean_dec(v_val_2098_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2111_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
lean_object* v___x_2105_; 
if (v_isShared_2103_ == 0)
{
v___x_2105_ = v___x_2102_;
goto v_reusejp_2104_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v_fst_2099_);
lean_ctor_set(v_reuseFailAlloc_2110_, 1, v_snd_2100_);
v___x_2105_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2104_;
}
v_reusejp_2104_:
{
lean_object* v___x_2106_; lean_object* v___x_2108_; 
v___x_2106_ = lean_array_set(v_entries_2087_, v_j_2066_, v___x_2105_);
lean_dec(v_j_2066_);
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 0, v___x_2106_);
v___x_2108_ = v___x_2080_;
goto v_reusejp_2107_;
}
else
{
lean_object* v_reuseFailAlloc_2109_; 
v_reuseFailAlloc_2109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2109_, 0, v___x_2106_);
v___x_2108_ = v_reuseFailAlloc_2109_;
goto v_reusejp_2107_;
}
v_reusejp_2107_:
{
return v___x_2108_;
}
}
}
}
else
{
lean_object* v___x_2092_; 
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 0, v_newNode_2089_);
v___x_2092_ = v___x_2084_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v_newNode_2089_);
v___x_2092_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
lean_object* v___x_2093_; lean_object* v___x_2095_; 
v___x_2093_ = lean_array_set(v_entries_2087_, v_j_2066_, v___x_2092_);
lean_dec(v_j_2066_);
if (v_isShared_2081_ == 0)
{
lean_ctor_set(v___x_2080_, 0, v___x_2093_);
v___x_2095_ = v___x_2080_;
goto v_reusejp_2094_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v___x_2093_);
v___x_2095_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2094_;
}
v_reusejp_2094_:
{
return v___x_2095_;
}
}
}
}
}
}
default: 
{
lean_dec(v_j_2066_);
return v_x_2059_;
}
}
}
else
{
lean_object* v_ks_2115_; lean_object* v_vs_2116_; lean_object* v___x_2118_; uint8_t v_isShared_2119_; uint8_t v_isSharedCheck_2130_; 
v_ks_2115_ = lean_ctor_get(v_x_2059_, 0);
v_vs_2116_ = lean_ctor_get(v_x_2059_, 1);
v_isSharedCheck_2130_ = !lean_is_exclusive(v_x_2059_);
if (v_isSharedCheck_2130_ == 0)
{
v___x_2118_ = v_x_2059_;
v_isShared_2119_ = v_isSharedCheck_2130_;
goto v_resetjp_2117_;
}
else
{
lean_inc(v_vs_2116_);
lean_inc(v_ks_2115_);
lean_dec(v_x_2059_);
v___x_2118_ = lean_box(0);
v_isShared_2119_ = v_isSharedCheck_2130_;
goto v_resetjp_2117_;
}
v_resetjp_2117_:
{
lean_object* v___x_2120_; 
v___x_2120_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(v_ks_2115_, v_x_2061_);
if (!lean_is_scalar(v___x_2120_))
{
lean_object* v_val_2124_; lean_object* v_keys_x27_2125_; lean_object* v_vals_x27_2126_; lean_object* v___x_2128_; 
v_val_2124_ = lean_ctor_get(v___x_2120_, 0);
lean_inc_n(v_val_2124_, 2);
lean_dec_ref_known(v___x_2120_, 1);
v_keys_x27_2125_ = l_Array_eraseIdx___redArg(v_ks_2115_, v_val_2124_);
v_vals_x27_2126_ = l_Array_eraseIdx___redArg(v_vs_2116_, v_val_2124_);
if (v_isShared_2119_ == 0)
{
lean_ctor_set(v___x_2118_, 1, v_vals_x27_2126_);
lean_ctor_set(v___x_2118_, 0, v_keys_x27_2125_);
v___x_2128_ = v___x_2118_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v_keys_x27_2125_);
lean_ctor_set(v_reuseFailAlloc_2129_, 1, v_vals_x27_2126_);
v___x_2128_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
return v___x_2128_;
}
}
else
{
lean_object* v___x_2122_; 
if (v_isShared_2119_ == 0)
{
v___x_2122_ = v___x_2118_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v_ks_2115_);
lean_ctor_set(v_reuseFailAlloc_2123_, 1, v_vs_2116_);
v___x_2122_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
return v___x_2122_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg___boxed(lean_object* v_x_2131_, lean_object* v_x_2132_, lean_object* v_x_2133_){
_start:
{
size_t v_x_2640__boxed_2134_; lean_object* v_res_2135_; 
v_x_2640__boxed_2134_ = lean_unbox_usize(v_x_2132_);
lean_dec(v_x_2132_);
v_res_2135_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2131_, v_x_2640__boxed_2134_, v_x_2133_);
lean_dec(v_x_2133_);
return v_res_2135_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(lean_object* v_x_2136_, lean_object* v_x_2137_){
_start:
{
uint64_t v___x_2138_; size_t v_h_2139_; lean_object* v___x_2140_; 
v___x_2138_ = l_Lean_instHashableFVarId_hash(v_x_2137_);
v_h_2139_ = lean_uint64_to_usize(v___x_2138_);
v___x_2140_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2136_, v_h_2139_, v_x_2137_);
return v___x_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg___boxed(lean_object* v_x_2141_, lean_object* v_x_2142_){
_start:
{
lean_object* v_res_2143_; 
v_res_2143_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_x_2141_, v_x_2142_);
lean_dec(v_x_2142_);
return v_res_2143_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase(lean_object* v_lctx_2144_, lean_object* v_fvarId_2145_){
_start:
{
lean_object* v_fvarIdToDecl_2146_; lean_object* v_decls_2147_; lean_object* v_auxDeclToFullName_2148_; lean_object* v___x_2149_; 
v_fvarIdToDecl_2146_ = lean_ctor_get(v_lctx_2144_, 0);
v_decls_2147_ = lean_ctor_get(v_lctx_2144_, 1);
v_auxDeclToFullName_2148_ = lean_ctor_get(v_lctx_2144_, 2);
v___x_2149_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_2146_, v_fvarId_2145_);
if (!lean_is_scalar(v___x_2149_))
{
lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2169_; 
lean_inc(v_auxDeclToFullName_2148_);
lean_inc_ref(v_decls_2147_);
lean_inc_ref(v_fvarIdToDecl_2146_);
v_isSharedCheck_2169_ = !lean_is_exclusive(v_lctx_2144_);
if (v_isSharedCheck_2169_ == 0)
{
lean_object* v_unused_2170_; lean_object* v_unused_2171_; lean_object* v_unused_2172_; 
v_unused_2170_ = lean_ctor_get(v_lctx_2144_, 2);
lean_dec(v_unused_2170_);
v_unused_2171_ = lean_ctor_get(v_lctx_2144_, 1);
lean_dec(v_unused_2171_);
v_unused_2172_ = lean_ctor_get(v_lctx_2144_, 0);
lean_dec(v_unused_2172_);
v___x_2151_ = v_lctx_2144_;
v_isShared_2152_ = v_isSharedCheck_2169_;
goto v_resetjp_2150_;
}
else
{
lean_dec(v_lctx_2144_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2169_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v_val_2153_; lean_object* v___x_2154_; lean_object* v___y_2156_; lean_object* v_index_2168_; 
v_val_2153_ = lean_ctor_get(v___x_2149_, 0);
lean_inc(v_val_2153_);
lean_dec_ref_known(v___x_2149_, 1);
v___x_2154_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_fvarIdToDecl_2146_, v_fvarId_2145_);
v_index_2168_ = lean_ctor_get(v_val_2153_, 0);
lean_inc(v_index_2168_);
v___y_2156_ = v_index_2168_;
goto v___jp_2155_;
v___jp_2155_:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; uint8_t v___x_2160_; 
v___x_2157_ = lean_box(0);
v___x_2158_ = l_Lean_PersistentArray_set___redArg(v_decls_2147_, v___y_2156_, v___x_2157_);
lean_dec(v___y_2156_);
v___x_2159_ = l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(v___x_2158_);
v___x_2160_ = l_Lean_LocalDecl_isAuxDecl(v_val_2153_);
lean_dec(v_val_2153_);
if (v___x_2160_ == 0)
{
lean_object* v___x_2162_; 
if (v_isShared_2152_ == 0)
{
lean_ctor_set(v___x_2151_, 1, v___x_2159_);
lean_ctor_set(v___x_2151_, 0, v___x_2154_);
v___x_2162_ = v___x_2151_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v___x_2154_);
lean_ctor_set(v_reuseFailAlloc_2163_, 1, v___x_2159_);
lean_ctor_set(v_reuseFailAlloc_2163_, 2, v_auxDeclToFullName_2148_);
v___x_2162_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
return v___x_2162_;
}
}
else
{
lean_object* v___x_2164_; lean_object* v___x_2166_; 
v___x_2164_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_fvarId_2145_, v_auxDeclToFullName_2148_);
if (v_isShared_2152_ == 0)
{
lean_ctor_set(v___x_2151_, 2, v___x_2164_);
lean_ctor_set(v___x_2151_, 1, v___x_2159_);
lean_ctor_set(v___x_2151_, 0, v___x_2154_);
v___x_2166_ = v___x_2151_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v___x_2154_);
lean_ctor_set(v_reuseFailAlloc_2167_, 1, v___x_2159_);
lean_ctor_set(v_reuseFailAlloc_2167_, 2, v___x_2164_);
v___x_2166_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
return v___x_2166_;
}
}
}
}
}
else
{
return v_lctx_2144_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase___boxed(lean_object* v_lctx_2173_, lean_object* v_fvarId_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l_Lean_LocalContext_erase(v_lctx_2173_, v_fvarId_2174_);
lean_dec(v_fvarId_2174_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(lean_object* v_00_u03b2_2176_, lean_object* v_x_2177_, lean_object* v_x_2178_){
_start:
{
lean_object* v___x_2179_; 
v___x_2179_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_x_2177_, v_x_2178_);
return v___x_2179_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___boxed(lean_object* v_00_u03b2_2180_, lean_object* v_x_2181_, lean_object* v_x_2182_){
_start:
{
lean_object* v_res_2183_; 
v_res_2183_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(v_00_u03b2_2180_, v_x_2181_, v_x_2182_);
lean_dec(v_x_2182_);
return v_res_2183_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(lean_object* v_00_u03b2_2184_, lean_object* v_k_2185_, lean_object* v_t_2186_, lean_object* v_h_2187_){
_start:
{
lean_object* v___x_2188_; 
v___x_2188_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_2185_, v_t_2186_);
return v___x_2188_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___boxed(lean_object* v_00_u03b2_2189_, lean_object* v_k_2190_, lean_object* v_t_2191_, lean_object* v_h_2192_){
_start:
{
lean_object* v_res_2193_; 
v_res_2193_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(v_00_u03b2_2189_, v_k_2190_, v_t_2191_, v_h_2192_);
lean_dec(v_k_2190_);
return v_res_2193_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(lean_object* v_00_u03b2_2194_, lean_object* v_x_2195_, size_t v_x_2196_, lean_object* v_x_2197_){
_start:
{
lean_object* v___x_2198_; 
v___x_2198_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2195_, v_x_2196_, v_x_2197_);
return v___x_2198_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2199_, lean_object* v_x_2200_, lean_object* v_x_2201_, lean_object* v_x_2202_){
_start:
{
size_t v_x_2862__boxed_2203_; lean_object* v_res_2204_; 
v_x_2862__boxed_2203_ = lean_unbox_usize(v_x_2201_);
lean_dec(v_x_2201_);
v_res_2204_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(v_00_u03b2_2199_, v_x_2200_, v_x_2862__boxed_2203_, v_x_2202_);
lean_dec(v_x_2202_);
return v_res_2204_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_pop(lean_object* v_lctx_2205_){
_start:
{
lean_object* v_decls_2206_; lean_object* v_fvarIdToDecl_2207_; lean_object* v_auxDeclToFullName_2208_; lean_object* v_size_2209_; lean_object* v___x_2210_; uint8_t v___x_2211_; 
v_decls_2206_ = lean_ctor_get(v_lctx_2205_, 1);
v_fvarIdToDecl_2207_ = lean_ctor_get(v_lctx_2205_, 0);
v_auxDeclToFullName_2208_ = lean_ctor_get(v_lctx_2205_, 2);
v_size_2209_ = lean_ctor_get(v_decls_2206_, 2);
v___x_2210_ = lean_unsigned_to_nat(0u);
v___x_2211_ = lean_nat_dec_eq(v_size_2209_, v___x_2210_);
if (v___x_2211_ == 0)
{
lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2212_ = lean_box(0);
v___x_2213_ = lean_unsigned_to_nat(1u);
v___x_2214_ = lean_nat_sub(v_size_2209_, v___x_2213_);
v___x_2215_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2212_, v_decls_2206_, v___x_2214_);
lean_dec(v___x_2214_);
if (!lean_is_scalar(v___x_2215_))
{
lean_object* v___x_2217_; uint8_t v_isShared_2218_; uint8_t v_isSharedCheck_2234_; 
lean_inc(v_auxDeclToFullName_2208_);
lean_inc_ref(v_fvarIdToDecl_2207_);
lean_inc_ref(v_decls_2206_);
v_isSharedCheck_2234_ = !lean_is_exclusive(v_lctx_2205_);
if (v_isSharedCheck_2234_ == 0)
{
lean_object* v_unused_2235_; lean_object* v_unused_2236_; lean_object* v_unused_2237_; 
v_unused_2235_ = lean_ctor_get(v_lctx_2205_, 2);
lean_dec(v_unused_2235_);
v_unused_2236_ = lean_ctor_get(v_lctx_2205_, 1);
lean_dec(v_unused_2236_);
v_unused_2237_ = lean_ctor_get(v_lctx_2205_, 0);
lean_dec(v_unused_2237_);
v___x_2217_ = v_lctx_2205_;
v_isShared_2218_ = v_isSharedCheck_2234_;
goto v_resetjp_2216_;
}
else
{
lean_dec(v_lctx_2205_);
v___x_2217_ = lean_box(0);
v_isShared_2218_ = v_isSharedCheck_2234_;
goto v_resetjp_2216_;
}
v_resetjp_2216_:
{
lean_object* v_val_2219_; lean_object* v___y_2221_; lean_object* v_fvarId_2233_; 
v_val_2219_ = lean_ctor_get(v___x_2215_, 0);
lean_inc(v_val_2219_);
lean_dec_ref_known(v___x_2215_, 1);
v_fvarId_2233_ = lean_ctor_get(v_val_2219_, 1);
lean_inc(v_fvarId_2233_);
v___y_2221_ = v_fvarId_2233_;
goto v___jp_2220_;
v___jp_2220_:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; uint8_t v___x_2225_; 
v___x_2222_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_fvarIdToDecl_2207_, v___y_2221_);
v___x_2223_ = l_Lean_PersistentArray_pop___redArg(v_decls_2206_);
v___x_2224_ = l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(v___x_2223_);
v___x_2225_ = l_Lean_LocalDecl_isAuxDecl(v_val_2219_);
lean_dec(v_val_2219_);
if (v___x_2225_ == 0)
{
lean_object* v___x_2227_; 
lean_dec(v___y_2221_);
if (v_isShared_2218_ == 0)
{
lean_ctor_set(v___x_2217_, 1, v___x_2224_);
lean_ctor_set(v___x_2217_, 0, v___x_2222_);
v___x_2227_ = v___x_2217_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2228_; 
v_reuseFailAlloc_2228_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2228_, 0, v___x_2222_);
lean_ctor_set(v_reuseFailAlloc_2228_, 1, v___x_2224_);
lean_ctor_set(v_reuseFailAlloc_2228_, 2, v_auxDeclToFullName_2208_);
v___x_2227_ = v_reuseFailAlloc_2228_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
return v___x_2227_;
}
}
else
{
lean_object* v___x_2229_; lean_object* v___x_2231_; 
v___x_2229_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v___y_2221_, v_auxDeclToFullName_2208_);
lean_dec(v___y_2221_);
if (v_isShared_2218_ == 0)
{
lean_ctor_set(v___x_2217_, 2, v___x_2229_);
lean_ctor_set(v___x_2217_, 1, v___x_2224_);
lean_ctor_set(v___x_2217_, 0, v___x_2222_);
v___x_2231_ = v___x_2217_;
goto v_reusejp_2230_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v___x_2222_);
lean_ctor_set(v_reuseFailAlloc_2232_, 1, v___x_2224_);
lean_ctor_set(v_reuseFailAlloc_2232_, 2, v___x_2229_);
v___x_2231_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2230_;
}
v_reusejp_2230_:
{
return v___x_2231_;
}
}
}
}
}
else
{
return v_lctx_2205_;
}
}
else
{
return v_lctx_2205_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(lean_object* v_userName_2238_, lean_object* v_as_2239_, lean_object* v_i_2240_){
_start:
{
lean_object* v_zero_2241_; uint8_t v_isZero_2242_; 
v_zero_2241_ = lean_unsigned_to_nat(0u);
v_isZero_2242_ = lean_nat_dec_eq(v_i_2240_, v_zero_2241_);
if (v_isZero_2242_ == 1)
{
lean_object* v___x_2243_; 
lean_dec(v_i_2240_);
v___x_2243_ = lean_box(0);
return v___x_2243_;
}
else
{
lean_object* v_one_2244_; lean_object* v_n_2245_; lean_object* v___x_2246_; lean_object* v___y_2248_; 
v_one_2244_ = lean_unsigned_to_nat(1u);
v_n_2245_ = lean_nat_sub(v_i_2240_, v_one_2244_);
lean_dec(v_i_2240_);
v___x_2246_ = lean_array_fget_borrowed(v_as_2239_, v_n_2245_);
if (!lean_is_scalar(v___x_2246_))
{
lean_object* v_val_2252_; lean_object* v_userName_2253_; 
v_val_2252_ = lean_ctor_get(v___x_2246_, 0);
v_userName_2253_ = lean_ctor_get(v_val_2252_, 2);
v___y_2248_ = v_userName_2253_;
goto v___jp_2247_;
}
else
{
v_i_2240_ = v_n_2245_;
goto _start;
}
v___jp_2247_:
{
uint8_t v___x_2249_; 
v___x_2249_ = lean_name_eq(v___y_2248_, v_userName_2238_);
if (v___x_2249_ == 0)
{
v_i_2240_ = v_n_2245_;
goto _start;
}
else
{
lean_dec(v_n_2245_);
lean_inc(v___x_2246_);
return v___x_2246_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_userName_2254_, lean_object* v_as_2255_, lean_object* v_i_2256_){
_start:
{
lean_object* v_res_2257_; 
v_res_2257_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2254_, v_as_2255_, v_i_2256_);
lean_dec_ref(v_as_2255_);
lean_dec(v_userName_2254_);
return v_res_2257_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(lean_object* v_userName_2258_, lean_object* v_as_2259_, lean_object* v_i_2260_){
_start:
{
lean_object* v_zero_2261_; uint8_t v_isZero_2262_; 
v_zero_2261_ = lean_unsigned_to_nat(0u);
v_isZero_2262_ = lean_nat_dec_eq(v_i_2260_, v_zero_2261_);
if (v_isZero_2262_ == 1)
{
lean_object* v___x_2263_; 
lean_dec(v_i_2260_);
v___x_2263_ = lean_box(0);
return v___x_2263_;
}
else
{
lean_object* v_one_2264_; lean_object* v_n_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; 
v_one_2264_ = lean_unsigned_to_nat(1u);
v_n_2265_ = lean_nat_sub(v_i_2260_, v_one_2264_);
lean_dec(v_i_2260_);
v___x_2266_ = lean_array_fget_borrowed(v_as_2259_, v_n_2265_);
v___x_2267_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2258_, v___x_2266_);
if (!lean_is_scalar(v___x_2267_))
{
lean_dec(v_n_2265_);
return v___x_2267_;
}
else
{
v_i_2260_ = v_n_2265_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(lean_object* v_userName_2269_, lean_object* v_x_2270_){
_start:
{
if (lean_ptr_tag(v_x_2270_) == 0)
{
lean_object* v_cs_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; 
v_cs_2271_ = lean_ctor_get(v_x_2270_, 0);
v___x_2272_ = lean_array_get_size(v_cs_2271_);
v___x_2273_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2269_, v_cs_2271_, v___x_2272_);
return v___x_2273_;
}
else
{
lean_object* v_vs_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; 
v_vs_2274_ = lean_ctor_get(v_x_2270_, 0);
v___x_2275_ = lean_array_get_size(v_vs_2274_);
v___x_2276_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2269_, v_vs_2274_, v___x_2275_);
return v___x_2276_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1___boxed(lean_object* v_userName_2277_, lean_object* v_x_2278_){
_start:
{
lean_object* v_res_2279_; 
v_res_2279_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2277_, v_x_2278_);
lean_dec_ref(v_x_2278_);
lean_dec(v_userName_2277_);
return v_res_2279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_userName_2280_, lean_object* v_as_2281_, lean_object* v_i_2282_){
_start:
{
lean_object* v_res_2283_; 
v_res_2283_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2280_, v_as_2281_, v_i_2282_);
lean_dec_ref(v_as_2281_);
lean_dec(v_userName_2280_);
return v_res_2283_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(lean_object* v_userName_2284_, lean_object* v_t_2285_){
_start:
{
lean_object* v_root_2286_; lean_object* v_tail_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; 
v_root_2286_ = lean_ctor_get(v_t_2285_, 0);
v_tail_2287_ = lean_ctor_get(v_t_2285_, 1);
v___x_2288_ = lean_array_get_size(v_tail_2287_);
v___x_2289_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2284_, v_tail_2287_, v___x_2288_);
if (!lean_is_scalar(v___x_2289_))
{
return v___x_2289_;
}
else
{
lean_object* v___x_2290_; 
v___x_2290_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2284_, v_root_2286_);
return v___x_2290_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0___boxed(lean_object* v_userName_2291_, lean_object* v_t_2292_){
_start:
{
lean_object* v_res_2293_; 
v_res_2293_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(v_userName_2291_, v_t_2292_);
lean_dec_ref(v_t_2292_);
lean_dec(v_userName_2291_);
return v_res_2293_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f(lean_object* v_lctx_2294_, lean_object* v_userName_2295_){
_start:
{
lean_object* v_decls_2296_; lean_object* v___x_2297_; 
v_decls_2296_ = lean_ctor_get(v_lctx_2294_, 1);
v___x_2297_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(v_userName_2295_, v_decls_2296_);
return v___x_2297_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f___boxed(lean_object* v_lctx_2298_, lean_object* v_userName_2299_){
_start:
{
lean_object* v_res_2300_; 
v_res_2300_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2298_, v_userName_2299_);
lean_dec(v_userName_2299_);
lean_dec_ref(v_lctx_2298_);
return v_res_2300_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(lean_object* v_userName_2301_, lean_object* v_as_2302_, lean_object* v_i_2303_, lean_object* v_a_2304_){
_start:
{
lean_object* v___x_2305_; 
v___x_2305_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2301_, v_as_2302_, v_i_2303_);
return v___x_2305_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___boxed(lean_object* v_userName_2306_, lean_object* v_as_2307_, lean_object* v_i_2308_, lean_object* v_a_2309_){
_start:
{
lean_object* v_res_2310_; 
v_res_2310_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(v_userName_2306_, v_as_2307_, v_i_2308_, v_a_2309_);
lean_dec_ref(v_as_2307_);
lean_dec(v_userName_2306_);
return v_res_2310_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(lean_object* v_userName_2311_, lean_object* v_as_2312_, lean_object* v_i_2313_, lean_object* v_a_2314_){
_start:
{
lean_object* v___x_2315_; 
v___x_2315_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2311_, v_as_2312_, v_i_2313_);
return v___x_2315_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___boxed(lean_object* v_userName_2316_, lean_object* v_as_2317_, lean_object* v_i_2318_, lean_object* v_a_2319_){
_start:
{
lean_object* v_res_2320_; 
v_res_2320_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(v_userName_2316_, v_as_2317_, v_i_2318_, v_a_2319_);
lean_dec_ref(v_as_2317_);
lean_dec(v_userName_2316_);
return v_res_2320_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21(lean_object* v_lctx_2324_, lean_object* v_userName_2325_){
_start:
{
lean_object* v___x_2326_; 
v___x_2326_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2324_, v_userName_2325_);
if (!lean_is_scalar(v___x_2326_))
{
lean_object* v_val_2339_; 
lean_dec(v_userName_2325_);
v_val_2339_ = lean_ctor_get(v___x_2326_, 0);
lean_inc(v_val_2339_);
lean_dec_ref_known(v___x_2326_, 1);
return v_val_2339_;
}
else
{
lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; uint8_t v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
v___x_2327_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_2328_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__0));
v___x_2329_ = lean_unsigned_to_nat(419u);
v___x_2330_ = lean_unsigned_to_nat(17u);
v___x_2331_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__1));
v___x_2332_ = 1;
v___x_2333_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_userName_2325_, v___x_2332_);
v___x_2334_ = lean_string_append(v___x_2331_, v___x_2333_);
lean_dec_ref(v___x_2333_);
v___x_2335_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__2));
v___x_2336_ = lean_string_append(v___x_2334_, v___x_2335_);
v___x_2337_ = l_mkPanicMessageWithDecl(v___x_2327_, v___x_2328_, v___x_2329_, v___x_2330_, v___x_2336_);
lean_dec_ref(v___x_2336_);
v___x_2338_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_2337_);
return v___x_2338_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21___boxed(lean_object* v_lctx_2340_, lean_object* v_userName_2341_){
_start:
{
lean_object* v_res_2342_; 
v_res_2342_ = l_Lean_LocalContext_getFromUserName_x21(v_lctx_2340_, v_userName_2341_);
lean_dec_ref(v_lctx_2340_);
return v_res_2342_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_usesUserName(lean_object* v_lctx_2343_, lean_object* v_userName_2344_){
_start:
{
lean_object* v___x_2345_; 
v___x_2345_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2343_, v_userName_2344_);
if (!lean_is_scalar(v___x_2345_))
{
uint8_t v___x_2347_; 
lean_dec_ref_known(v___x_2345_, 1);
v___x_2347_ = 1;
return v___x_2347_;
}
else
{
uint8_t v___x_2346_; 
v___x_2346_ = 0;
return v___x_2346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_usesUserName___boxed(lean_object* v_lctx_2348_, lean_object* v_userName_2349_){
_start:
{
uint8_t v_res_2350_; lean_object* v_r_2351_; 
v_res_2350_ = l_Lean_LocalContext_usesUserName(v_lctx_2348_, v_userName_2349_);
lean_dec(v_userName_2349_);
lean_dec_ref(v_lctx_2348_);
v_r_2351_ = lean_box(v_res_2350_);
return v_r_2351_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(lean_object* v_lctx_2352_, lean_object* v_suggestion_2353_, lean_object* v_i_2354_){
_start:
{
lean_object* v_curr_2355_; uint8_t v___x_2356_; 
lean_inc(v_i_2354_);
lean_inc(v_suggestion_2353_);
v_curr_2355_ = lean_name_append_index_after(v_suggestion_2353_, v_i_2354_);
v___x_2356_ = l_Lean_LocalContext_usesUserName(v_lctx_2352_, v_curr_2355_);
if (v___x_2356_ == 0)
{
lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; 
lean_dec(v_suggestion_2353_);
v___x_2357_ = lean_unsigned_to_nat(1u);
v___x_2358_ = lean_nat_add(v_i_2354_, v___x_2357_);
lean_dec(v_i_2354_);
v___x_2359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2359_, 0, v_curr_2355_);
lean_ctor_set(v___x_2359_, 1, v___x_2358_);
return v___x_2359_;
}
else
{
lean_object* v___x_2360_; lean_object* v___x_2361_; 
lean_dec(v_curr_2355_);
v___x_2360_ = lean_unsigned_to_nat(1u);
v___x_2361_ = lean_nat_add(v_i_2354_, v___x_2360_);
lean_dec(v_i_2354_);
v_i_2354_ = v___x_2361_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux___boxed(lean_object* v_lctx_2363_, lean_object* v_suggestion_2364_, lean_object* v_i_2365_){
_start:
{
lean_object* v_res_2366_; 
v_res_2366_ = l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(v_lctx_2363_, v_suggestion_2364_, v_i_2365_);
lean_dec_ref(v_lctx_2363_);
return v_res_2366_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName(lean_object* v_lctx_2367_, lean_object* v_suggestion_2368_){
_start:
{
lean_object* v_suggestion_2369_; uint8_t v___x_2370_; 
v_suggestion_2369_ = l_Lean_Name_eraseMacroScopes(v_suggestion_2368_);
v___x_2370_ = l_Lean_LocalContext_usesUserName(v_lctx_2367_, v_suggestion_2369_);
if (v___x_2370_ == 0)
{
return v_suggestion_2369_;
}
else
{
lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v_fst_2373_; 
v___x_2371_ = lean_unsigned_to_nat(1u);
v___x_2372_ = l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(v_lctx_2367_, v_suggestion_2369_, v___x_2371_);
v_fst_2373_ = lean_ctor_get(v___x_2372_, 0);
lean_inc(v_fst_2373_);
lean_dec_ref(v___x_2372_);
return v_fst_2373_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName___boxed(lean_object* v_lctx_2374_, lean_object* v_suggestion_2375_){
_start:
{
lean_object* v_res_2376_; 
v_res_2376_ = l_Lean_LocalContext_getUnusedName(v_lctx_2374_, v_suggestion_2375_);
lean_dec(v_suggestion_2375_);
lean_dec_ref(v_lctx_2374_);
return v_res_2376_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl(lean_object* v_lctx_2377_){
_start:
{
lean_object* v_decls_2378_; lean_object* v_size_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; uint8_t v___x_2383_; 
v_decls_2378_ = lean_ctor_get(v_lctx_2377_, 1);
v_size_2379_ = lean_ctor_get(v_decls_2378_, 2);
v___x_2380_ = lean_box(0);
v___x_2381_ = lean_unsigned_to_nat(1u);
v___x_2382_ = lean_nat_sub(v_size_2379_, v___x_2381_);
v___x_2383_ = lean_nat_dec_lt(v___x_2382_, v_size_2379_);
if (v___x_2383_ == 0)
{
lean_object* v___x_2384_; 
lean_dec(v___x_2382_);
v___x_2384_ = l_outOfBounds___redArg(v___x_2380_);
return v___x_2384_;
}
else
{
lean_object* v___x_2385_; 
v___x_2385_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2380_, v_decls_2378_, v___x_2382_);
lean_dec(v___x_2382_);
return v___x_2385_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl___boxed(lean_object* v_lctx_2386_){
_start:
{
lean_object* v_res_2387_; 
v_res_2387_ = l_Lean_LocalContext_lastDecl(v_lctx_2386_);
lean_dec_ref(v_lctx_2386_);
return v_res_2387_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName(lean_object* v_lctx_2388_, lean_object* v_fvarId_2389_, lean_object* v_userName_2390_){
_start:
{
lean_object* v_fvarIdToDecl_2391_; lean_object* v_decls_2392_; lean_object* v_auxDeclToFullName_2393_; lean_object* v_decl_2394_; lean_object* v___x_2396_; uint8_t v_isShared_2397_; uint8_t v_isSharedCheck_2412_; 
v_fvarIdToDecl_2391_ = lean_ctor_get(v_lctx_2388_, 0);
lean_inc_ref(v_fvarIdToDecl_2391_);
v_decls_2392_ = lean_ctor_get(v_lctx_2388_, 1);
lean_inc_ref(v_decls_2392_);
v_auxDeclToFullName_2393_ = lean_ctor_get(v_lctx_2388_, 2);
lean_inc(v_auxDeclToFullName_2393_);
v_decl_2394_ = l_Lean_LocalContext_get_x21(v_lctx_2388_, v_fvarId_2389_);
v_isSharedCheck_2412_ = !lean_is_exclusive(v_lctx_2388_);
if (v_isSharedCheck_2412_ == 0)
{
lean_object* v_unused_2413_; lean_object* v_unused_2414_; lean_object* v_unused_2415_; 
v_unused_2413_ = lean_ctor_get(v_lctx_2388_, 2);
lean_dec(v_unused_2413_);
v_unused_2414_ = lean_ctor_get(v_lctx_2388_, 1);
lean_dec(v_unused_2414_);
v_unused_2415_ = lean_ctor_get(v_lctx_2388_, 0);
lean_dec(v_unused_2415_);
v___x_2396_ = v_lctx_2388_;
v_isShared_2397_ = v_isSharedCheck_2412_;
goto v_resetjp_2395_;
}
else
{
lean_dec(v_lctx_2388_);
v___x_2396_ = lean_box(0);
v_isShared_2397_ = v_isSharedCheck_2412_;
goto v_resetjp_2395_;
}
v_resetjp_2395_:
{
lean_object* v_decl_2398_; lean_object* v___y_2400_; lean_object* v___y_2401_; lean_object* v___y_2408_; lean_object* v_fvarId_2411_; 
v_decl_2398_ = l_Lean_LocalDecl_setUserName(v_decl_2394_, v_userName_2390_);
v_fvarId_2411_ = lean_ctor_get(v_decl_2398_, 1);
lean_inc(v_fvarId_2411_);
v___y_2408_ = v_fvarId_2411_;
goto v___jp_2407_;
v___jp_2399_:
{
lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2405_; 
v___x_2402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2402_, 0, v_decl_2398_);
v___x_2403_ = l_Lean_PersistentArray_set___redArg(v_decls_2392_, v___y_2401_, v___x_2402_);
lean_dec(v___y_2401_);
if (v_isShared_2397_ == 0)
{
lean_ctor_set(v___x_2396_, 1, v___x_2403_);
lean_ctor_set(v___x_2396_, 0, v___y_2400_);
v___x_2405_ = v___x_2396_;
goto v_reusejp_2404_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___y_2400_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v___x_2403_);
lean_ctor_set(v_reuseFailAlloc_2406_, 2, v_auxDeclToFullName_2393_);
v___x_2405_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2404_;
}
v_reusejp_2404_:
{
return v___x_2405_;
}
}
v___jp_2407_:
{
lean_object* v___x_2409_; lean_object* v_index_2410_; 
lean_inc_ref(v_decl_2398_);
v___x_2409_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2391_, v___y_2408_, v_decl_2398_);
v_index_2410_ = lean_ctor_get(v_decl_2398_, 0);
lean_inc(v_index_2410_);
v___y_2400_ = v___x_2409_;
v___y_2401_ = v_index_2410_;
goto v___jp_2399_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName___boxed(lean_object* v_lctx_2416_, lean_object* v_fvarId_2417_, lean_object* v_userName_2418_){
_start:
{
lean_object* v_res_2419_; 
v_res_2419_ = l_Lean_LocalContext_setUserName(v_lctx_2416_, v_fvarId_2417_, v_userName_2418_);
lean_dec(v_fvarId_2417_);
return v_res_2419_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName(lean_object* v_lctx_2420_, lean_object* v_fromName_2421_, lean_object* v_toName_2422_){
_start:
{
lean_object* v_fvarIdToDecl_2423_; lean_object* v_decls_2424_; lean_object* v_auxDeclToFullName_2425_; lean_object* v___x_2426_; 
v_fvarIdToDecl_2423_ = lean_ctor_get(v_lctx_2420_, 0);
v_decls_2424_ = lean_ctor_get(v_lctx_2420_, 1);
v_auxDeclToFullName_2425_ = lean_ctor_get(v_lctx_2420_, 2);
v___x_2426_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2420_, v_fromName_2421_);
if (!lean_is_scalar(v___x_2426_))
{
lean_object* v___x_2428_; uint8_t v_isShared_2429_; uint8_t v_isSharedCheck_2451_; 
lean_inc(v_auxDeclToFullName_2425_);
lean_inc_ref(v_decls_2424_);
lean_inc_ref(v_fvarIdToDecl_2423_);
v_isSharedCheck_2451_ = !lean_is_exclusive(v_lctx_2420_);
if (v_isSharedCheck_2451_ == 0)
{
lean_object* v_unused_2452_; lean_object* v_unused_2453_; lean_object* v_unused_2454_; 
v_unused_2452_ = lean_ctor_get(v_lctx_2420_, 2);
lean_dec(v_unused_2452_);
v_unused_2453_ = lean_ctor_get(v_lctx_2420_, 1);
lean_dec(v_unused_2453_);
v_unused_2454_ = lean_ctor_get(v_lctx_2420_, 0);
lean_dec(v_unused_2454_);
v___x_2428_ = v_lctx_2420_;
v_isShared_2429_ = v_isSharedCheck_2451_;
goto v_resetjp_2427_;
}
else
{
lean_dec(v_lctx_2420_);
v___x_2428_ = lean_box(0);
v_isShared_2429_ = v_isSharedCheck_2451_;
goto v_resetjp_2427_;
}
v_resetjp_2427_:
{
lean_object* v_val_2430_; lean_object* v___x_2432_; uint8_t v_isShared_2433_; uint8_t v_isSharedCheck_2450_; 
v_val_2430_ = lean_ctor_get(v___x_2426_, 0);
v_isSharedCheck_2450_ = !lean_is_exclusive(v___x_2426_);
if (v_isSharedCheck_2450_ == 0)
{
v___x_2432_ = v___x_2426_;
v_isShared_2433_ = v_isSharedCheck_2450_;
goto v_resetjp_2431_;
}
else
{
lean_inc(v_val_2430_);
lean_dec(v___x_2426_);
v___x_2432_ = lean_box(0);
v_isShared_2433_ = v_isSharedCheck_2450_;
goto v_resetjp_2431_;
}
v_resetjp_2431_:
{
lean_object* v_decl_2434_; lean_object* v___y_2436_; lean_object* v___y_2437_; lean_object* v___y_2446_; lean_object* v_fvarId_2449_; 
v_decl_2434_ = l_Lean_LocalDecl_setUserName(v_val_2430_, v_toName_2422_);
v_fvarId_2449_ = lean_ctor_get(v_decl_2434_, 1);
lean_inc(v_fvarId_2449_);
v___y_2446_ = v_fvarId_2449_;
goto v___jp_2445_;
v___jp_2435_:
{
lean_object* v___x_2439_; 
if (v_isShared_2433_ == 0)
{
lean_ctor_set(v___x_2432_, 0, v_decl_2434_);
v___x_2439_ = v___x_2432_;
goto v_reusejp_2438_;
}
else
{
lean_object* v_reuseFailAlloc_2444_; 
v_reuseFailAlloc_2444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2444_, 0, v_decl_2434_);
v___x_2439_ = v_reuseFailAlloc_2444_;
goto v_reusejp_2438_;
}
v_reusejp_2438_:
{
lean_object* v___x_2440_; lean_object* v___x_2442_; 
v___x_2440_ = l_Lean_PersistentArray_set___redArg(v_decls_2424_, v___y_2437_, v___x_2439_);
lean_dec(v___y_2437_);
if (v_isShared_2429_ == 0)
{
lean_ctor_set(v___x_2428_, 1, v___x_2440_);
lean_ctor_set(v___x_2428_, 0, v___y_2436_);
v___x_2442_ = v___x_2428_;
goto v_reusejp_2441_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v___y_2436_);
lean_ctor_set(v_reuseFailAlloc_2443_, 1, v___x_2440_);
lean_ctor_set(v_reuseFailAlloc_2443_, 2, v_auxDeclToFullName_2425_);
v___x_2442_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2441_;
}
v_reusejp_2441_:
{
return v___x_2442_;
}
}
}
v___jp_2445_:
{
lean_object* v___x_2447_; lean_object* v_index_2448_; 
lean_inc_ref(v_decl_2434_);
v___x_2447_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2423_, v___y_2446_, v_decl_2434_);
v_index_2448_ = lean_ctor_get(v_decl_2434_, 0);
lean_inc(v_index_2448_);
v___y_2436_ = v___x_2447_;
v___y_2437_ = v_index_2448_;
goto v___jp_2435_;
}
}
}
}
else
{
lean_dec(v_toName_2422_);
return v_lctx_2420_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName___boxed(lean_object* v_lctx_2455_, lean_object* v_fromName_2456_, lean_object* v_toName_2457_){
_start:
{
lean_object* v_res_2458_; 
v_res_2458_ = l_Lean_LocalContext_renameUserName(v_lctx_2455_, v_fromName_2456_, v_toName_2457_);
lean_dec(v_fromName_2456_);
return v_res_2458_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl(lean_object* v_lctx_2461_, lean_object* v_fvarId_2462_, lean_object* v_f_2463_){
_start:
{
lean_object* v_fvarIdToDecl_2464_; lean_object* v_decls_2465_; lean_object* v_auxDeclToFullName_2466_; lean_object* v___x_2467_; 
v_fvarIdToDecl_2464_ = lean_ctor_get(v_lctx_2461_, 0);
v_decls_2465_ = lean_ctor_get(v_lctx_2461_, 1);
v_auxDeclToFullName_2466_ = lean_ctor_get(v_lctx_2461_, 2);
v___x_2467_ = lean_local_ctx_find(v_lctx_2461_, v_fvarId_2462_);
if (!lean_is_scalar(v___x_2467_))
{
lean_object* v___x_2469_; uint8_t v_isShared_2470_; uint8_t v_isSharedCheck_2494_; 
lean_inc(v_auxDeclToFullName_2466_);
lean_inc_ref(v_decls_2465_);
lean_inc_ref(v_fvarIdToDecl_2464_);
v_isSharedCheck_2494_ = !lean_is_exclusive(v_lctx_2461_);
if (v_isSharedCheck_2494_ == 0)
{
lean_object* v_unused_2495_; lean_object* v_unused_2496_; lean_object* v_unused_2497_; 
v_unused_2495_ = lean_ctor_get(v_lctx_2461_, 2);
lean_dec(v_unused_2495_);
v_unused_2496_ = lean_ctor_get(v_lctx_2461_, 1);
lean_dec(v_unused_2496_);
v_unused_2497_ = lean_ctor_get(v_lctx_2461_, 0);
lean_dec(v_unused_2497_);
v___x_2469_ = v_lctx_2461_;
v_isShared_2470_ = v_isSharedCheck_2494_;
goto v_resetjp_2468_;
}
else
{
lean_dec(v_lctx_2461_);
v___x_2469_ = lean_box(0);
v_isShared_2470_ = v_isSharedCheck_2494_;
goto v_resetjp_2468_;
}
v_resetjp_2468_:
{
lean_object* v_val_2471_; lean_object* v___x_2473_; uint8_t v_isShared_2474_; uint8_t v_isSharedCheck_2493_; 
v_val_2471_ = lean_ctor_get(v___x_2467_, 0);
v_isSharedCheck_2493_ = !lean_is_exclusive(v___x_2467_);
if (v_isSharedCheck_2493_ == 0)
{
v___x_2473_ = v___x_2467_;
v_isShared_2474_ = v_isSharedCheck_2493_;
goto v_resetjp_2472_;
}
else
{
lean_inc(v_val_2471_);
lean_dec(v___x_2467_);
v___x_2473_ = lean_box(0);
v_isShared_2474_ = v_isSharedCheck_2493_;
goto v_resetjp_2472_;
}
v_resetjp_2472_:
{
lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v_decl_2477_; lean_object* v___y_2479_; lean_object* v___y_2480_; lean_object* v___y_2489_; lean_object* v_fvarId_2492_; 
v___x_2475_ = ((lean_object*)(l_Lean_LocalContext_modifyLocalDecl___closed__0));
v___x_2476_ = ((lean_object*)(l_Lean_LocalContext_modifyLocalDecl___closed__1));
v_decl_2477_ = lean_apply_1(v_f_2463_, v_val_2471_);
v_fvarId_2492_ = lean_ctor_get(v_decl_2477_, 1);
lean_inc(v_fvarId_2492_);
v___y_2489_ = v_fvarId_2492_;
goto v___jp_2488_;
v___jp_2478_:
{
lean_object* v___x_2482_; 
if (v_isShared_2474_ == 0)
{
lean_ctor_set(v___x_2473_, 0, v_decl_2477_);
v___x_2482_ = v___x_2473_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2487_; 
v_reuseFailAlloc_2487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2487_, 0, v_decl_2477_);
v___x_2482_ = v_reuseFailAlloc_2487_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
lean_object* v___x_2483_; lean_object* v___x_2485_; 
v___x_2483_ = l_Lean_PersistentArray_set___redArg(v_decls_2465_, v___y_2480_, v___x_2482_);
lean_dec(v___y_2480_);
if (v_isShared_2470_ == 0)
{
lean_ctor_set(v___x_2469_, 1, v___x_2483_);
lean_ctor_set(v___x_2469_, 0, v___y_2479_);
v___x_2485_ = v___x_2469_;
goto v_reusejp_2484_;
}
else
{
lean_object* v_reuseFailAlloc_2486_; 
v_reuseFailAlloc_2486_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2486_, 0, v___y_2479_);
lean_ctor_set(v_reuseFailAlloc_2486_, 1, v___x_2483_);
lean_ctor_set(v_reuseFailAlloc_2486_, 2, v_auxDeclToFullName_2466_);
v___x_2485_ = v_reuseFailAlloc_2486_;
goto v_reusejp_2484_;
}
v_reusejp_2484_:
{
return v___x_2485_;
}
}
}
v___jp_2488_:
{
lean_object* v___x_2490_; lean_object* v_index_2491_; 
lean_inc_ref(v_decl_2477_);
v___x_2490_ = l_Lean_PersistentHashMap_insert___redArg(v___x_2475_, v___x_2476_, v_fvarIdToDecl_2464_, v___y_2489_, v_decl_2477_);
v_index_2491_ = lean_ctor_get(v_decl_2477_, 0);
lean_inc(v_index_2491_);
v___y_2479_ = v___x_2490_;
v___y_2480_ = v_index_2491_;
goto v___jp_2478_;
}
}
}
}
else
{
lean_dec_ref(v_f_2463_);
return v_lctx_2461_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl___boxed(lean_object* v_lctx_2498_, lean_object* v_fvarId_2499_, lean_object* v_f_2500_){
_start:
{
lean_object* v_res_2501_; 
v_res_2501_ = l_Lean_LocalContext_modifyLocalDecl(v_lctx_2498_, v_fvarId_2499_, v_f_2500_);
lean_dec(v_fvarId_2499_);
return v_res_2501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(lean_object* v_f_2502_, lean_object* v_as_2503_, size_t v_i_2504_, size_t v_stop_2505_, lean_object* v_b_2506_){
_start:
{
lean_object* v___y_2508_; uint8_t v___x_2512_; 
v___x_2512_ = lean_usize_dec_eq(v_i_2504_, v_stop_2505_);
if (v___x_2512_ == 0)
{
lean_object* v___x_2513_; 
v___x_2513_ = lean_array_uget(v_as_2503_, v_i_2504_);
if (!lean_is_scalar(v___x_2513_))
{
lean_object* v_val_2514_; lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2541_; 
v_val_2514_ = lean_ctor_get(v___x_2513_, 0);
v_isSharedCheck_2541_ = !lean_is_exclusive(v___x_2513_);
if (v_isSharedCheck_2541_ == 0)
{
v___x_2516_ = v___x_2513_;
v_isShared_2517_ = v_isSharedCheck_2541_;
goto v_resetjp_2515_;
}
else
{
lean_inc(v_val_2514_);
lean_dec(v___x_2513_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2541_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
lean_object* v_fvarIdToDecl_2518_; lean_object* v_decls_2519_; lean_object* v_auxDeclToFullName_2520_; lean_object* v___x_2522_; uint8_t v_isShared_2523_; uint8_t v_isSharedCheck_2540_; 
v_fvarIdToDecl_2518_ = lean_ctor_get(v_b_2506_, 0);
v_decls_2519_ = lean_ctor_get(v_b_2506_, 1);
v_auxDeclToFullName_2520_ = lean_ctor_get(v_b_2506_, 2);
v_isSharedCheck_2540_ = !lean_is_exclusive(v_b_2506_);
if (v_isSharedCheck_2540_ == 0)
{
v___x_2522_ = v_b_2506_;
v_isShared_2523_ = v_isSharedCheck_2540_;
goto v_resetjp_2521_;
}
else
{
lean_inc(v_auxDeclToFullName_2520_);
lean_inc(v_decls_2519_);
lean_inc(v_fvarIdToDecl_2518_);
lean_dec(v_b_2506_);
v___x_2522_ = lean_box(0);
v_isShared_2523_ = v_isSharedCheck_2540_;
goto v_resetjp_2521_;
}
v_resetjp_2521_:
{
lean_object* v_decl_2524_; lean_object* v___y_2526_; lean_object* v___y_2527_; lean_object* v___y_2536_; lean_object* v_fvarId_2539_; 
lean_inc_ref(v_f_2502_);
v_decl_2524_ = lean_apply_1(v_f_2502_, v_val_2514_);
v_fvarId_2539_ = lean_ctor_get(v_decl_2524_, 1);
lean_inc(v_fvarId_2539_);
v___y_2536_ = v_fvarId_2539_;
goto v___jp_2535_;
v___jp_2525_:
{
lean_object* v___x_2529_; 
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 0, v_decl_2524_);
v___x_2529_ = v___x_2516_;
goto v_reusejp_2528_;
}
else
{
lean_object* v_reuseFailAlloc_2534_; 
v_reuseFailAlloc_2534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2534_, 0, v_decl_2524_);
v___x_2529_ = v_reuseFailAlloc_2534_;
goto v_reusejp_2528_;
}
v_reusejp_2528_:
{
lean_object* v___x_2530_; lean_object* v___x_2532_; 
v___x_2530_ = l_Lean_PersistentArray_set___redArg(v_decls_2519_, v___y_2527_, v___x_2529_);
lean_dec(v___y_2527_);
if (v_isShared_2523_ == 0)
{
lean_ctor_set(v___x_2522_, 1, v___x_2530_);
lean_ctor_set(v___x_2522_, 0, v___y_2526_);
v___x_2532_ = v___x_2522_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2533_; 
v_reuseFailAlloc_2533_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2533_, 0, v___y_2526_);
lean_ctor_set(v_reuseFailAlloc_2533_, 1, v___x_2530_);
lean_ctor_set(v_reuseFailAlloc_2533_, 2, v_auxDeclToFullName_2520_);
v___x_2532_ = v_reuseFailAlloc_2533_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
v___y_2508_ = v___x_2532_;
goto v___jp_2507_;
}
}
}
v___jp_2535_:
{
lean_object* v___x_2537_; lean_object* v_index_2538_; 
lean_inc_ref(v_decl_2524_);
v___x_2537_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2518_, v___y_2536_, v_decl_2524_);
v_index_2538_ = lean_ctor_get(v_decl_2524_, 0);
lean_inc(v_index_2538_);
v___y_2526_ = v___x_2537_;
v___y_2527_ = v_index_2538_;
goto v___jp_2525_;
}
}
}
}
else
{
v___y_2508_ = v_b_2506_;
goto v___jp_2507_;
}
}
else
{
lean_dec_ref(v_f_2502_);
return v_b_2506_;
}
v___jp_2507_:
{
size_t v___x_2509_; size_t v___x_2510_; 
v___x_2509_ = ((size_t)1ULL);
v___x_2510_ = lean_usize_add(v_i_2504_, v___x_2509_);
v_i_2504_ = v___x_2510_;
v_b_2506_ = v___y_2508_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1___boxed(lean_object* v_f_2542_, lean_object* v_as_2543_, lean_object* v_i_2544_, lean_object* v_stop_2545_, lean_object* v_b_2546_){
_start:
{
size_t v_i_boxed_2547_; size_t v_stop_boxed_2548_; lean_object* v_res_2549_; 
v_i_boxed_2547_ = lean_unbox_usize(v_i_2544_);
lean_dec(v_i_2544_);
v_stop_boxed_2548_ = lean_unbox_usize(v_stop_2545_);
lean_dec(v_stop_2545_);
v_res_2549_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2542_, v_as_2543_, v_i_boxed_2547_, v_stop_boxed_2548_, v_b_2546_);
lean_dec_ref(v_as_2543_);
return v_res_2549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(lean_object* v_f_2550_, lean_object* v_x_2551_, lean_object* v_x_2552_){
_start:
{
if (lean_ptr_tag(v_x_2551_) == 0)
{
lean_object* v_cs_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; uint8_t v___x_2556_; 
v_cs_2553_ = lean_ctor_get(v_x_2551_, 0);
v___x_2554_ = lean_unsigned_to_nat(0u);
v___x_2555_ = lean_array_get_size(v_cs_2553_);
v___x_2556_ = lean_nat_dec_lt(v___x_2554_, v___x_2555_);
if (v___x_2556_ == 0)
{
lean_dec_ref(v_f_2550_);
return v_x_2552_;
}
else
{
size_t v___x_2557_; size_t v___x_2558_; lean_object* v___x_2559_; 
v___x_2557_ = ((size_t)0ULL);
v___x_2558_ = lean_usize_of_nat(v___x_2555_);
v___x_2559_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2550_, v_cs_2553_, v___x_2557_, v___x_2558_, v_x_2552_);
return v___x_2559_;
}
}
else
{
lean_object* v_vs_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; uint8_t v___x_2563_; 
v_vs_2560_ = lean_ctor_get(v_x_2551_, 0);
v___x_2561_ = lean_unsigned_to_nat(0u);
v___x_2562_ = lean_array_get_size(v_vs_2560_);
v___x_2563_ = lean_nat_dec_lt(v___x_2561_, v___x_2562_);
if (v___x_2563_ == 0)
{
lean_dec_ref(v_f_2550_);
return v_x_2552_;
}
else
{
size_t v___x_2564_; size_t v___x_2565_; lean_object* v___x_2566_; 
v___x_2564_ = ((size_t)0ULL);
v___x_2565_ = lean_usize_of_nat(v___x_2562_);
v___x_2566_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2550_, v_vs_2560_, v___x_2564_, v___x_2565_, v_x_2552_);
return v___x_2566_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(lean_object* v_f_2567_, lean_object* v_as_2568_, size_t v_i_2569_, size_t v_stop_2570_, lean_object* v_b_2571_){
_start:
{
uint8_t v___x_2572_; 
v___x_2572_ = lean_usize_dec_eq(v_i_2569_, v_stop_2570_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2573_; lean_object* v___x_2574_; size_t v___x_2575_; size_t v___x_2576_; 
v___x_2573_ = lean_array_uget_borrowed(v_as_2568_, v_i_2569_);
lean_inc_ref(v_f_2567_);
v___x_2574_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2567_, v___x_2573_, v_b_2571_);
v___x_2575_ = ((size_t)1ULL);
v___x_2576_ = lean_usize_add(v_i_2569_, v___x_2575_);
v_i_2569_ = v___x_2576_;
v_b_2571_ = v___x_2574_;
goto _start;
}
else
{
lean_dec_ref(v_f_2567_);
return v_b_2571_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1___boxed(lean_object* v_f_2578_, lean_object* v_as_2579_, lean_object* v_i_2580_, lean_object* v_stop_2581_, lean_object* v_b_2582_){
_start:
{
size_t v_i_boxed_2583_; size_t v_stop_boxed_2584_; lean_object* v_res_2585_; 
v_i_boxed_2583_ = lean_unbox_usize(v_i_2580_);
lean_dec(v_i_2580_);
v_stop_boxed_2584_ = lean_unbox_usize(v_stop_2581_);
lean_dec(v_stop_2581_);
v_res_2585_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2578_, v_as_2579_, v_i_boxed_2583_, v_stop_boxed_2584_, v_b_2582_);
lean_dec_ref(v_as_2579_);
return v_res_2585_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2___boxed(lean_object* v_f_2586_, lean_object* v_x_2587_, lean_object* v_x_2588_){
_start:
{
lean_object* v_res_2589_; 
v_res_2589_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2586_, v_x_2587_, v_x_2588_);
lean_dec_ref(v_x_2587_);
return v_res_2589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(lean_object* v_f_2590_, lean_object* v_x_2591_, size_t v_x_2592_, size_t v_x_2593_, lean_object* v_x_2594_){
_start:
{
if (lean_ptr_tag(v_x_2591_) == 0)
{
lean_object* v_cs_2595_; lean_object* v___x_2596_; size_t v___x_2597_; lean_object* v_j_2598_; lean_object* v___x_2599_; size_t v___x_2600_; size_t v___x_2601_; size_t v___x_2602_; size_t v___x_2603_; size_t v___x_2604_; size_t v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; uint8_t v___x_2610_; 
v_cs_2595_ = lean_ctor_get(v_x_2591_, 0);
v___x_2596_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_2597_ = lean_usize_shift_right(v_x_2592_, v_x_2593_);
v_j_2598_ = lean_usize_to_nat(v___x_2597_);
v___x_2599_ = lean_array_get_borrowed(v___x_2596_, v_cs_2595_, v_j_2598_);
v___x_2600_ = ((size_t)1ULL);
v___x_2601_ = lean_usize_shift_left(v___x_2600_, v_x_2593_);
v___x_2602_ = lean_usize_sub(v___x_2601_, v___x_2600_);
v___x_2603_ = lean_usize_land(v_x_2592_, v___x_2602_);
v___x_2604_ = ((size_t)5ULL);
v___x_2605_ = lean_usize_sub(v_x_2593_, v___x_2604_);
lean_inc_ref(v_f_2590_);
v___x_2606_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2590_, v___x_2599_, v___x_2603_, v___x_2605_, v_x_2594_);
v___x_2607_ = lean_unsigned_to_nat(1u);
v___x_2608_ = lean_nat_add(v_j_2598_, v___x_2607_);
lean_dec(v_j_2598_);
v___x_2609_ = lean_array_get_size(v_cs_2595_);
v___x_2610_ = lean_nat_dec_lt(v___x_2608_, v___x_2609_);
if (v___x_2610_ == 0)
{
lean_dec(v___x_2608_);
lean_dec_ref(v_f_2590_);
return v___x_2606_;
}
else
{
size_t v___x_2611_; size_t v___x_2612_; lean_object* v___x_2613_; 
v___x_2611_ = lean_usize_of_nat(v___x_2608_);
lean_dec(v___x_2608_);
v___x_2612_ = lean_usize_of_nat(v___x_2609_);
v___x_2613_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2590_, v_cs_2595_, v___x_2611_, v___x_2612_, v___x_2606_);
return v___x_2613_;
}
}
else
{
lean_object* v_vs_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; uint8_t v___x_2617_; 
v_vs_2614_ = lean_ctor_get(v_x_2591_, 0);
v___x_2615_ = lean_usize_to_nat(v_x_2592_);
v___x_2616_ = lean_array_get_size(v_vs_2614_);
v___x_2617_ = lean_nat_dec_lt(v___x_2615_, v___x_2616_);
if (v___x_2617_ == 0)
{
lean_dec(v___x_2615_);
lean_dec_ref(v_f_2590_);
return v_x_2594_;
}
else
{
size_t v___x_2618_; size_t v___x_2619_; lean_object* v___x_2620_; 
v___x_2618_ = lean_usize_of_nat(v___x_2615_);
lean_dec(v___x_2615_);
v___x_2619_ = lean_usize_of_nat(v___x_2616_);
v___x_2620_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2590_, v_vs_2614_, v___x_2618_, v___x_2619_, v_x_2594_);
return v___x_2620_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0___boxed(lean_object* v_f_2621_, lean_object* v_x_2622_, lean_object* v_x_2623_, lean_object* v_x_2624_, lean_object* v_x_2625_){
_start:
{
size_t v_x_1046__boxed_2626_; size_t v_x_1047__boxed_2627_; lean_object* v_res_2628_; 
v_x_1046__boxed_2626_ = lean_unbox_usize(v_x_2623_);
lean_dec(v_x_2623_);
v_x_1047__boxed_2627_ = lean_unbox_usize(v_x_2624_);
lean_dec(v_x_2624_);
v_res_2628_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2621_, v_x_2622_, v_x_1046__boxed_2626_, v_x_1047__boxed_2627_, v_x_2625_);
lean_dec_ref(v_x_2622_);
return v_res_2628_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(lean_object* v_f_2629_, lean_object* v_t_2630_, lean_object* v_init_2631_, lean_object* v_start_2632_){
_start:
{
lean_object* v___x_2633_; uint8_t v___x_2634_; 
v___x_2633_ = lean_unsigned_to_nat(0u);
v___x_2634_ = lean_nat_dec_eq(v_start_2632_, v___x_2633_);
if (v___x_2634_ == 0)
{
lean_object* v_root_2635_; lean_object* v_tail_2636_; size_t v_shift_2637_; lean_object* v_tailOff_2638_; uint8_t v___x_2639_; 
v_root_2635_ = lean_ctor_get(v_t_2630_, 0);
v_tail_2636_ = lean_ctor_get(v_t_2630_, 1);
v_shift_2637_ = lean_ctor_get_usize(v_t_2630_, 4);
v_tailOff_2638_ = lean_ctor_get(v_t_2630_, 3);
v___x_2639_ = lean_nat_dec_le(v_tailOff_2638_, v_start_2632_);
if (v___x_2639_ == 0)
{
size_t v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; uint8_t v___x_2643_; 
v___x_2640_ = lean_usize_of_nat(v_start_2632_);
lean_inc_ref(v_f_2629_);
v___x_2641_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2629_, v_root_2635_, v___x_2640_, v_shift_2637_, v_init_2631_);
v___x_2642_ = lean_array_get_size(v_tail_2636_);
v___x_2643_ = lean_nat_dec_lt(v___x_2633_, v___x_2642_);
if (v___x_2643_ == 0)
{
lean_dec_ref(v_f_2629_);
return v___x_2641_;
}
else
{
size_t v___x_2644_; size_t v___x_2645_; lean_object* v___x_2646_; 
v___x_2644_ = ((size_t)0ULL);
v___x_2645_ = lean_usize_of_nat(v___x_2642_);
v___x_2646_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2629_, v_tail_2636_, v___x_2644_, v___x_2645_, v___x_2641_);
return v___x_2646_;
}
}
else
{
lean_object* v___x_2647_; lean_object* v___x_2648_; uint8_t v___x_2649_; 
v___x_2647_ = lean_nat_sub(v_start_2632_, v_tailOff_2638_);
v___x_2648_ = lean_array_get_size(v_tail_2636_);
v___x_2649_ = lean_nat_dec_lt(v___x_2647_, v___x_2648_);
if (v___x_2649_ == 0)
{
lean_dec(v___x_2647_);
lean_dec_ref(v_f_2629_);
return v_init_2631_;
}
else
{
size_t v___x_2650_; size_t v___x_2651_; lean_object* v___x_2652_; 
v___x_2650_ = lean_usize_of_nat(v___x_2647_);
lean_dec(v___x_2647_);
v___x_2651_ = lean_usize_of_nat(v___x_2648_);
v___x_2652_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2629_, v_tail_2636_, v___x_2650_, v___x_2651_, v_init_2631_);
return v___x_2652_;
}
}
}
else
{
lean_object* v_root_2653_; lean_object* v_tail_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; uint8_t v___x_2657_; 
v_root_2653_ = lean_ctor_get(v_t_2630_, 0);
v_tail_2654_ = lean_ctor_get(v_t_2630_, 1);
lean_inc_ref(v_f_2629_);
v___x_2655_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2629_, v_root_2653_, v_init_2631_);
v___x_2656_ = lean_array_get_size(v_tail_2654_);
v___x_2657_ = lean_nat_dec_lt(v___x_2633_, v___x_2656_);
if (v___x_2657_ == 0)
{
lean_dec_ref(v_f_2629_);
return v___x_2655_;
}
else
{
size_t v___x_2658_; size_t v___x_2659_; lean_object* v___x_2660_; 
v___x_2658_ = ((size_t)0ULL);
v___x_2659_ = lean_usize_of_nat(v___x_2656_);
v___x_2660_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2629_, v_tail_2654_, v___x_2658_, v___x_2659_, v___x_2655_);
return v___x_2660_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0___boxed(lean_object* v_f_2661_, lean_object* v_t_2662_, lean_object* v_init_2663_, lean_object* v_start_2664_){
_start:
{
lean_object* v_res_2665_; 
v_res_2665_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(v_f_2661_, v_t_2662_, v_init_2663_, v_start_2664_);
lean_dec(v_start_2664_);
lean_dec_ref(v_t_2662_);
return v_res_2665_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecls(lean_object* v_lctx_2666_, lean_object* v_f_2667_){
_start:
{
lean_object* v_decls_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; 
v_decls_2668_ = lean_ctor_get(v_lctx_2666_, 1);
lean_inc_ref(v_decls_2668_);
v___x_2669_ = lean_unsigned_to_nat(0u);
v___x_2670_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(v_f_2667_, v_decls_2668_, v_lctx_2666_, v___x_2669_);
lean_dec_ref(v_decls_2668_);
return v___x_2670_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind(lean_object* v_lctx_2671_, lean_object* v_fvarId_2672_, uint8_t v_kind_2673_){
_start:
{
lean_object* v_fvarIdToDecl_2674_; lean_object* v_decls_2675_; lean_object* v_auxDeclToFullName_2676_; lean_object* v___x_2677_; 
v_fvarIdToDecl_2674_ = lean_ctor_get(v_lctx_2671_, 0);
v_decls_2675_ = lean_ctor_get(v_lctx_2671_, 1);
v_auxDeclToFullName_2676_ = lean_ctor_get(v_lctx_2671_, 2);
v___x_2677_ = lean_local_ctx_find(v_lctx_2671_, v_fvarId_2672_);
if (!lean_is_scalar(v___x_2677_))
{
lean_object* v___x_2679_; uint8_t v_isShared_2680_; uint8_t v_isSharedCheck_2702_; 
lean_inc(v_auxDeclToFullName_2676_);
lean_inc_ref(v_decls_2675_);
lean_inc_ref(v_fvarIdToDecl_2674_);
v_isSharedCheck_2702_ = !lean_is_exclusive(v_lctx_2671_);
if (v_isSharedCheck_2702_ == 0)
{
lean_object* v_unused_2703_; lean_object* v_unused_2704_; lean_object* v_unused_2705_; 
v_unused_2703_ = lean_ctor_get(v_lctx_2671_, 2);
lean_dec(v_unused_2703_);
v_unused_2704_ = lean_ctor_get(v_lctx_2671_, 1);
lean_dec(v_unused_2704_);
v_unused_2705_ = lean_ctor_get(v_lctx_2671_, 0);
lean_dec(v_unused_2705_);
v___x_2679_ = v_lctx_2671_;
v_isShared_2680_ = v_isSharedCheck_2702_;
goto v_resetjp_2678_;
}
else
{
lean_dec(v_lctx_2671_);
v___x_2679_ = lean_box(0);
v_isShared_2680_ = v_isSharedCheck_2702_;
goto v_resetjp_2678_;
}
v_resetjp_2678_:
{
lean_object* v_val_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2701_; 
v_val_2681_ = lean_ctor_get(v___x_2677_, 0);
v_isSharedCheck_2701_ = !lean_is_exclusive(v___x_2677_);
if (v_isSharedCheck_2701_ == 0)
{
v___x_2683_ = v___x_2677_;
v_isShared_2684_ = v_isSharedCheck_2701_;
goto v_resetjp_2682_;
}
else
{
lean_inc(v_val_2681_);
lean_dec(v___x_2677_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2701_;
goto v_resetjp_2682_;
}
v_resetjp_2682_:
{
lean_object* v_decl_2685_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v___y_2697_; lean_object* v_fvarId_2700_; 
v_decl_2685_ = l_Lean_LocalDecl_setKind(v_val_2681_, v_kind_2673_);
v_fvarId_2700_ = lean_ctor_get(v_decl_2685_, 1);
lean_inc(v_fvarId_2700_);
v___y_2697_ = v_fvarId_2700_;
goto v___jp_2696_;
v___jp_2686_:
{
lean_object* v___x_2690_; 
if (v_isShared_2684_ == 0)
{
lean_ctor_set(v___x_2683_, 0, v_decl_2685_);
v___x_2690_ = v___x_2683_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2695_; 
v_reuseFailAlloc_2695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2695_, 0, v_decl_2685_);
v___x_2690_ = v_reuseFailAlloc_2695_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
lean_object* v___x_2691_; lean_object* v___x_2693_; 
v___x_2691_ = l_Lean_PersistentArray_set___redArg(v_decls_2675_, v___y_2688_, v___x_2690_);
lean_dec(v___y_2688_);
if (v_isShared_2680_ == 0)
{
lean_ctor_set(v___x_2679_, 1, v___x_2691_);
lean_ctor_set(v___x_2679_, 0, v___y_2687_);
v___x_2693_ = v___x_2679_;
goto v_reusejp_2692_;
}
else
{
lean_object* v_reuseFailAlloc_2694_; 
v_reuseFailAlloc_2694_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2694_, 0, v___y_2687_);
lean_ctor_set(v_reuseFailAlloc_2694_, 1, v___x_2691_);
lean_ctor_set(v_reuseFailAlloc_2694_, 2, v_auxDeclToFullName_2676_);
v___x_2693_ = v_reuseFailAlloc_2694_;
goto v_reusejp_2692_;
}
v_reusejp_2692_:
{
return v___x_2693_;
}
}
}
v___jp_2696_:
{
lean_object* v___x_2698_; lean_object* v_index_2699_; 
lean_inc_ref(v_decl_2685_);
v___x_2698_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2674_, v___y_2697_, v_decl_2685_);
v_index_2699_ = lean_ctor_get(v_decl_2685_, 0);
lean_inc(v_index_2699_);
v___y_2687_ = v___x_2698_;
v___y_2688_ = v_index_2699_;
goto v___jp_2686_;
}
}
}
}
else
{
return v_lctx_2671_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind___boxed(lean_object* v_lctx_2706_, lean_object* v_fvarId_2707_, lean_object* v_kind_2708_){
_start:
{
uint8_t v_kind_boxed_2709_; lean_object* v_res_2710_; 
v_kind_boxed_2709_ = lean_unbox(v_kind_2708_);
v_res_2710_ = l_Lean_LocalContext_setKind(v_lctx_2706_, v_fvarId_2707_, v_kind_boxed_2709_);
lean_dec(v_fvarId_2707_);
return v_res_2710_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo(lean_object* v_lctx_2711_, lean_object* v_fvarId_2712_, uint8_t v_bi_2713_){
_start:
{
lean_object* v_fvarIdToDecl_2714_; lean_object* v_decls_2715_; lean_object* v_auxDeclToFullName_2716_; lean_object* v___x_2717_; 
v_fvarIdToDecl_2714_ = lean_ctor_get(v_lctx_2711_, 0);
v_decls_2715_ = lean_ctor_get(v_lctx_2711_, 1);
v_auxDeclToFullName_2716_ = lean_ctor_get(v_lctx_2711_, 2);
v___x_2717_ = lean_local_ctx_find(v_lctx_2711_, v_fvarId_2712_);
if (!lean_is_scalar(v___x_2717_))
{
lean_object* v___x_2719_; uint8_t v_isShared_2720_; uint8_t v_isSharedCheck_2742_; 
lean_inc(v_auxDeclToFullName_2716_);
lean_inc_ref(v_decls_2715_);
lean_inc_ref(v_fvarIdToDecl_2714_);
v_isSharedCheck_2742_ = !lean_is_exclusive(v_lctx_2711_);
if (v_isSharedCheck_2742_ == 0)
{
lean_object* v_unused_2743_; lean_object* v_unused_2744_; lean_object* v_unused_2745_; 
v_unused_2743_ = lean_ctor_get(v_lctx_2711_, 2);
lean_dec(v_unused_2743_);
v_unused_2744_ = lean_ctor_get(v_lctx_2711_, 1);
lean_dec(v_unused_2744_);
v_unused_2745_ = lean_ctor_get(v_lctx_2711_, 0);
lean_dec(v_unused_2745_);
v___x_2719_ = v_lctx_2711_;
v_isShared_2720_ = v_isSharedCheck_2742_;
goto v_resetjp_2718_;
}
else
{
lean_dec(v_lctx_2711_);
v___x_2719_ = lean_box(0);
v_isShared_2720_ = v_isSharedCheck_2742_;
goto v_resetjp_2718_;
}
v_resetjp_2718_:
{
lean_object* v_val_2721_; lean_object* v___x_2723_; uint8_t v_isShared_2724_; uint8_t v_isSharedCheck_2741_; 
v_val_2721_ = lean_ctor_get(v___x_2717_, 0);
v_isSharedCheck_2741_ = !lean_is_exclusive(v___x_2717_);
if (v_isSharedCheck_2741_ == 0)
{
v___x_2723_ = v___x_2717_;
v_isShared_2724_ = v_isSharedCheck_2741_;
goto v_resetjp_2722_;
}
else
{
lean_inc(v_val_2721_);
lean_dec(v___x_2717_);
v___x_2723_ = lean_box(0);
v_isShared_2724_ = v_isSharedCheck_2741_;
goto v_resetjp_2722_;
}
v_resetjp_2722_:
{
lean_object* v_decl_2725_; lean_object* v___y_2727_; lean_object* v___y_2728_; lean_object* v___y_2737_; lean_object* v_fvarId_2740_; 
v_decl_2725_ = l_Lean_LocalDecl_setBinderInfo(v_val_2721_, v_bi_2713_);
v_fvarId_2740_ = lean_ctor_get(v_decl_2725_, 1);
lean_inc(v_fvarId_2740_);
v___y_2737_ = v_fvarId_2740_;
goto v___jp_2736_;
v___jp_2726_:
{
lean_object* v___x_2730_; 
if (v_isShared_2724_ == 0)
{
lean_ctor_set(v___x_2723_, 0, v_decl_2725_);
v___x_2730_ = v___x_2723_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2735_; 
v_reuseFailAlloc_2735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2735_, 0, v_decl_2725_);
v___x_2730_ = v_reuseFailAlloc_2735_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
lean_object* v___x_2731_; lean_object* v___x_2733_; 
v___x_2731_ = l_Lean_PersistentArray_set___redArg(v_decls_2715_, v___y_2728_, v___x_2730_);
lean_dec(v___y_2728_);
if (v_isShared_2720_ == 0)
{
lean_ctor_set(v___x_2719_, 1, v___x_2731_);
lean_ctor_set(v___x_2719_, 0, v___y_2727_);
v___x_2733_ = v___x_2719_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v___y_2727_);
lean_ctor_set(v_reuseFailAlloc_2734_, 1, v___x_2731_);
lean_ctor_set(v_reuseFailAlloc_2734_, 2, v_auxDeclToFullName_2716_);
v___x_2733_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2732_;
}
v_reusejp_2732_:
{
return v___x_2733_;
}
}
}
v___jp_2736_:
{
lean_object* v___x_2738_; lean_object* v_index_2739_; 
lean_inc_ref(v_decl_2725_);
v___x_2738_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2714_, v___y_2737_, v_decl_2725_);
v_index_2739_ = lean_ctor_get(v_decl_2725_, 0);
lean_inc(v_index_2739_);
v___y_2727_ = v___x_2738_;
v___y_2728_ = v_index_2739_;
goto v___jp_2726_;
}
}
}
}
else
{
return v_lctx_2711_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo___boxed(lean_object* v_lctx_2746_, lean_object* v_fvarId_2747_, lean_object* v_bi_2748_){
_start:
{
uint8_t v_bi_boxed_2749_; lean_object* v_res_2750_; 
v_bi_boxed_2749_ = lean_unbox(v_bi_2748_);
v_res_2750_ = l_Lean_LocalContext_setBinderInfo(v_lctx_2746_, v_fvarId_2747_, v_bi_boxed_2749_);
lean_dec(v_fvarId_2747_);
return v_res_2750_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType(lean_object* v_lctx_2751_, lean_object* v_fvarId_2752_, lean_object* v_type_2753_){
_start:
{
lean_object* v_fvarIdToDecl_2754_; lean_object* v_decls_2755_; lean_object* v_auxDeclToFullName_2756_; lean_object* v___x_2757_; 
v_fvarIdToDecl_2754_ = lean_ctor_get(v_lctx_2751_, 0);
v_decls_2755_ = lean_ctor_get(v_lctx_2751_, 1);
v_auxDeclToFullName_2756_ = lean_ctor_get(v_lctx_2751_, 2);
v___x_2757_ = lean_local_ctx_find(v_lctx_2751_, v_fvarId_2752_);
if (!lean_is_scalar(v___x_2757_))
{
lean_object* v___x_2759_; uint8_t v_isShared_2760_; uint8_t v_isSharedCheck_2782_; 
lean_inc(v_auxDeclToFullName_2756_);
lean_inc_ref(v_decls_2755_);
lean_inc_ref(v_fvarIdToDecl_2754_);
v_isSharedCheck_2782_ = !lean_is_exclusive(v_lctx_2751_);
if (v_isSharedCheck_2782_ == 0)
{
lean_object* v_unused_2783_; lean_object* v_unused_2784_; lean_object* v_unused_2785_; 
v_unused_2783_ = lean_ctor_get(v_lctx_2751_, 2);
lean_dec(v_unused_2783_);
v_unused_2784_ = lean_ctor_get(v_lctx_2751_, 1);
lean_dec(v_unused_2784_);
v_unused_2785_ = lean_ctor_get(v_lctx_2751_, 0);
lean_dec(v_unused_2785_);
v___x_2759_ = v_lctx_2751_;
v_isShared_2760_ = v_isSharedCheck_2782_;
goto v_resetjp_2758_;
}
else
{
lean_dec(v_lctx_2751_);
v___x_2759_ = lean_box(0);
v_isShared_2760_ = v_isSharedCheck_2782_;
goto v_resetjp_2758_;
}
v_resetjp_2758_:
{
lean_object* v_val_2761_; lean_object* v___x_2763_; uint8_t v_isShared_2764_; uint8_t v_isSharedCheck_2781_; 
v_val_2761_ = lean_ctor_get(v___x_2757_, 0);
v_isSharedCheck_2781_ = !lean_is_exclusive(v___x_2757_);
if (v_isSharedCheck_2781_ == 0)
{
v___x_2763_ = v___x_2757_;
v_isShared_2764_ = v_isSharedCheck_2781_;
goto v_resetjp_2762_;
}
else
{
lean_inc(v_val_2761_);
lean_dec(v___x_2757_);
v___x_2763_ = lean_box(0);
v_isShared_2764_ = v_isSharedCheck_2781_;
goto v_resetjp_2762_;
}
v_resetjp_2762_:
{
lean_object* v_decl_2765_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2777_; lean_object* v_fvarId_2780_; 
v_decl_2765_ = l_Lean_LocalDecl_setType(v_val_2761_, v_type_2753_);
v_fvarId_2780_ = lean_ctor_get(v_decl_2765_, 1);
lean_inc(v_fvarId_2780_);
v___y_2777_ = v_fvarId_2780_;
goto v___jp_2776_;
v___jp_2766_:
{
lean_object* v___x_2770_; 
if (v_isShared_2764_ == 0)
{
lean_ctor_set(v___x_2763_, 0, v_decl_2765_);
v___x_2770_ = v___x_2763_;
goto v_reusejp_2769_;
}
else
{
lean_object* v_reuseFailAlloc_2775_; 
v_reuseFailAlloc_2775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2775_, 0, v_decl_2765_);
v___x_2770_ = v_reuseFailAlloc_2775_;
goto v_reusejp_2769_;
}
v_reusejp_2769_:
{
lean_object* v___x_2771_; lean_object* v___x_2773_; 
v___x_2771_ = l_Lean_PersistentArray_set___redArg(v_decls_2755_, v___y_2768_, v___x_2770_);
lean_dec(v___y_2768_);
if (v_isShared_2760_ == 0)
{
lean_ctor_set(v___x_2759_, 1, v___x_2771_);
lean_ctor_set(v___x_2759_, 0, v___y_2767_);
v___x_2773_ = v___x_2759_;
goto v_reusejp_2772_;
}
else
{
lean_object* v_reuseFailAlloc_2774_; 
v_reuseFailAlloc_2774_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2774_, 0, v___y_2767_);
lean_ctor_set(v_reuseFailAlloc_2774_, 1, v___x_2771_);
lean_ctor_set(v_reuseFailAlloc_2774_, 2, v_auxDeclToFullName_2756_);
v___x_2773_ = v_reuseFailAlloc_2774_;
goto v_reusejp_2772_;
}
v_reusejp_2772_:
{
return v___x_2773_;
}
}
}
v___jp_2776_:
{
lean_object* v___x_2778_; lean_object* v_index_2779_; 
lean_inc_ref(v_decl_2765_);
v___x_2778_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2754_, v___y_2777_, v_decl_2765_);
v_index_2779_ = lean_ctor_get(v_decl_2765_, 0);
lean_inc(v_index_2779_);
v___y_2767_ = v___x_2778_;
v___y_2768_ = v_index_2779_;
goto v___jp_2766_;
}
}
}
}
else
{
lean_dec_ref(v_type_2753_);
return v_lctx_2751_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType___boxed(lean_object* v_lctx_2786_, lean_object* v_fvarId_2787_, lean_object* v_type_2788_){
_start:
{
lean_object* v_res_2789_; 
v_res_2789_ = l_Lean_LocalContext_setType(v_lctx_2786_, v_fvarId_2787_, v_type_2788_);
lean_dec(v_fvarId_2787_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_num_indices(lean_object* v_lctx_2790_){
_start:
{
lean_object* v_decls_2791_; lean_object* v_size_2792_; 
v_decls_2791_ = lean_ctor_get(v_lctx_2790_, 1);
v_size_2792_ = lean_ctor_get(v_decls_2791_, 2);
lean_inc(v_size_2792_);
return v_size_2792_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_numIndices___boxed(lean_object* v_lctx_2793_){
_start:
{
lean_object* v_res_2794_; 
v_res_2794_ = lean_local_ctx_num_indices(v_lctx_2793_);
lean_dec_ref(v_lctx_2793_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f(lean_object* v_lctx_2795_, lean_object* v_i_2796_){
_start:
{
lean_object* v_decls_2797_; lean_object* v_size_2798_; lean_object* v___x_2799_; uint8_t v___x_2800_; 
v_decls_2797_ = lean_ctor_get(v_lctx_2795_, 1);
v_size_2798_ = lean_ctor_get(v_decls_2797_, 2);
v___x_2799_ = lean_box(0);
v___x_2800_ = lean_nat_dec_lt(v_i_2796_, v_size_2798_);
if (v___x_2800_ == 0)
{
lean_object* v___x_2801_; 
v___x_2801_ = l_outOfBounds___redArg(v___x_2799_);
return v___x_2801_;
}
else
{
lean_object* v___x_2802_; 
v___x_2802_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2799_, v_decls_2797_, v_i_2796_);
return v___x_2802_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f___boxed(lean_object* v_lctx_2803_, lean_object* v_i_2804_){
_start:
{
lean_object* v_res_2805_; 
v_res_2805_ = l_Lean_LocalContext_getAt_x3f(v_lctx_2803_, v_i_2804_);
lean_dec(v_i_2804_);
lean_dec_ref(v_lctx_2803_);
return v_res_2805_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___lam__0(lean_object* v_toPure_2806_, lean_object* v_f_2807_, lean_object* v_b_2808_, lean_object* v_decl_2809_){
_start:
{
if (!lean_is_scalar(v_decl_2809_))
{
lean_object* v_val_2811_; lean_object* v___x_2812_; 
lean_dec(v_toPure_2806_);
v_val_2811_ = lean_ctor_get(v_decl_2809_, 0);
lean_inc(v_val_2811_);
lean_dec_ref_known(v_decl_2809_, 1);
v___x_2812_ = lean_apply_2(v_f_2807_, v_b_2808_, v_val_2811_);
return v___x_2812_;
}
else
{
lean_object* v___x_2810_; 
lean_dec(v_f_2807_);
v___x_2810_ = lean_apply_2(v_toPure_2806_, lean_box(0), v_b_2808_);
return v___x_2810_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg(lean_object* v_inst_2813_, lean_object* v_lctx_2814_, lean_object* v_f_2815_, lean_object* v_init_2816_, lean_object* v_start_2817_){
_start:
{
lean_object* v_toApplicative_2818_; lean_object* v_decls_2819_; lean_object* v_toPure_2820_; lean_object* v___f_2821_; lean_object* v___x_2822_; 
v_toApplicative_2818_ = lean_ctor_get(v_inst_2813_, 0);
v_decls_2819_ = lean_ctor_get(v_lctx_2814_, 1);
lean_inc_ref(v_decls_2819_);
lean_dec_ref(v_lctx_2814_);
v_toPure_2820_ = lean_ctor_get(v_toApplicative_2818_, 1);
lean_inc(v_toPure_2820_);
v___f_2821_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2821_, 0, v_toPure_2820_);
lean_closure_set(v___f_2821_, 1, v_f_2815_);
v___x_2822_ = l_Lean_PersistentArray_foldlM___redArg(v_inst_2813_, v_decls_2819_, v___f_2821_, v_init_2816_, v_start_2817_);
return v___x_2822_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___boxed(lean_object* v_inst_2823_, lean_object* v_lctx_2824_, lean_object* v_f_2825_, lean_object* v_init_2826_, lean_object* v_start_2827_){
_start:
{
lean_object* v_res_2828_; 
v_res_2828_ = l_Lean_LocalContext_foldlM___redArg(v_inst_2823_, v_lctx_2824_, v_f_2825_, v_init_2826_, v_start_2827_);
lean_dec(v_start_2827_);
return v_res_2828_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM(lean_object* v_m_2829_, lean_object* v_00_u03b2_2830_, lean_object* v_inst_2831_, lean_object* v_lctx_2832_, lean_object* v_f_2833_, lean_object* v_init_2834_, lean_object* v_start_2835_){
_start:
{
lean_object* v___x_2836_; 
v___x_2836_ = l_Lean_LocalContext_foldlM___redArg(v_inst_2831_, v_lctx_2832_, v_f_2833_, v_init_2834_, v_start_2835_);
return v___x_2836_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___boxed(lean_object* v_m_2837_, lean_object* v_00_u03b2_2838_, lean_object* v_inst_2839_, lean_object* v_lctx_2840_, lean_object* v_f_2841_, lean_object* v_init_2842_, lean_object* v_start_2843_){
_start:
{
lean_object* v_res_2844_; 
v_res_2844_ = l_Lean_LocalContext_foldlM(v_m_2837_, v_00_u03b2_2838_, v_inst_2839_, v_lctx_2840_, v_f_2841_, v_init_2842_, v_start_2843_);
lean_dec(v_start_2843_);
return v_res_2844_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg___lam__0(lean_object* v_toPure_2845_, lean_object* v_f_2846_, lean_object* v_decl_2847_, lean_object* v_b_2848_){
_start:
{
if (!lean_is_scalar(v_decl_2847_))
{
lean_object* v_val_2850_; lean_object* v___x_2851_; 
lean_dec(v_toPure_2845_);
v_val_2850_ = lean_ctor_get(v_decl_2847_, 0);
lean_inc(v_val_2850_);
lean_dec_ref_known(v_decl_2847_, 1);
v___x_2851_ = lean_apply_2(v_f_2846_, v_val_2850_, v_b_2848_);
return v___x_2851_;
}
else
{
lean_object* v___x_2849_; 
lean_dec(v_f_2846_);
v___x_2849_ = lean_apply_2(v_toPure_2845_, lean_box(0), v_b_2848_);
return v___x_2849_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg(lean_object* v_inst_2852_, lean_object* v_lctx_2853_, lean_object* v_f_2854_, lean_object* v_init_2855_){
_start:
{
lean_object* v_toApplicative_2856_; lean_object* v_decls_2857_; lean_object* v_toPure_2858_; lean_object* v___f_2859_; lean_object* v___x_2860_; 
v_toApplicative_2856_ = lean_ctor_get(v_inst_2852_, 0);
v_decls_2857_ = lean_ctor_get(v_lctx_2853_, 1);
lean_inc_ref(v_decls_2857_);
lean_dec_ref(v_lctx_2853_);
v_toPure_2858_ = lean_ctor_get(v_toApplicative_2856_, 1);
lean_inc(v_toPure_2858_);
v___f_2859_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldrM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2859_, 0, v_toPure_2858_);
lean_closure_set(v___f_2859_, 1, v_f_2854_);
v___x_2860_ = l_Lean_PersistentArray_foldrM___redArg(v_inst_2852_, v_decls_2857_, v___f_2859_, v_init_2855_);
return v___x_2860_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM(lean_object* v_m_2861_, lean_object* v_00_u03b2_2862_, lean_object* v_inst_2863_, lean_object* v_lctx_2864_, lean_object* v_f_2865_, lean_object* v_init_2866_){
_start:
{
lean_object* v___x_2867_; 
v___x_2867_ = l_Lean_LocalContext_foldrM___redArg(v_inst_2863_, v_lctx_2864_, v_f_2865_, v_init_2866_);
return v___x_2867_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___lam__0(lean_object* v_toPure_2868_, lean_object* v_f_2869_, lean_object* v_decl_2870_){
_start:
{
if (!lean_is_scalar(v_decl_2870_))
{
lean_object* v_val_2873_; lean_object* v___x_2874_; 
lean_dec(v_toPure_2868_);
v_val_2873_ = lean_ctor_get(v_decl_2870_, 0);
lean_inc(v_val_2873_);
lean_dec_ref_known(v_decl_2870_, 1);
v___x_2874_ = lean_apply_1(v_f_2869_, v_val_2873_);
return v___x_2874_;
}
else
{
lean_object* v___x_2871_; lean_object* v___x_2872_; 
lean_dec(v_f_2869_);
v___x_2871_ = lean_box(0);
v___x_2872_ = lean_apply_2(v_toPure_2868_, lean_box(0), v___x_2871_);
return v___x_2872_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg(lean_object* v_inst_2875_, lean_object* v_lctx_2876_, lean_object* v_f_2877_, lean_object* v_start_2878_){
_start:
{
lean_object* v_toApplicative_2879_; lean_object* v_decls_2880_; lean_object* v_toPure_2881_; lean_object* v___f_2882_; lean_object* v___x_2883_; 
v_toApplicative_2879_ = lean_ctor_get(v_inst_2875_, 0);
v_decls_2880_ = lean_ctor_get(v_lctx_2876_, 1);
lean_inc_ref(v_decls_2880_);
lean_dec_ref(v_lctx_2876_);
v_toPure_2881_ = lean_ctor_get(v_toApplicative_2879_, 1);
lean_inc(v_toPure_2881_);
v___f_2882_ = lean_alloc_closure((void*)(l_Lean_LocalContext_forM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2882_, 0, v_toPure_2881_);
lean_closure_set(v___f_2882_, 1, v_f_2877_);
v___x_2883_ = l_Lean_PersistentArray_forM___redArg(v_inst_2875_, v_decls_2880_, v___f_2882_, v_start_2878_);
return v___x_2883_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___boxed(lean_object* v_inst_2884_, lean_object* v_lctx_2885_, lean_object* v_f_2886_, lean_object* v_start_2887_){
_start:
{
lean_object* v_res_2888_; 
v_res_2888_ = l_Lean_LocalContext_forM___redArg(v_inst_2884_, v_lctx_2885_, v_f_2886_, v_start_2887_);
lean_dec(v_start_2887_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM(lean_object* v_m_2889_, lean_object* v_inst_2890_, lean_object* v_lctx_2891_, lean_object* v_f_2892_, lean_object* v_start_2893_){
_start:
{
lean_object* v___x_2894_; 
v___x_2894_ = l_Lean_LocalContext_forM___redArg(v_inst_2890_, v_lctx_2891_, v_f_2892_, v_start_2893_);
return v___x_2894_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___boxed(lean_object* v_m_2895_, lean_object* v_inst_2896_, lean_object* v_lctx_2897_, lean_object* v_f_2898_, lean_object* v_start_2899_){
_start:
{
lean_object* v_res_2900_; 
v_res_2900_ = l_Lean_LocalContext_forM(v_m_2895_, v_inst_2896_, v_lctx_2897_, v_f_2898_, v_start_2899_);
lean_dec(v_start_2899_);
return v_res_2900_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0(lean_object* v_toPure_2901_, lean_object* v_f_2902_, lean_object* v_decl_2903_){
_start:
{
if (!lean_is_scalar(v_decl_2903_))
{
lean_object* v_val_2906_; lean_object* v___x_2907_; 
lean_dec(v_toPure_2901_);
v_val_2906_ = lean_ctor_get(v_decl_2903_, 0);
lean_inc(v_val_2906_);
lean_dec_ref_known(v_decl_2903_, 1);
v___x_2907_ = lean_apply_1(v_f_2902_, v_val_2906_);
return v___x_2907_;
}
else
{
lean_object* v___x_2904_; lean_object* v___x_2905_; 
lean_dec(v_f_2902_);
v___x_2904_ = lean_box(0);
v___x_2905_ = lean_apply_2(v_toPure_2901_, lean_box(0), v___x_2904_);
return v___x_2905_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg(lean_object* v_inst_2908_, lean_object* v_lctx_2909_, lean_object* v_f_2910_){
_start:
{
lean_object* v_toApplicative_2911_; lean_object* v_decls_2912_; lean_object* v_toPure_2913_; lean_object* v___f_2914_; lean_object* v___x_2915_; 
v_toApplicative_2911_ = lean_ctor_get(v_inst_2908_, 0);
v_decls_2912_ = lean_ctor_get(v_lctx_2909_, 1);
lean_inc_ref(v_decls_2912_);
lean_dec_ref(v_lctx_2909_);
v_toPure_2913_ = lean_ctor_get(v_toApplicative_2911_, 1);
lean_inc(v_toPure_2913_);
v___f_2914_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2914_, 0, v_toPure_2913_);
lean_closure_set(v___f_2914_, 1, v_f_2910_);
v___x_2915_ = l_Lean_PersistentArray_findSomeM_x3f___redArg(v_inst_2908_, v_decls_2912_, v___f_2914_);
return v___x_2915_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f(lean_object* v_m_2916_, lean_object* v_00_u03b2_2917_, lean_object* v_inst_2918_, lean_object* v_lctx_2919_, lean_object* v_f_2920_){
_start:
{
lean_object* v___x_2921_; 
v___x_2921_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v_inst_2918_, v_lctx_2919_, v_f_2920_);
return v___x_2921_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f___redArg(lean_object* v_inst_2922_, lean_object* v_lctx_2923_, lean_object* v_f_2924_){
_start:
{
lean_object* v_toApplicative_2925_; lean_object* v_decls_2926_; lean_object* v_toPure_2927_; lean_object* v___f_2928_; lean_object* v___x_2929_; 
v_toApplicative_2925_ = lean_ctor_get(v_inst_2922_, 0);
v_decls_2926_ = lean_ctor_get(v_lctx_2923_, 1);
lean_inc_ref(v_decls_2926_);
lean_dec_ref(v_lctx_2923_);
v_toPure_2927_ = lean_ctor_get(v_toApplicative_2925_, 1);
lean_inc(v_toPure_2927_);
v___f_2928_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2928_, 0, v_toPure_2927_);
lean_closure_set(v___f_2928_, 1, v_f_2924_);
v___x_2929_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v_inst_2922_, v_decls_2926_, v___f_2928_);
return v___x_2929_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f(lean_object* v_m_2930_, lean_object* v_00_u03b2_2931_, lean_object* v_inst_2932_, lean_object* v_lctx_2933_, lean_object* v_f_2934_){
_start:
{
lean_object* v___x_2935_; 
v___x_2935_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v_inst_2932_, v_lctx_2933_, v_f_2934_);
return v___x_2935_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0(lean_object* v_toPure_2936_, lean_object* v_f_2937_, lean_object* v_d_x3f_2938_, lean_object* v_b_2939_){
_start:
{
if (!lean_is_scalar(v_d_x3f_2938_))
{
lean_object* v_val_2942_; lean_object* v___x_2943_; 
lean_dec(v_toPure_2936_);
v_val_2942_ = lean_ctor_get(v_d_x3f_2938_, 0);
lean_inc(v_val_2942_);
lean_dec_ref_known(v_d_x3f_2938_, 1);
v___x_2943_ = lean_apply_2(v_f_2937_, v_val_2942_, v_b_2939_);
return v___x_2943_;
}
else
{
lean_object* v___x_2940_; lean_object* v___x_2941_; 
lean_dec(v_f_2937_);
v___x_2940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2940_, 0, v_b_2939_);
v___x_2941_ = lean_apply_2(v_toPure_2936_, lean_box(0), v___x_2940_);
return v___x_2941_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(lean_object* v_toPure_2944_, lean_object* v_inst_2945_, lean_object* v_00_u03b2_2946_, lean_object* v_lctx_2947_, lean_object* v_init_2948_, lean_object* v_f_2949_){
_start:
{
lean_object* v_decls_2950_; lean_object* v___f_2951_; lean_object* v___x_2952_; 
v_decls_2950_ = lean_ctor_get(v_lctx_2947_, 1);
v___f_2951_ = lean_alloc_closure((void*)(l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2951_, 0, v_toPure_2944_);
lean_closure_set(v___f_2951_, 1, v_f_2949_);
v___x_2952_ = l_Lean_PersistentArray_forIn___redArg(v_inst_2945_, v_decls_2950_, v_init_2948_, v___f_2951_);
return v___x_2952_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed(lean_object* v_toPure_2953_, lean_object* v_inst_2954_, lean_object* v_00_u03b2_2955_, lean_object* v_lctx_2956_, lean_object* v_init_2957_, lean_object* v_f_2958_){
_start:
{
lean_object* v_res_2959_; 
v_res_2959_ = l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(v_toPure_2953_, v_inst_2954_, v_00_u03b2_2955_, v_lctx_2956_, v_init_2957_, v_f_2958_);
lean_dec_ref(v_lctx_2956_);
return v_res_2959_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(lean_object* v_inst_2960_){
_start:
{
lean_object* v_toApplicative_2961_; lean_object* v_toPure_2962_; lean_object* v___f_2963_; 
v_toApplicative_2961_ = lean_ctor_get(v_inst_2960_, 0);
v_toPure_2962_ = lean_ctor_get(v_toApplicative_2961_, 1);
lean_inc(v_toPure_2962_);
v___f_2963_ = lean_alloc_closure((void*)(l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed), 6, 2);
lean_closure_set(v___f_2963_, 0, v_toPure_2962_);
lean_closure_set(v___f_2963_, 1, v_inst_2960_);
return v___f_2963_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad(lean_object* v_m_2964_, lean_object* v_inst_2965_){
_start:
{
lean_object* v___x_2966_; 
v___x_2966_ = l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(v_inst_2965_);
return v___x_2966_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___lam__0(lean_object* v_f_2967_, lean_object* v_x1_2968_, lean_object* v_x2_2969_){
_start:
{
lean_object* v___x_2970_; 
v___x_2970_ = lean_apply_2(v_f_2967_, v_x1_2968_, v_x2_2969_);
return v___x_2970_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg(lean_object* v_lctx_2990_, lean_object* v_f_2991_, lean_object* v_init_2992_, lean_object* v_start_2993_){
_start:
{
lean_object* v___f_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; 
v___f_2994_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2994_, 0, v_f_2991_);
v___x_2995_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_2996_ = l_Lean_LocalContext_foldlM___redArg(v___x_2995_, v_lctx_2990_, v___f_2994_, v_init_2992_, v_start_2993_);
return v___x_2996_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___boxed(lean_object* v_lctx_2997_, lean_object* v_f_2998_, lean_object* v_init_2999_, lean_object* v_start_3000_){
_start:
{
lean_object* v_res_3001_; 
v_res_3001_ = l_Lean_LocalContext_foldl___redArg(v_lctx_2997_, v_f_2998_, v_init_2999_, v_start_3000_);
lean_dec(v_start_3000_);
return v_res_3001_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl(lean_object* v_00_u03b2_3002_, lean_object* v_lctx_3003_, lean_object* v_f_3004_, lean_object* v_init_3005_, lean_object* v_start_3006_){
_start:
{
lean_object* v___f_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; 
v___f_3007_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3007_, 0, v_f_3004_);
v___x_3008_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3009_ = l_Lean_LocalContext_foldlM___redArg(v___x_3008_, v_lctx_3003_, v___f_3007_, v_init_3005_, v_start_3006_);
return v___x_3009_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___boxed(lean_object* v_00_u03b2_3010_, lean_object* v_lctx_3011_, lean_object* v_f_3012_, lean_object* v_init_3013_, lean_object* v_start_3014_){
_start:
{
lean_object* v_res_3015_; 
v_res_3015_ = l_Lean_LocalContext_foldl(v_00_u03b2_3010_, v_lctx_3011_, v_f_3012_, v_init_3013_, v_start_3014_);
lean_dec(v_start_3014_);
return v_res_3015_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg___lam__0(lean_object* v_f_3016_, lean_object* v_x1_3017_, lean_object* v_x2_3018_){
_start:
{
lean_object* v___x_3019_; 
v___x_3019_ = lean_apply_2(v_f_3016_, v_x1_3017_, v_x2_3018_);
return v___x_3019_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg(lean_object* v_lctx_3020_, lean_object* v_f_3021_, lean_object* v_init_3022_){
_start:
{
lean_object* v___f_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; 
v___f_3023_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3023_, 0, v_f_3021_);
v___x_3024_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3025_ = l_Lean_LocalContext_foldrM___redArg(v___x_3024_, v_lctx_3020_, v___f_3023_, v_init_3022_);
return v___x_3025_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr(lean_object* v_00_u03b2_3026_, lean_object* v_lctx_3027_, lean_object* v_f_3028_, lean_object* v_init_3029_){
_start:
{
lean_object* v___f_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; 
v___f_3030_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3030_, 0, v_f_3028_);
v___x_3031_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3032_ = l_Lean_LocalContext_foldrM___redArg(v___x_3031_, v_lctx_3027_, v___f_3030_, v_init_3029_);
return v___x_3032_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(lean_object* v_as_3033_, size_t v_i_3034_, size_t v_stop_3035_, lean_object* v_b_3036_){
_start:
{
lean_object* v___y_3038_; uint8_t v___x_3042_; 
v___x_3042_ = lean_usize_dec_eq(v_i_3034_, v_stop_3035_);
if (v___x_3042_ == 0)
{
lean_object* v___x_3043_; 
v___x_3043_ = lean_array_uget_borrowed(v_as_3033_, v_i_3034_);
if (!lean_is_scalar(v___x_3043_))
{
lean_object* v___x_3044_; lean_object* v___x_3045_; 
v___x_3044_ = lean_unsigned_to_nat(1u);
v___x_3045_ = lean_nat_add(v_b_3036_, v___x_3044_);
lean_dec(v_b_3036_);
v___y_3038_ = v___x_3045_;
goto v___jp_3037_;
}
else
{
v___y_3038_ = v_b_3036_;
goto v___jp_3037_;
}
}
else
{
return v_b_3036_;
}
v___jp_3037_:
{
size_t v___x_3039_; size_t v___x_3040_; 
v___x_3039_ = ((size_t)1ULL);
v___x_3040_ = lean_usize_add(v_i_3034_, v___x_3039_);
v_i_3034_ = v___x_3040_;
v_b_3036_ = v___y_3038_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2___boxed(lean_object* v_as_3046_, lean_object* v_i_3047_, lean_object* v_stop_3048_, lean_object* v_b_3049_){
_start:
{
size_t v_i_boxed_3050_; size_t v_stop_boxed_3051_; lean_object* v_res_3052_; 
v_i_boxed_3050_ = lean_unbox_usize(v_i_3047_);
lean_dec(v_i_3047_);
v_stop_boxed_3051_ = lean_unbox_usize(v_stop_3048_);
lean_dec(v_stop_3048_);
v_res_3052_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_as_3046_, v_i_boxed_3050_, v_stop_boxed_3051_, v_b_3049_);
lean_dec_ref(v_as_3046_);
return v_res_3052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(lean_object* v_x_3053_, lean_object* v_x_3054_){
_start:
{
if (lean_ptr_tag(v_x_3053_) == 0)
{
lean_object* v_cs_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; uint8_t v___x_3058_; 
v_cs_3055_ = lean_ctor_get(v_x_3053_, 0);
v___x_3056_ = lean_unsigned_to_nat(0u);
v___x_3057_ = lean_array_get_size(v_cs_3055_);
v___x_3058_ = lean_nat_dec_lt(v___x_3056_, v___x_3057_);
if (v___x_3058_ == 0)
{
return v_x_3054_;
}
else
{
size_t v___x_3059_; size_t v___x_3060_; lean_object* v___x_3061_; 
v___x_3059_ = ((size_t)0ULL);
v___x_3060_ = lean_usize_of_nat(v___x_3057_);
v___x_3061_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_cs_3055_, v___x_3059_, v___x_3060_, v_x_3054_);
return v___x_3061_;
}
}
else
{
lean_object* v_vs_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; uint8_t v___x_3065_; 
v_vs_3062_ = lean_ctor_get(v_x_3053_, 0);
v___x_3063_ = lean_unsigned_to_nat(0u);
v___x_3064_ = lean_array_get_size(v_vs_3062_);
v___x_3065_ = lean_nat_dec_lt(v___x_3063_, v___x_3064_);
if (v___x_3065_ == 0)
{
return v_x_3054_;
}
else
{
size_t v___x_3066_; size_t v___x_3067_; lean_object* v___x_3068_; 
v___x_3066_ = ((size_t)0ULL);
v___x_3067_ = lean_usize_of_nat(v___x_3064_);
v___x_3068_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_vs_3062_, v___x_3066_, v___x_3067_, v_x_3054_);
return v___x_3068_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_as_3069_, size_t v_i_3070_, size_t v_stop_3071_, lean_object* v_b_3072_){
_start:
{
uint8_t v___x_3073_; 
v___x_3073_ = lean_usize_dec_eq(v_i_3070_, v_stop_3071_);
if (v___x_3073_ == 0)
{
lean_object* v___x_3074_; lean_object* v___x_3075_; size_t v___x_3076_; size_t v___x_3077_; 
v___x_3074_ = lean_array_uget_borrowed(v_as_3069_, v_i_3070_);
v___x_3075_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v___x_3074_, v_b_3072_);
v___x_3076_ = ((size_t)1ULL);
v___x_3077_ = lean_usize_add(v_i_3070_, v___x_3076_);
v_i_3070_ = v___x_3077_;
v_b_3072_ = v___x_3075_;
goto _start;
}
else
{
return v_b_3072_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_as_3079_, lean_object* v_i_3080_, lean_object* v_stop_3081_, lean_object* v_b_3082_){
_start:
{
size_t v_i_boxed_3083_; size_t v_stop_boxed_3084_; lean_object* v_res_3085_; 
v_i_boxed_3083_ = lean_unbox_usize(v_i_3080_);
lean_dec(v_i_3080_);
v_stop_boxed_3084_ = lean_unbox_usize(v_stop_3081_);
lean_dec(v_stop_3081_);
v_res_3085_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_as_3079_, v_i_boxed_3083_, v_stop_boxed_3084_, v_b_3082_);
lean_dec_ref(v_as_3079_);
return v_res_3085_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3___boxed(lean_object* v_x_3086_, lean_object* v_x_3087_){
_start:
{
lean_object* v_res_3088_; 
v_res_3088_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v_x_3086_, v_x_3087_);
lean_dec_ref(v_x_3086_);
return v_res_3088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(lean_object* v_x_3089_, size_t v_x_3090_, size_t v_x_3091_, lean_object* v_x_3092_){
_start:
{
if (lean_ptr_tag(v_x_3089_) == 0)
{
lean_object* v_cs_3093_; lean_object* v___x_3094_; size_t v___x_3095_; lean_object* v_j_3096_; lean_object* v___x_3097_; size_t v___x_3098_; size_t v___x_3099_; size_t v___x_3100_; size_t v___x_3101_; size_t v___x_3102_; size_t v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; uint8_t v___x_3108_; 
v_cs_3093_ = lean_ctor_get(v_x_3089_, 0);
v___x_3094_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_3095_ = lean_usize_shift_right(v_x_3090_, v_x_3091_);
v_j_3096_ = lean_usize_to_nat(v___x_3095_);
v___x_3097_ = lean_array_get_borrowed(v___x_3094_, v_cs_3093_, v_j_3096_);
v___x_3098_ = ((size_t)1ULL);
v___x_3099_ = lean_usize_shift_left(v___x_3098_, v_x_3091_);
v___x_3100_ = lean_usize_sub(v___x_3099_, v___x_3098_);
v___x_3101_ = lean_usize_land(v_x_3090_, v___x_3100_);
v___x_3102_ = ((size_t)5ULL);
v___x_3103_ = lean_usize_sub(v_x_3091_, v___x_3102_);
v___x_3104_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v___x_3097_, v___x_3101_, v___x_3103_, v_x_3092_);
v___x_3105_ = lean_unsigned_to_nat(1u);
v___x_3106_ = lean_nat_add(v_j_3096_, v___x_3105_);
lean_dec(v_j_3096_);
v___x_3107_ = lean_array_get_size(v_cs_3093_);
v___x_3108_ = lean_nat_dec_lt(v___x_3106_, v___x_3107_);
if (v___x_3108_ == 0)
{
lean_dec(v___x_3106_);
return v___x_3104_;
}
else
{
size_t v___x_3109_; size_t v___x_3110_; lean_object* v___x_3111_; 
v___x_3109_ = lean_usize_of_nat(v___x_3106_);
lean_dec(v___x_3106_);
v___x_3110_ = lean_usize_of_nat(v___x_3107_);
v___x_3111_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_cs_3093_, v___x_3109_, v___x_3110_, v___x_3104_);
return v___x_3111_;
}
}
else
{
lean_object* v_vs_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; uint8_t v___x_3115_; 
v_vs_3112_ = lean_ctor_get(v_x_3089_, 0);
v___x_3113_ = lean_usize_to_nat(v_x_3090_);
v___x_3114_ = lean_array_get_size(v_vs_3112_);
v___x_3115_ = lean_nat_dec_lt(v___x_3113_, v___x_3114_);
if (v___x_3115_ == 0)
{
lean_dec(v___x_3113_);
return v_x_3092_;
}
else
{
size_t v___x_3116_; size_t v___x_3117_; lean_object* v___x_3118_; 
v___x_3116_ = lean_usize_of_nat(v___x_3113_);
lean_dec(v___x_3113_);
v___x_3117_ = lean_usize_of_nat(v___x_3114_);
v___x_3118_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_vs_3112_, v___x_3116_, v___x_3117_, v_x_3092_);
return v___x_3118_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3119_, lean_object* v_x_3120_, lean_object* v_x_3121_, lean_object* v_x_3122_){
_start:
{
size_t v_x_710__boxed_3123_; size_t v_x_711__boxed_3124_; lean_object* v_res_3125_; 
v_x_710__boxed_3123_ = lean_unbox_usize(v_x_3120_);
lean_dec(v_x_3120_);
v_x_711__boxed_3124_ = lean_unbox_usize(v_x_3121_);
lean_dec(v_x_3121_);
v_res_3125_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v_x_3119_, v_x_710__boxed_3123_, v_x_711__boxed_3124_, v_x_3122_);
lean_dec_ref(v_x_3119_);
return v_res_3125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(lean_object* v_t_3126_, lean_object* v_init_3127_, lean_object* v_start_3128_){
_start:
{
lean_object* v___x_3129_; uint8_t v___x_3130_; 
v___x_3129_ = lean_unsigned_to_nat(0u);
v___x_3130_ = lean_nat_dec_eq(v_start_3128_, v___x_3129_);
if (v___x_3130_ == 0)
{
lean_object* v_root_3131_; lean_object* v_tail_3132_; size_t v_shift_3133_; lean_object* v_tailOff_3134_; uint8_t v___x_3135_; 
v_root_3131_ = lean_ctor_get(v_t_3126_, 0);
v_tail_3132_ = lean_ctor_get(v_t_3126_, 1);
v_shift_3133_ = lean_ctor_get_usize(v_t_3126_, 4);
v_tailOff_3134_ = lean_ctor_get(v_t_3126_, 3);
v___x_3135_ = lean_nat_dec_le(v_tailOff_3134_, v_start_3128_);
if (v___x_3135_ == 0)
{
size_t v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; uint8_t v___x_3139_; 
v___x_3136_ = lean_usize_of_nat(v_start_3128_);
v___x_3137_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v_root_3131_, v___x_3136_, v_shift_3133_, v_init_3127_);
v___x_3138_ = lean_array_get_size(v_tail_3132_);
v___x_3139_ = lean_nat_dec_lt(v___x_3129_, v___x_3138_);
if (v___x_3139_ == 0)
{
return v___x_3137_;
}
else
{
size_t v___x_3140_; size_t v___x_3141_; lean_object* v___x_3142_; 
v___x_3140_ = ((size_t)0ULL);
v___x_3141_ = lean_usize_of_nat(v___x_3138_);
v___x_3142_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3132_, v___x_3140_, v___x_3141_, v___x_3137_);
return v___x_3142_;
}
}
else
{
lean_object* v___x_3143_; lean_object* v___x_3144_; uint8_t v___x_3145_; 
v___x_3143_ = lean_nat_sub(v_start_3128_, v_tailOff_3134_);
v___x_3144_ = lean_array_get_size(v_tail_3132_);
v___x_3145_ = lean_nat_dec_lt(v___x_3143_, v___x_3144_);
if (v___x_3145_ == 0)
{
lean_dec(v___x_3143_);
return v_init_3127_;
}
else
{
size_t v___x_3146_; size_t v___x_3147_; lean_object* v___x_3148_; 
v___x_3146_ = lean_usize_of_nat(v___x_3143_);
lean_dec(v___x_3143_);
v___x_3147_ = lean_usize_of_nat(v___x_3144_);
v___x_3148_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3132_, v___x_3146_, v___x_3147_, v_init_3127_);
return v___x_3148_;
}
}
}
else
{
lean_object* v_root_3149_; lean_object* v_tail_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; uint8_t v___x_3153_; 
v_root_3149_ = lean_ctor_get(v_t_3126_, 0);
v_tail_3150_ = lean_ctor_get(v_t_3126_, 1);
v___x_3151_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v_root_3149_, v_init_3127_);
v___x_3152_ = lean_array_get_size(v_tail_3150_);
v___x_3153_ = lean_nat_dec_lt(v___x_3129_, v___x_3152_);
if (v___x_3153_ == 0)
{
return v___x_3151_;
}
else
{
size_t v___x_3154_; size_t v___x_3155_; lean_object* v___x_3156_; 
v___x_3154_ = ((size_t)0ULL);
v___x_3155_ = lean_usize_of_nat(v___x_3152_);
v___x_3156_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3150_, v___x_3154_, v___x_3155_, v___x_3151_);
return v___x_3156_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0___boxed(lean_object* v_t_3157_, lean_object* v_init_3158_, lean_object* v_start_3159_){
_start:
{
lean_object* v_res_3160_; 
v_res_3160_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(v_t_3157_, v_init_3158_, v_start_3159_);
lean_dec(v_start_3159_);
lean_dec_ref(v_t_3157_);
return v_res_3160_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(lean_object* v_lctx_3161_, lean_object* v_init_3162_, lean_object* v_start_3163_){
_start:
{
lean_object* v_decls_3164_; lean_object* v___x_3165_; 
v_decls_3164_ = lean_ctor_get(v_lctx_3161_, 1);
v___x_3165_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(v_decls_3164_, v_init_3162_, v_start_3163_);
return v___x_3165_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0___boxed(lean_object* v_lctx_3166_, lean_object* v_init_3167_, lean_object* v_start_3168_){
_start:
{
lean_object* v_res_3169_; 
v_res_3169_ = l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(v_lctx_3166_, v_init_3167_, v_start_3168_);
lean_dec(v_start_3168_);
lean_dec_ref(v_lctx_3166_);
return v_res_3169_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_size(lean_object* v_lctx_3170_){
_start:
{
lean_object* v___x_3171_; lean_object* v___x_3172_; 
v___x_3171_ = lean_unsigned_to_nat(0u);
v___x_3172_ = l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(v_lctx_3170_, v___x_3171_, v___x_3171_);
return v___x_3172_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_size___boxed(lean_object* v_lctx_3173_){
_start:
{
lean_object* v_res_3174_; 
v_res_3174_ = l_Lean_LocalContext_size(v_lctx_3173_);
lean_dec_ref(v_lctx_3173_);
return v_res_3174_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg___lam__0(lean_object* v_f_3175_, lean_object* v_x_3176_){
_start:
{
lean_object* v___x_3177_; 
v___x_3177_ = lean_apply_1(v_f_3175_, v_x_3176_);
return v___x_3177_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg(lean_object* v_lctx_3178_, lean_object* v_f_3179_){
_start:
{
lean_object* v___f_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; 
v___f_3180_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3180_, 0, v_f_3179_);
v___x_3181_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3182_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v___x_3181_, v_lctx_3178_, v___f_3180_);
return v___x_3182_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f(lean_object* v_00_u03b2_3183_, lean_object* v_lctx_3184_, lean_object* v_f_3185_){
_start:
{
lean_object* v___f_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; 
v___f_3186_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3186_, 0, v_f_3185_);
v___x_3187_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3188_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v___x_3187_, v_lctx_3184_, v___f_3186_);
return v___x_3188_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f___redArg(lean_object* v_lctx_3189_, lean_object* v_f_3190_){
_start:
{
lean_object* v___f_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; 
v___f_3191_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3191_, 0, v_f_3190_);
v___x_3192_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3193_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v___x_3192_, v_lctx_3189_, v___f_3191_);
return v___x_3193_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f(lean_object* v_00_u03b2_3194_, lean_object* v_lctx_3195_, lean_object* v_f_3196_){
_start:
{
lean_object* v___f_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; 
v___f_3197_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3197_, 0, v_f_3196_);
v___x_3198_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3199_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v___x_3198_, v_lctx_3195_, v___f_3197_);
return v___x_3199_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(lean_object* v_val_3200_, lean_object* v_as_3201_, size_t v_i_3202_, size_t v_stop_3203_){
_start:
{
uint8_t v___x_3204_; 
v___x_3204_ = lean_usize_dec_eq(v_i_3202_, v_stop_3203_);
if (v___x_3204_ == 0)
{
uint8_t v___x_3205_; uint8_t v___y_3207_; lean_object* v___x_3211_; lean_object* v___x_3212_; lean_object* v_fvarId_3213_; uint8_t v___x_3214_; 
v___x_3205_ = 1;
v___x_3211_ = lean_array_uget_borrowed(v_as_3201_, v_i_3202_);
v___x_3212_ = l_Lean_Expr_fvarId_x21(v___x_3211_);
v_fvarId_3213_ = lean_ctor_get(v_val_3200_, 1);
v___x_3214_ = l_Lean_instBEqFVarId_beq(v___x_3212_, v_fvarId_3213_);
lean_dec(v___x_3212_);
v___y_3207_ = v___x_3214_;
goto v___jp_3206_;
v___jp_3206_:
{
if (v___y_3207_ == 0)
{
size_t v___x_3208_; size_t v___x_3209_; 
v___x_3208_ = ((size_t)1ULL);
v___x_3209_ = lean_usize_add(v_i_3202_, v___x_3208_);
v_i_3202_ = v___x_3209_;
goto _start;
}
else
{
return v___x_3205_;
}
}
}
else
{
uint8_t v___x_3215_; 
v___x_3215_ = 0;
return v___x_3215_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0___boxed(lean_object* v_val_3216_, lean_object* v_as_3217_, lean_object* v_i_3218_, lean_object* v_stop_3219_){
_start:
{
size_t v_i_boxed_3220_; size_t v_stop_boxed_3221_; uint8_t v_res_3222_; lean_object* v_r_3223_; 
v_i_boxed_3220_ = lean_unbox_usize(v_i_3218_);
lean_dec(v_i_3218_);
v_stop_boxed_3221_ = lean_unbox_usize(v_stop_3219_);
lean_dec(v_stop_3219_);
v_res_3222_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(v_val_3216_, v_as_3217_, v_i_boxed_3220_, v_stop_boxed_3221_);
lean_dec_ref(v_as_3217_);
lean_dec_ref(v_val_3216_);
v_r_3223_ = lean_box(v_res_3222_);
return v_r_3223_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOfAux(lean_object* v_a_u2081_3224_, lean_object* v_a_u2082_3225_, lean_object* v_exceptFVars_3226_, lean_object* v_i_3227_, lean_object* v_j_3228_){
_start:
{
lean_object* v___y_3230_; lean_object* v___y_3231_; lean_object* v___y_3241_; lean_object* v___y_3242_; lean_object* v_size_3244_; uint8_t v___x_3245_; 
v_size_3244_ = lean_ctor_get(v_a_u2081_3224_, 2);
v___x_3245_ = lean_nat_dec_lt(v_i_3227_, v_size_3244_);
if (v___x_3245_ == 0)
{
uint8_t v___x_3246_; 
lean_dec(v_j_3228_);
lean_dec(v_i_3227_);
v___x_3246_ = 1;
return v___x_3246_;
}
else
{
lean_object* v___x_3247_; lean_object* v___x_3248_; 
v___x_3247_ = lean_box(0);
v___x_3248_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3247_, v_a_u2081_3224_, v_i_3227_);
if (!lean_is_scalar(v___x_3248_))
{
lean_object* v_val_3252_; lean_object* v___x_3262_; lean_object* v___x_3263_; uint8_t v___x_3264_; 
v_val_3252_ = lean_ctor_get(v___x_3248_, 0);
lean_inc(v_val_3252_);
lean_dec_ref_known(v___x_3248_, 1);
v___x_3262_ = lean_unsigned_to_nat(0u);
v___x_3263_ = lean_array_get_size(v_exceptFVars_3226_);
v___x_3264_ = lean_nat_dec_lt(v___x_3262_, v___x_3263_);
if (v___x_3264_ == 0)
{
goto v___jp_3253_;
}
else
{
if (v___x_3264_ == 0)
{
goto v___jp_3253_;
}
else
{
size_t v___x_3265_; size_t v___x_3266_; uint8_t v___x_3267_; 
v___x_3265_ = ((size_t)0ULL);
v___x_3266_ = lean_usize_of_nat(v___x_3263_);
v___x_3267_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(v_val_3252_, v_exceptFVars_3226_, v___x_3265_, v___x_3266_);
if (v___x_3267_ == 0)
{
goto v___jp_3253_;
}
else
{
lean_object* v___x_3268_; lean_object* v___x_3269_; 
lean_dec(v_val_3252_);
v___x_3268_ = lean_unsigned_to_nat(1u);
v___x_3269_ = lean_nat_add(v_i_3227_, v___x_3268_);
lean_dec(v_i_3227_);
v_i_3227_ = v___x_3269_;
goto _start;
}
}
}
v___jp_3253_:
{
lean_object* v_size_3254_; uint8_t v___x_3255_; 
v_size_3254_ = lean_ctor_get(v_a_u2082_3225_, 2);
v___x_3255_ = lean_nat_dec_lt(v_j_3228_, v_size_3254_);
if (v___x_3255_ == 0)
{
lean_dec(v_val_3252_);
lean_dec(v_j_3228_);
lean_dec(v_i_3227_);
return v___x_3255_;
}
else
{
lean_object* v___x_3256_; 
v___x_3256_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3247_, v_a_u2082_3225_, v_j_3228_);
if (!lean_is_scalar(v___x_3256_))
{
lean_object* v_val_3260_; lean_object* v_fvarId_3261_; 
v_val_3260_ = lean_ctor_get(v___x_3256_, 0);
lean_inc(v_val_3260_);
lean_dec_ref_known(v___x_3256_, 1);
v_fvarId_3261_ = lean_ctor_get(v_val_3252_, 1);
lean_inc(v_fvarId_3261_);
lean_dec(v_val_3252_);
v___y_3241_ = v_val_3260_;
v___y_3242_ = v_fvarId_3261_;
goto v___jp_3240_;
}
else
{
lean_object* v___x_3257_; lean_object* v___x_3258_; 
lean_dec(v_val_3252_);
v___x_3257_ = lean_unsigned_to_nat(1u);
v___x_3258_ = lean_nat_add(v_j_3228_, v___x_3257_);
lean_dec(v_j_3228_);
v_j_3228_ = v___x_3258_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3249_; lean_object* v___x_3250_; 
v___x_3249_ = lean_unsigned_to_nat(1u);
v___x_3250_ = lean_nat_add(v_i_3227_, v___x_3249_);
lean_dec(v_i_3227_);
v_i_3227_ = v___x_3250_;
goto _start;
}
}
v___jp_3229_:
{
uint8_t v___x_3232_; 
v___x_3232_ = l_Lean_instBEqFVarId_beq(v___y_3230_, v___y_3231_);
lean_dec(v___y_3231_);
lean_dec(v___y_3230_);
if (v___x_3232_ == 0)
{
lean_object* v___x_3233_; lean_object* v___x_3234_; 
v___x_3233_ = lean_unsigned_to_nat(1u);
v___x_3234_ = lean_nat_add(v_j_3228_, v___x_3233_);
lean_dec(v_j_3228_);
v_j_3228_ = v___x_3234_;
goto _start;
}
else
{
lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; 
v___x_3236_ = lean_unsigned_to_nat(1u);
v___x_3237_ = lean_nat_add(v_i_3227_, v___x_3236_);
lean_dec(v_i_3227_);
v___x_3238_ = lean_nat_add(v_j_3228_, v___x_3236_);
lean_dec(v_j_3228_);
v_i_3227_ = v___x_3237_;
v_j_3228_ = v___x_3238_;
goto _start;
}
}
v___jp_3240_:
{
lean_object* v_fvarId_3243_; 
v_fvarId_3243_ = lean_ctor_get(v___y_3241_, 1);
lean_inc(v_fvarId_3243_);
lean_dec_ref(v___y_3241_);
v___y_3230_ = v___y_3242_;
v___y_3231_ = v_fvarId_3243_;
goto v___jp_3229_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOfAux___boxed(lean_object* v_a_u2081_3271_, lean_object* v_a_u2082_3272_, lean_object* v_exceptFVars_3273_, lean_object* v_i_3274_, lean_object* v_j_3275_){
_start:
{
uint8_t v_res_3276_; lean_object* v_r_3277_; 
v_res_3276_ = l_Lean_LocalContext_isSubPrefixOfAux(v_a_u2081_3271_, v_a_u2082_3272_, v_exceptFVars_3273_, v_i_3274_, v_j_3275_);
lean_dec_ref(v_exceptFVars_3273_);
lean_dec_ref(v_a_u2082_3272_);
lean_dec_ref(v_a_u2081_3271_);
v_r_3277_ = lean_box(v_res_3276_);
return v_r_3277_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOf(lean_object* v_lctx_u2081_3278_, lean_object* v_lctx_u2082_3279_, lean_object* v_exceptFVars_3280_){
_start:
{
lean_object* v_decls_3281_; lean_object* v_decls_3282_; lean_object* v___x_3283_; uint8_t v___x_3284_; 
v_decls_3281_ = lean_ctor_get(v_lctx_u2081_3278_, 1);
v_decls_3282_ = lean_ctor_get(v_lctx_u2082_3279_, 1);
v___x_3283_ = lean_unsigned_to_nat(0u);
v___x_3284_ = l_Lean_LocalContext_isSubPrefixOfAux(v_decls_3281_, v_decls_3282_, v_exceptFVars_3280_, v___x_3283_, v___x_3283_);
return v___x_3284_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOf___boxed(lean_object* v_lctx_u2081_3285_, lean_object* v_lctx_u2082_3286_, lean_object* v_exceptFVars_3287_){
_start:
{
uint8_t v_res_3288_; lean_object* v_r_3289_; 
v_res_3288_ = l_Lean_LocalContext_isSubPrefixOf(v_lctx_u2081_3285_, v_lctx_u2082_3286_, v_exceptFVars_3287_);
lean_dec_ref(v_exceptFVars_3287_);
lean_dec_ref(v_lctx_u2082_3286_);
lean_dec_ref(v_lctx_u2081_3285_);
v_r_3289_ = lean_box(v_res_3288_);
return v_r_3289_;
}
}
static lean_object* _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; 
v___x_3291_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__1));
v___x_3292_ = lean_unsigned_to_nat(14u);
v___x_3293_ = lean_unsigned_to_nat(593u);
v___x_3294_ = ((lean_object*)(l_Lean_LocalContext_mkBinding___lam__0___closed__0));
v___x_3295_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_3296_ = l_mkPanicMessageWithDecl(v___x_3295_, v___x_3294_, v___x_3293_, v___x_3292_, v___x_3291_);
return v___x_3296_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0(lean_object* v_xs_3297_, lean_object* v_lctx_3298_, lean_object* v___x_3299_, uint8_t v_isLambda_3300_, uint8_t v_usedLetOnly_3301_, uint8_t v_generalizeNondepLet_3302_, lean_object* v_i_3303_, lean_object* v_x_3304_, lean_object* v_b_3305_){
_start:
{
lean_object* v_n_3307_; lean_object* v_ty_3308_; uint8_t v_bi_3309_; lean_object* v_x_3313_; lean_object* v___x_3314_; 
v_x_3313_ = lean_array_fget_borrowed(v_xs_3297_, v_i_3303_);
v___x_3314_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3298_, v_x_3313_);
if (!lean_is_scalar(v___x_3314_))
{
lean_object* v_val_3317_; 
v_val_3317_ = lean_ctor_get(v___x_3314_, 0);
lean_inc(v_val_3317_);
lean_dec_ref_known(v___x_3314_, 1);
if (lean_obj_tag(v_val_3317_) == 0)
{
lean_object* v_userName_3318_; lean_object* v_type_3319_; uint8_t v_bi_3320_; 
v_userName_3318_ = lean_ctor_get(v_val_3317_, 2);
lean_inc(v_userName_3318_);
v_type_3319_ = lean_ctor_get(v_val_3317_, 3);
lean_inc_ref(v_type_3319_);
v_bi_3320_ = lean_ctor_get_uint8(v_val_3317_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3317_, 4);
v_n_3307_ = v_userName_3318_;
v_ty_3308_ = v_type_3319_;
v_bi_3309_ = v_bi_3320_;
goto v___jp_3306_;
}
else
{
lean_object* v_userName_3321_; lean_object* v_type_3322_; lean_object* v_value_3323_; uint8_t v_nondep_3324_; uint8_t v___y_3330_; 
v_userName_3321_ = lean_ctor_get(v_val_3317_, 2);
lean_inc(v_userName_3321_);
v_type_3322_ = lean_ctor_get(v_val_3317_, 3);
lean_inc_ref(v_type_3322_);
v_value_3323_ = lean_ctor_get(v_val_3317_, 4);
lean_inc_ref(v_value_3323_);
v_nondep_3324_ = lean_ctor_get_uint8(v_val_3317_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3317_, 5);
if (v_nondep_3324_ == 0)
{
v___y_3330_ = v_nondep_3324_;
goto v___jp_3329_;
}
else
{
if (v_generalizeNondepLet_3302_ == 0)
{
v___y_3330_ = v_generalizeNondepLet_3302_;
goto v___jp_3329_;
}
else
{
uint8_t v___x_3335_; 
lean_dec_ref(v_value_3323_);
v___x_3335_ = 0;
v_n_3307_ = v_userName_3321_;
v_ty_3308_ = v_type_3322_;
v_bi_3309_ = v___x_3335_;
goto v___jp_3306_;
}
}
v___jp_3325_:
{
lean_object* v_ty_3326_; lean_object* v_val_3327_; lean_object* v___x_3328_; 
v_ty_3326_ = lean_expr_abstract_range(v_type_3322_, v_i_3303_, v_xs_3297_);
lean_dec_ref(v_type_3322_);
v_val_3327_ = lean_expr_abstract_range(v_value_3323_, v_i_3303_, v_xs_3297_);
lean_dec_ref(v_value_3323_);
v___x_3328_ = l_Lean_Expr_letE___override(v_userName_3321_, v_ty_3326_, v_val_3327_, v_b_3305_, v_nondep_3324_);
return v___x_3328_;
}
v___jp_3329_:
{
if (v_usedLetOnly_3301_ == 0)
{
goto v___jp_3325_;
}
else
{
if (v___y_3330_ == 0)
{
lean_object* v___x_3331_; uint8_t v___x_3332_; 
v___x_3331_ = lean_unsigned_to_nat(0u);
v___x_3332_ = lean_expr_has_loose_bvar(v_b_3305_, v___x_3331_);
if (v___x_3332_ == 0)
{
lean_object* v___x_3333_; lean_object* v___x_3334_; 
lean_dec_ref(v_value_3323_);
lean_dec_ref(v_type_3322_);
lean_dec(v_userName_3321_);
v___x_3333_ = lean_unsigned_to_nat(1u);
v___x_3334_ = lean_expr_lower_loose_bvars(v_b_3305_, v___x_3333_, v___x_3333_);
lean_dec_ref(v_b_3305_);
return v___x_3334_;
}
else
{
goto v___jp_3325_;
}
}
else
{
goto v___jp_3325_;
}
}
}
}
}
else
{
lean_object* v___x_3315_; lean_object* v___x_3316_; 
lean_dec_ref(v_b_3305_);
v___x_3315_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3316_ = l_panic___redArg(v___x_3299_, v___x_3315_);
return v___x_3316_;
}
v___jp_3306_:
{
lean_object* v_ty_3310_; 
v_ty_3310_ = lean_expr_abstract_range(v_ty_3308_, v_i_3303_, v_xs_3297_);
lean_dec_ref(v_ty_3308_);
if (v_isLambda_3300_ == 0)
{
lean_object* v___x_3311_; 
v___x_3311_ = l_Lean_mkForall(v_n_3307_, v_bi_3309_, v_ty_3310_, v_b_3305_);
return v___x_3311_;
}
else
{
lean_object* v___x_3312_; 
v___x_3312_ = l_Lean_mkLambda(v_n_3307_, v_bi_3309_, v_ty_3310_, v_b_3305_);
return v___x_3312_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0___boxed(lean_object* v_xs_3336_, lean_object* v_lctx_3337_, lean_object* v___x_3338_, lean_object* v_isLambda_3339_, lean_object* v_usedLetOnly_3340_, lean_object* v_generalizeNondepLet_3341_, lean_object* v_i_3342_, lean_object* v_x_3343_, lean_object* v_b_3344_){
_start:
{
uint8_t v_isLambda_boxed_3345_; uint8_t v_usedLetOnly_boxed_3346_; uint8_t v_generalizeNondepLet_boxed_3347_; lean_object* v_res_3348_; 
v_isLambda_boxed_3345_ = lean_unbox(v_isLambda_3339_);
v_usedLetOnly_boxed_3346_ = lean_unbox(v_usedLetOnly_3340_);
v_generalizeNondepLet_boxed_3347_ = lean_unbox(v_generalizeNondepLet_3341_);
v_res_3348_ = l_Lean_LocalContext_mkBinding___lam__0(v_xs_3336_, v_lctx_3337_, v___x_3338_, v_isLambda_boxed_3345_, v_usedLetOnly_boxed_3346_, v_generalizeNondepLet_boxed_3347_, v_i_3342_, v_x_3343_, v_b_3344_);
lean_dec(v_i_3342_);
lean_dec_ref(v___x_3338_);
lean_dec_ref(v_lctx_3337_);
lean_dec_ref(v_xs_3336_);
return v_res_3348_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding(uint8_t v_isLambda_3349_, lean_object* v_lctx_3350_, lean_object* v_xs_3351_, lean_object* v_b_3352_, uint8_t v_usedLetOnly_3353_, uint8_t v_generalizeNondepLet_3354_){
_start:
{
lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___f_3359_; lean_object* v_b_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; 
v___x_3355_ = l_Lean_instInhabitedExpr;
v___x_3356_ = lean_box(v_isLambda_3349_);
v___x_3357_ = lean_box(v_usedLetOnly_3353_);
v___x_3358_ = lean_box(v_generalizeNondepLet_3354_);
lean_inc_ref(v_xs_3351_);
v___f_3359_ = lean_alloc_closure((void*)(l_Lean_LocalContext_mkBinding___lam__0___boxed), 9, 6);
lean_closure_set(v___f_3359_, 0, v_xs_3351_);
lean_closure_set(v___f_3359_, 1, v_lctx_3350_);
lean_closure_set(v___f_3359_, 2, v___x_3355_);
lean_closure_set(v___f_3359_, 3, v___x_3356_);
lean_closure_set(v___f_3359_, 4, v___x_3357_);
lean_closure_set(v___f_3359_, 5, v___x_3358_);
v_b_3360_ = lean_expr_abstract(v_b_3352_, v_xs_3351_);
v___x_3361_ = lean_array_get_size(v_xs_3351_);
lean_dec_ref(v_xs_3351_);
v___x_3362_ = l_Nat_foldRev___redArg(v___x_3361_, v___f_3359_, v_b_3360_);
return v___x_3362_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___boxed(lean_object* v_isLambda_3363_, lean_object* v_lctx_3364_, lean_object* v_xs_3365_, lean_object* v_b_3366_, lean_object* v_usedLetOnly_3367_, lean_object* v_generalizeNondepLet_3368_){
_start:
{
uint8_t v_isLambda_boxed_3369_; uint8_t v_usedLetOnly_boxed_3370_; uint8_t v_generalizeNondepLet_boxed_3371_; lean_object* v_res_3372_; 
v_isLambda_boxed_3369_ = lean_unbox(v_isLambda_3363_);
v_usedLetOnly_boxed_3370_ = lean_unbox(v_usedLetOnly_3367_);
v_generalizeNondepLet_boxed_3371_ = lean_unbox(v_generalizeNondepLet_3368_);
v_res_3372_ = l_Lean_LocalContext_mkBinding(v_isLambda_boxed_3369_, v_lctx_3364_, v_xs_3365_, v_b_3366_, v_usedLetOnly_boxed_3370_, v_generalizeNondepLet_boxed_3371_);
lean_dec_ref(v_b_3366_);
return v_res_3372_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(lean_object* v_xs_3373_, lean_object* v_lctx_3374_, uint8_t v_usedLetOnly_3375_, uint8_t v_generalizeNondepLet_3376_, lean_object* v_x_3377_, lean_object* v_x_3378_){
_start:
{
lean_object* v_zero_3379_; uint8_t v_isZero_3380_; 
v_zero_3379_ = lean_unsigned_to_nat(0u);
v_isZero_3380_ = lean_nat_dec_eq(v_x_3377_, v_zero_3379_);
if (v_isZero_3380_ == 1)
{
lean_dec(v_x_3377_);
return v_x_3378_;
}
else
{
lean_object* v_one_3381_; lean_object* v_n_3382_; lean_object* v_n_3384_; lean_object* v_ty_3385_; uint8_t v_bi_3386_; lean_object* v_x_3390_; lean_object* v___x_3391_; 
v_one_3381_ = lean_unsigned_to_nat(1u);
v_n_3382_ = lean_nat_sub(v_x_3377_, v_one_3381_);
lean_dec(v_x_3377_);
v_x_3390_ = lean_array_fget_borrowed(v_xs_3373_, v_n_3382_);
v___x_3391_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3374_, v_x_3390_);
if (!lean_is_scalar(v___x_3391_))
{
lean_object* v_val_3395_; 
v_val_3395_ = lean_ctor_get(v___x_3391_, 0);
lean_inc(v_val_3395_);
lean_dec_ref_known(v___x_3391_, 1);
if (lean_obj_tag(v_val_3395_) == 0)
{
lean_object* v_userName_3396_; lean_object* v_type_3397_; uint8_t v_bi_3398_; 
v_userName_3396_ = lean_ctor_get(v_val_3395_, 2);
lean_inc(v_userName_3396_);
v_type_3397_ = lean_ctor_get(v_val_3395_, 3);
lean_inc_ref(v_type_3397_);
v_bi_3398_ = lean_ctor_get_uint8(v_val_3395_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3395_, 4);
v_n_3384_ = v_userName_3396_;
v_ty_3385_ = v_type_3397_;
v_bi_3386_ = v_bi_3398_;
goto v___jp_3383_;
}
else
{
lean_object* v_userName_3399_; lean_object* v_type_3400_; lean_object* v_value_3401_; uint8_t v_nondep_3402_; uint8_t v___y_3409_; 
v_userName_3399_ = lean_ctor_get(v_val_3395_, 2);
lean_inc(v_userName_3399_);
v_type_3400_ = lean_ctor_get(v_val_3395_, 3);
lean_inc_ref(v_type_3400_);
v_value_3401_ = lean_ctor_get(v_val_3395_, 4);
lean_inc_ref(v_value_3401_);
v_nondep_3402_ = lean_ctor_get_uint8(v_val_3395_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3395_, 5);
if (v_nondep_3402_ == 0)
{
v___y_3409_ = v_nondep_3402_;
goto v___jp_3408_;
}
else
{
if (v_generalizeNondepLet_3376_ == 0)
{
v___y_3409_ = v_generalizeNondepLet_3376_;
goto v___jp_3408_;
}
else
{
uint8_t v___x_3413_; 
lean_dec_ref(v_value_3401_);
v___x_3413_ = 0;
v_n_3384_ = v_userName_3399_;
v_ty_3385_ = v_type_3400_;
v_bi_3386_ = v___x_3413_;
goto v___jp_3383_;
}
}
v___jp_3403_:
{
lean_object* v_ty_3404_; lean_object* v_val_3405_; lean_object* v___x_3406_; 
v_ty_3404_ = lean_expr_abstract_range(v_type_3400_, v_n_3382_, v_xs_3373_);
lean_dec_ref(v_type_3400_);
v_val_3405_ = lean_expr_abstract_range(v_value_3401_, v_n_3382_, v_xs_3373_);
lean_dec_ref(v_value_3401_);
v___x_3406_ = l_Lean_Expr_letE___override(v_userName_3399_, v_ty_3404_, v_val_3405_, v_x_3378_, v_nondep_3402_);
v_x_3377_ = v_n_3382_;
v_x_3378_ = v___x_3406_;
goto _start;
}
v___jp_3408_:
{
if (v_usedLetOnly_3375_ == 0)
{
goto v___jp_3403_;
}
else
{
if (v___y_3409_ == 0)
{
uint8_t v___x_3410_; 
v___x_3410_ = lean_expr_has_loose_bvar(v_x_3378_, v_zero_3379_);
if (v___x_3410_ == 0)
{
lean_object* v___x_3411_; 
lean_dec_ref(v_value_3401_);
lean_dec_ref(v_type_3400_);
lean_dec(v_userName_3399_);
v___x_3411_ = lean_expr_lower_loose_bvars(v_x_3378_, v_one_3381_, v_one_3381_);
lean_dec_ref(v_x_3378_);
v_x_3377_ = v_n_3382_;
v_x_3378_ = v___x_3411_;
goto _start;
}
else
{
goto v___jp_3403_;
}
}
else
{
goto v___jp_3403_;
}
}
}
}
}
else
{
lean_object* v___x_3392_; lean_object* v___x_3393_; 
lean_dec_ref(v_x_3378_);
v___x_3392_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3393_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3392_);
v_x_3377_ = v_n_3382_;
v_x_3378_ = v___x_3393_;
goto _start;
}
v___jp_3383_:
{
lean_object* v_ty_3387_; lean_object* v___x_3388_; 
v_ty_3387_ = lean_expr_abstract_range(v_ty_3385_, v_n_3382_, v_xs_3373_);
lean_dec_ref(v_ty_3385_);
v___x_3388_ = l_Lean_mkLambda(v_n_3384_, v_bi_3386_, v_ty_3387_, v_x_3378_);
v_x_3377_ = v_n_3382_;
v_x_3378_ = v___x_3388_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0___boxed(lean_object* v_xs_3414_, lean_object* v_lctx_3415_, lean_object* v_usedLetOnly_3416_, lean_object* v_generalizeNondepLet_3417_, lean_object* v_x_3418_, lean_object* v_x_3419_){
_start:
{
uint8_t v_usedLetOnly_boxed_3420_; uint8_t v_generalizeNondepLet_boxed_3421_; lean_object* v_res_3422_; 
v_usedLetOnly_boxed_3420_ = lean_unbox(v_usedLetOnly_3416_);
v_generalizeNondepLet_boxed_3421_ = lean_unbox(v_generalizeNondepLet_3417_);
v_res_3422_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3414_, v_lctx_3415_, v_usedLetOnly_boxed_3420_, v_generalizeNondepLet_boxed_3421_, v_x_3418_, v_x_3419_);
lean_dec_ref(v_lctx_3415_);
lean_dec_ref(v_xs_3414_);
return v_res_3422_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(lean_object* v_xs_3423_, lean_object* v_lctx_3424_, uint8_t v_usedLetOnly_3425_, uint8_t v_generalizeNondepLet_3426_, lean_object* v_x_3427_, lean_object* v_x_3428_){
_start:
{
lean_object* v_zero_3429_; uint8_t v_isZero_3430_; 
v_zero_3429_ = lean_unsigned_to_nat(0u);
v_isZero_3430_ = lean_nat_dec_eq(v_x_3427_, v_zero_3429_);
if (v_isZero_3430_ == 1)
{
return v_x_3428_;
}
else
{
lean_object* v_one_3431_; lean_object* v_n_3432_; lean_object* v_n_3434_; lean_object* v_ty_3435_; uint8_t v_bi_3436_; lean_object* v_x_3440_; lean_object* v___x_3441_; 
v_one_3431_ = lean_unsigned_to_nat(1u);
v_n_3432_ = lean_nat_sub(v_x_3427_, v_one_3431_);
v_x_3440_ = lean_array_fget_borrowed(v_xs_3423_, v_n_3432_);
v___x_3441_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3424_, v_x_3440_);
if (!lean_is_scalar(v___x_3441_))
{
lean_object* v_val_3445_; 
v_val_3445_ = lean_ctor_get(v___x_3441_, 0);
lean_inc(v_val_3445_);
lean_dec_ref_known(v___x_3441_, 1);
if (lean_obj_tag(v_val_3445_) == 0)
{
lean_object* v_userName_3446_; lean_object* v_type_3447_; uint8_t v_bi_3448_; 
v_userName_3446_ = lean_ctor_get(v_val_3445_, 2);
lean_inc(v_userName_3446_);
v_type_3447_ = lean_ctor_get(v_val_3445_, 3);
lean_inc_ref(v_type_3447_);
v_bi_3448_ = lean_ctor_get_uint8(v_val_3445_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3445_, 4);
v_n_3434_ = v_userName_3446_;
v_ty_3435_ = v_type_3447_;
v_bi_3436_ = v_bi_3448_;
goto v___jp_3433_;
}
else
{
lean_object* v_userName_3449_; lean_object* v_type_3450_; lean_object* v_value_3451_; uint8_t v_nondep_3452_; uint8_t v___y_3459_; 
v_userName_3449_ = lean_ctor_get(v_val_3445_, 2);
lean_inc(v_userName_3449_);
v_type_3450_ = lean_ctor_get(v_val_3445_, 3);
lean_inc_ref(v_type_3450_);
v_value_3451_ = lean_ctor_get(v_val_3445_, 4);
lean_inc_ref(v_value_3451_);
v_nondep_3452_ = lean_ctor_get_uint8(v_val_3445_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3445_, 5);
if (v_nondep_3452_ == 0)
{
v___y_3459_ = v_nondep_3452_;
goto v___jp_3458_;
}
else
{
if (v_generalizeNondepLet_3426_ == 0)
{
v___y_3459_ = v_generalizeNondepLet_3426_;
goto v___jp_3458_;
}
else
{
uint8_t v___x_3463_; 
lean_dec_ref(v_value_3451_);
v___x_3463_ = 0;
v_n_3434_ = v_userName_3449_;
v_ty_3435_ = v_type_3450_;
v_bi_3436_ = v___x_3463_;
goto v___jp_3433_;
}
}
v___jp_3453_:
{
lean_object* v_ty_3454_; lean_object* v_val_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; 
v_ty_3454_ = lean_expr_abstract_range(v_type_3450_, v_n_3432_, v_xs_3423_);
lean_dec_ref(v_type_3450_);
v_val_3455_ = lean_expr_abstract_range(v_value_3451_, v_n_3432_, v_xs_3423_);
lean_dec_ref(v_value_3451_);
v___x_3456_ = l_Lean_Expr_letE___override(v_userName_3449_, v_ty_3454_, v_val_3455_, v_x_3428_, v_nondep_3452_);
v___x_3457_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3423_, v_lctx_3424_, v_usedLetOnly_3425_, v_generalizeNondepLet_3426_, v_n_3432_, v___x_3456_);
return v___x_3457_;
}
v___jp_3458_:
{
if (v_usedLetOnly_3425_ == 0)
{
goto v___jp_3453_;
}
else
{
if (v___y_3459_ == 0)
{
uint8_t v___x_3460_; 
v___x_3460_ = lean_expr_has_loose_bvar(v_x_3428_, v_zero_3429_);
if (v___x_3460_ == 0)
{
lean_object* v___x_3461_; lean_object* v___x_3462_; 
lean_dec_ref(v_value_3451_);
lean_dec_ref(v_type_3450_);
lean_dec(v_userName_3449_);
v___x_3461_ = lean_expr_lower_loose_bvars(v_x_3428_, v_one_3431_, v_one_3431_);
lean_dec_ref(v_x_3428_);
v___x_3462_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3423_, v_lctx_3424_, v_usedLetOnly_3425_, v_generalizeNondepLet_3426_, v_n_3432_, v___x_3461_);
return v___x_3462_;
}
else
{
goto v___jp_3453_;
}
}
else
{
goto v___jp_3453_;
}
}
}
}
}
else
{
lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; 
lean_dec_ref(v_x_3428_);
v___x_3442_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3443_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3442_);
v___x_3444_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3423_, v_lctx_3424_, v_usedLetOnly_3425_, v_generalizeNondepLet_3426_, v_n_3432_, v___x_3443_);
return v___x_3444_;
}
v___jp_3433_:
{
lean_object* v_ty_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; 
v_ty_3437_ = lean_expr_abstract_range(v_ty_3435_, v_n_3432_, v_xs_3423_);
lean_dec_ref(v_ty_3435_);
v___x_3438_ = l_Lean_mkLambda(v_n_3434_, v_bi_3436_, v_ty_3437_, v_x_3428_);
v___x_3439_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3423_, v_lctx_3424_, v_usedLetOnly_3425_, v_generalizeNondepLet_3426_, v_n_3432_, v___x_3438_);
return v___x_3439_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0___boxed(lean_object* v_xs_3464_, lean_object* v_lctx_3465_, lean_object* v_usedLetOnly_3466_, lean_object* v_generalizeNondepLet_3467_, lean_object* v_x_3468_, lean_object* v_x_3469_){
_start:
{
uint8_t v_usedLetOnly_boxed_3470_; uint8_t v_generalizeNondepLet_boxed_3471_; lean_object* v_res_3472_; 
v_usedLetOnly_boxed_3470_ = lean_unbox(v_usedLetOnly_3466_);
v_generalizeNondepLet_boxed_3471_ = lean_unbox(v_generalizeNondepLet_3467_);
v_res_3472_ = l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(v_xs_3464_, v_lctx_3465_, v_usedLetOnly_boxed_3470_, v_generalizeNondepLet_boxed_3471_, v_x_3468_, v_x_3469_);
lean_dec(v_x_3468_);
lean_dec_ref(v_lctx_3465_);
lean_dec_ref(v_xs_3464_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda(lean_object* v_lctx_3473_, lean_object* v_xs_3474_, lean_object* v_b_3475_, uint8_t v_usedLetOnly_3476_, uint8_t v_generalizeNondepLet_3477_){
_start:
{
lean_object* v_b_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; 
v_b_3478_ = lean_expr_abstract(v_b_3475_, v_xs_3474_);
v___x_3479_ = lean_array_get_size(v_xs_3474_);
v___x_3480_ = l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(v_xs_3474_, v_lctx_3473_, v_usedLetOnly_3476_, v_generalizeNondepLet_3477_, v___x_3479_, v_b_3478_);
return v___x_3480_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda___boxed(lean_object* v_lctx_3481_, lean_object* v_xs_3482_, lean_object* v_b_3483_, lean_object* v_usedLetOnly_3484_, lean_object* v_generalizeNondepLet_3485_){
_start:
{
uint8_t v_usedLetOnly_boxed_3486_; uint8_t v_generalizeNondepLet_boxed_3487_; lean_object* v_res_3488_; 
v_usedLetOnly_boxed_3486_ = lean_unbox(v_usedLetOnly_3484_);
v_generalizeNondepLet_boxed_3487_ = lean_unbox(v_generalizeNondepLet_3485_);
v_res_3488_ = l_Lean_LocalContext_mkLambda(v_lctx_3481_, v_xs_3482_, v_b_3483_, v_usedLetOnly_boxed_3486_, v_generalizeNondepLet_boxed_3487_);
lean_dec_ref(v_b_3483_);
lean_dec_ref(v_xs_3482_);
lean_dec_ref(v_lctx_3481_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(lean_object* v_xs_3489_, lean_object* v_lctx_3490_, uint8_t v_usedLetOnly_3491_, uint8_t v_generalizeNondepLet_3492_, lean_object* v_x_3493_, lean_object* v_x_3494_){
_start:
{
lean_object* v_zero_3495_; uint8_t v_isZero_3496_; 
v_zero_3495_ = lean_unsigned_to_nat(0u);
v_isZero_3496_ = lean_nat_dec_eq(v_x_3493_, v_zero_3495_);
if (v_isZero_3496_ == 1)
{
lean_dec(v_x_3493_);
return v_x_3494_;
}
else
{
lean_object* v_one_3497_; lean_object* v_n_3498_; lean_object* v_n_3500_; lean_object* v_ty_3501_; uint8_t v_bi_3502_; lean_object* v_x_3506_; lean_object* v___x_3507_; 
v_one_3497_ = lean_unsigned_to_nat(1u);
v_n_3498_ = lean_nat_sub(v_x_3493_, v_one_3497_);
lean_dec(v_x_3493_);
v_x_3506_ = lean_array_fget_borrowed(v_xs_3489_, v_n_3498_);
v___x_3507_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3490_, v_x_3506_);
if (!lean_is_scalar(v___x_3507_))
{
lean_object* v_val_3511_; 
v_val_3511_ = lean_ctor_get(v___x_3507_, 0);
lean_inc(v_val_3511_);
lean_dec_ref_known(v___x_3507_, 1);
if (lean_obj_tag(v_val_3511_) == 0)
{
lean_object* v_userName_3512_; lean_object* v_type_3513_; uint8_t v_bi_3514_; 
v_userName_3512_ = lean_ctor_get(v_val_3511_, 2);
lean_inc(v_userName_3512_);
v_type_3513_ = lean_ctor_get(v_val_3511_, 3);
lean_inc_ref(v_type_3513_);
v_bi_3514_ = lean_ctor_get_uint8(v_val_3511_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3511_, 4);
v_n_3500_ = v_userName_3512_;
v_ty_3501_ = v_type_3513_;
v_bi_3502_ = v_bi_3514_;
goto v___jp_3499_;
}
else
{
lean_object* v_userName_3515_; lean_object* v_type_3516_; lean_object* v_value_3517_; uint8_t v_nondep_3518_; uint8_t v___y_3525_; 
v_userName_3515_ = lean_ctor_get(v_val_3511_, 2);
lean_inc(v_userName_3515_);
v_type_3516_ = lean_ctor_get(v_val_3511_, 3);
lean_inc_ref(v_type_3516_);
v_value_3517_ = lean_ctor_get(v_val_3511_, 4);
lean_inc_ref(v_value_3517_);
v_nondep_3518_ = lean_ctor_get_uint8(v_val_3511_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3511_, 5);
if (v_nondep_3518_ == 0)
{
v___y_3525_ = v_nondep_3518_;
goto v___jp_3524_;
}
else
{
if (v_generalizeNondepLet_3492_ == 0)
{
v___y_3525_ = v_generalizeNondepLet_3492_;
goto v___jp_3524_;
}
else
{
uint8_t v___x_3529_; 
lean_dec_ref(v_value_3517_);
v___x_3529_ = 0;
v_n_3500_ = v_userName_3515_;
v_ty_3501_ = v_type_3516_;
v_bi_3502_ = v___x_3529_;
goto v___jp_3499_;
}
}
v___jp_3519_:
{
lean_object* v_ty_3520_; lean_object* v_val_3521_; lean_object* v___x_3522_; 
v_ty_3520_ = lean_expr_abstract_range(v_type_3516_, v_n_3498_, v_xs_3489_);
lean_dec_ref(v_type_3516_);
v_val_3521_ = lean_expr_abstract_range(v_value_3517_, v_n_3498_, v_xs_3489_);
lean_dec_ref(v_value_3517_);
v___x_3522_ = l_Lean_Expr_letE___override(v_userName_3515_, v_ty_3520_, v_val_3521_, v_x_3494_, v_nondep_3518_);
v_x_3493_ = v_n_3498_;
v_x_3494_ = v___x_3522_;
goto _start;
}
v___jp_3524_:
{
if (v_usedLetOnly_3491_ == 0)
{
goto v___jp_3519_;
}
else
{
if (v___y_3525_ == 0)
{
uint8_t v___x_3526_; 
v___x_3526_ = lean_expr_has_loose_bvar(v_x_3494_, v_zero_3495_);
if (v___x_3526_ == 0)
{
lean_object* v___x_3527_; 
lean_dec_ref(v_value_3517_);
lean_dec_ref(v_type_3516_);
lean_dec(v_userName_3515_);
v___x_3527_ = lean_expr_lower_loose_bvars(v_x_3494_, v_one_3497_, v_one_3497_);
lean_dec_ref(v_x_3494_);
v_x_3493_ = v_n_3498_;
v_x_3494_ = v___x_3527_;
goto _start;
}
else
{
goto v___jp_3519_;
}
}
else
{
goto v___jp_3519_;
}
}
}
}
}
else
{
lean_object* v___x_3508_; lean_object* v___x_3509_; 
lean_dec_ref(v_x_3494_);
v___x_3508_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3509_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3508_);
v_x_3493_ = v_n_3498_;
v_x_3494_ = v___x_3509_;
goto _start;
}
v___jp_3499_:
{
lean_object* v_ty_3503_; lean_object* v___x_3504_; 
v_ty_3503_ = lean_expr_abstract_range(v_ty_3501_, v_n_3498_, v_xs_3489_);
lean_dec_ref(v_ty_3501_);
v___x_3504_ = l_Lean_mkForall(v_n_3500_, v_bi_3502_, v_ty_3503_, v_x_3494_);
v_x_3493_ = v_n_3498_;
v_x_3494_ = v___x_3504_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0___boxed(lean_object* v_xs_3530_, lean_object* v_lctx_3531_, lean_object* v_usedLetOnly_3532_, lean_object* v_generalizeNondepLet_3533_, lean_object* v_x_3534_, lean_object* v_x_3535_){
_start:
{
uint8_t v_usedLetOnly_boxed_3536_; uint8_t v_generalizeNondepLet_boxed_3537_; lean_object* v_res_3538_; 
v_usedLetOnly_boxed_3536_ = lean_unbox(v_usedLetOnly_3532_);
v_generalizeNondepLet_boxed_3537_ = lean_unbox(v_generalizeNondepLet_3533_);
v_res_3538_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3530_, v_lctx_3531_, v_usedLetOnly_boxed_3536_, v_generalizeNondepLet_boxed_3537_, v_x_3534_, v_x_3535_);
lean_dec_ref(v_lctx_3531_);
lean_dec_ref(v_xs_3530_);
return v_res_3538_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(lean_object* v_xs_3539_, lean_object* v_lctx_3540_, uint8_t v_usedLetOnly_3541_, uint8_t v_generalizeNondepLet_3542_, lean_object* v_x_3543_, lean_object* v_x_3544_){
_start:
{
lean_object* v_zero_3545_; uint8_t v_isZero_3546_; 
v_zero_3545_ = lean_unsigned_to_nat(0u);
v_isZero_3546_ = lean_nat_dec_eq(v_x_3543_, v_zero_3545_);
if (v_isZero_3546_ == 1)
{
return v_x_3544_;
}
else
{
lean_object* v_one_3547_; lean_object* v_n_3548_; lean_object* v_n_3550_; lean_object* v_ty_3551_; uint8_t v_bi_3552_; lean_object* v_x_3556_; lean_object* v___x_3557_; 
v_one_3547_ = lean_unsigned_to_nat(1u);
v_n_3548_ = lean_nat_sub(v_x_3543_, v_one_3547_);
v_x_3556_ = lean_array_fget_borrowed(v_xs_3539_, v_n_3548_);
v___x_3557_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3540_, v_x_3556_);
if (!lean_is_scalar(v___x_3557_))
{
lean_object* v_val_3561_; 
v_val_3561_ = lean_ctor_get(v___x_3557_, 0);
lean_inc(v_val_3561_);
lean_dec_ref_known(v___x_3557_, 1);
if (lean_obj_tag(v_val_3561_) == 0)
{
lean_object* v_userName_3562_; lean_object* v_type_3563_; uint8_t v_bi_3564_; 
v_userName_3562_ = lean_ctor_get(v_val_3561_, 2);
lean_inc(v_userName_3562_);
v_type_3563_ = lean_ctor_get(v_val_3561_, 3);
lean_inc_ref(v_type_3563_);
v_bi_3564_ = lean_ctor_get_uint8(v_val_3561_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3561_, 4);
v_n_3550_ = v_userName_3562_;
v_ty_3551_ = v_type_3563_;
v_bi_3552_ = v_bi_3564_;
goto v___jp_3549_;
}
else
{
lean_object* v_userName_3565_; lean_object* v_type_3566_; lean_object* v_value_3567_; uint8_t v_nondep_3568_; uint8_t v___y_3575_; 
v_userName_3565_ = lean_ctor_get(v_val_3561_, 2);
lean_inc(v_userName_3565_);
v_type_3566_ = lean_ctor_get(v_val_3561_, 3);
lean_inc_ref(v_type_3566_);
v_value_3567_ = lean_ctor_get(v_val_3561_, 4);
lean_inc_ref(v_value_3567_);
v_nondep_3568_ = lean_ctor_get_uint8(v_val_3561_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3561_, 5);
if (v_nondep_3568_ == 0)
{
v___y_3575_ = v_nondep_3568_;
goto v___jp_3574_;
}
else
{
if (v_generalizeNondepLet_3542_ == 0)
{
v___y_3575_ = v_generalizeNondepLet_3542_;
goto v___jp_3574_;
}
else
{
uint8_t v___x_3579_; 
lean_dec_ref(v_value_3567_);
v___x_3579_ = 0;
v_n_3550_ = v_userName_3565_;
v_ty_3551_ = v_type_3566_;
v_bi_3552_ = v___x_3579_;
goto v___jp_3549_;
}
}
v___jp_3569_:
{
lean_object* v_ty_3570_; lean_object* v_val_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; 
v_ty_3570_ = lean_expr_abstract_range(v_type_3566_, v_n_3548_, v_xs_3539_);
lean_dec_ref(v_type_3566_);
v_val_3571_ = lean_expr_abstract_range(v_value_3567_, v_n_3548_, v_xs_3539_);
lean_dec_ref(v_value_3567_);
v___x_3572_ = l_Lean_Expr_letE___override(v_userName_3565_, v_ty_3570_, v_val_3571_, v_x_3544_, v_nondep_3568_);
v___x_3573_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3539_, v_lctx_3540_, v_usedLetOnly_3541_, v_generalizeNondepLet_3542_, v_n_3548_, v___x_3572_);
return v___x_3573_;
}
v___jp_3574_:
{
if (v_usedLetOnly_3541_ == 0)
{
goto v___jp_3569_;
}
else
{
if (v___y_3575_ == 0)
{
uint8_t v___x_3576_; 
v___x_3576_ = lean_expr_has_loose_bvar(v_x_3544_, v_zero_3545_);
if (v___x_3576_ == 0)
{
lean_object* v___x_3577_; lean_object* v___x_3578_; 
lean_dec_ref(v_value_3567_);
lean_dec_ref(v_type_3566_);
lean_dec(v_userName_3565_);
v___x_3577_ = lean_expr_lower_loose_bvars(v_x_3544_, v_one_3547_, v_one_3547_);
lean_dec_ref(v_x_3544_);
v___x_3578_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3539_, v_lctx_3540_, v_usedLetOnly_3541_, v_generalizeNondepLet_3542_, v_n_3548_, v___x_3577_);
return v___x_3578_;
}
else
{
goto v___jp_3569_;
}
}
else
{
goto v___jp_3569_;
}
}
}
}
}
else
{
lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; 
lean_dec_ref(v_x_3544_);
v___x_3558_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3559_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3558_);
v___x_3560_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3539_, v_lctx_3540_, v_usedLetOnly_3541_, v_generalizeNondepLet_3542_, v_n_3548_, v___x_3559_);
return v___x_3560_;
}
v___jp_3549_:
{
lean_object* v_ty_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; 
v_ty_3553_ = lean_expr_abstract_range(v_ty_3551_, v_n_3548_, v_xs_3539_);
lean_dec_ref(v_ty_3551_);
v___x_3554_ = l_Lean_mkForall(v_n_3550_, v_bi_3552_, v_ty_3553_, v_x_3544_);
v___x_3555_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3539_, v_lctx_3540_, v_usedLetOnly_3541_, v_generalizeNondepLet_3542_, v_n_3548_, v___x_3554_);
return v___x_3555_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0___boxed(lean_object* v_xs_3580_, lean_object* v_lctx_3581_, lean_object* v_usedLetOnly_3582_, lean_object* v_generalizeNondepLet_3583_, lean_object* v_x_3584_, lean_object* v_x_3585_){
_start:
{
uint8_t v_usedLetOnly_boxed_3586_; uint8_t v_generalizeNondepLet_boxed_3587_; lean_object* v_res_3588_; 
v_usedLetOnly_boxed_3586_ = lean_unbox(v_usedLetOnly_3582_);
v_generalizeNondepLet_boxed_3587_ = lean_unbox(v_generalizeNondepLet_3583_);
v_res_3588_ = l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(v_xs_3580_, v_lctx_3581_, v_usedLetOnly_boxed_3586_, v_generalizeNondepLet_boxed_3587_, v_x_3584_, v_x_3585_);
lean_dec(v_x_3584_);
lean_dec_ref(v_lctx_3581_);
lean_dec_ref(v_xs_3580_);
return v_res_3588_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall(lean_object* v_lctx_3589_, lean_object* v_xs_3590_, lean_object* v_b_3591_, uint8_t v_usedLetOnly_3592_, uint8_t v_generalizeNondepLet_3593_){
_start:
{
lean_object* v_b_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; 
v_b_3594_ = lean_expr_abstract(v_b_3591_, v_xs_3590_);
v___x_3595_ = lean_array_get_size(v_xs_3590_);
v___x_3596_ = l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(v_xs_3590_, v_lctx_3589_, v_usedLetOnly_3592_, v_generalizeNondepLet_3593_, v___x_3595_, v_b_3594_);
return v___x_3596_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall___boxed(lean_object* v_lctx_3597_, lean_object* v_xs_3598_, lean_object* v_b_3599_, lean_object* v_usedLetOnly_3600_, lean_object* v_generalizeNondepLet_3601_){
_start:
{
uint8_t v_usedLetOnly_boxed_3602_; uint8_t v_generalizeNondepLet_boxed_3603_; lean_object* v_res_3604_; 
v_usedLetOnly_boxed_3602_ = lean_unbox(v_usedLetOnly_3600_);
v_generalizeNondepLet_boxed_3603_ = lean_unbox(v_generalizeNondepLet_3601_);
v_res_3604_ = l_Lean_LocalContext_mkForall(v_lctx_3597_, v_xs_3598_, v_b_3599_, v_usedLetOnly_boxed_3602_, v_generalizeNondepLet_boxed_3603_);
lean_dec_ref(v_b_3599_);
lean_dec_ref(v_xs_3598_);
lean_dec_ref(v_lctx_3597_);
return v_res_3604_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg___lam__0(lean_object* v_toPure_3605_, lean_object* v_p_3606_, lean_object* v_d_3607_){
_start:
{
if (!lean_is_scalar(v_d_3607_))
{
lean_object* v_val_3611_; lean_object* v___x_3612_; 
lean_dec(v_toPure_3605_);
v_val_3611_ = lean_ctor_get(v_d_3607_, 0);
lean_inc(v_val_3611_);
lean_dec_ref_known(v_d_3607_, 1);
v___x_3612_ = lean_apply_1(v_p_3606_, v_val_3611_);
return v___x_3612_;
}
else
{
uint8_t v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; 
lean_dec(v_p_3606_);
v___x_3608_ = 0;
v___x_3609_ = lean_box(v___x_3608_);
v___x_3610_ = lean_apply_2(v_toPure_3605_, lean_box(0), v___x_3609_);
return v___x_3610_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg(lean_object* v_inst_3613_, lean_object* v_lctx_3614_, lean_object* v_p_3615_){
_start:
{
lean_object* v_toApplicative_3616_; lean_object* v_decls_3617_; lean_object* v_toPure_3618_; lean_object* v___f_3619_; lean_object* v___x_3620_; 
v_toApplicative_3616_ = lean_ctor_get(v_inst_3613_, 0);
v_decls_3617_ = lean_ctor_get(v_lctx_3614_, 1);
lean_inc_ref(v_decls_3617_);
lean_dec_ref(v_lctx_3614_);
v_toPure_3618_ = lean_ctor_get(v_toApplicative_3616_, 1);
lean_inc(v_toPure_3618_);
v___f_3619_ = lean_alloc_closure((void*)(l_Lean_LocalContext_anyM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3619_, 0, v_toPure_3618_);
lean_closure_set(v___f_3619_, 1, v_p_3615_);
v___x_3620_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3613_, v_decls_3617_, v___f_3619_);
return v___x_3620_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM(lean_object* v_m_3621_, lean_object* v_inst_3622_, lean_object* v_lctx_3623_, lean_object* v_p_3624_){
_start:
{
lean_object* v_toApplicative_3625_; lean_object* v_decls_3626_; lean_object* v_toPure_3627_; lean_object* v___f_3628_; lean_object* v___x_3629_; 
v_toApplicative_3625_ = lean_ctor_get(v_inst_3622_, 0);
v_decls_3626_ = lean_ctor_get(v_lctx_3623_, 1);
lean_inc_ref(v_decls_3626_);
lean_dec_ref(v_lctx_3623_);
v_toPure_3627_ = lean_ctor_get(v_toApplicative_3625_, 1);
lean_inc(v_toPure_3627_);
v___f_3628_ = lean_alloc_closure((void*)(l_Lean_LocalContext_anyM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3628_, 0, v_toPure_3627_);
lean_closure_set(v___f_3628_, 1, v_p_3624_);
v___x_3629_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3622_, v_decls_3626_, v___f_3628_);
return v___x_3629_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0(lean_object* v_toPure_3630_, uint8_t v_b_3631_){
_start:
{
if (v_b_3631_ == 0)
{
uint8_t v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; 
v___x_3632_ = 1;
v___x_3633_ = lean_box(v___x_3632_);
v___x_3634_ = lean_apply_2(v_toPure_3630_, lean_box(0), v___x_3633_);
return v___x_3634_;
}
else
{
uint8_t v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; 
v___x_3635_ = 0;
v___x_3636_ = lean_box(v___x_3635_);
v___x_3637_ = lean_apply_2(v_toPure_3630_, lean_box(0), v___x_3636_);
return v___x_3637_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0___boxed(lean_object* v_toPure_3638_, lean_object* v_b_3639_){
_start:
{
uint8_t v_b_boxed_3640_; lean_object* v_res_3641_; 
v_b_boxed_3640_ = lean_unbox(v_b_3639_);
v_res_3641_ = l_Lean_LocalContext_allM___redArg___lam__0(v_toPure_3638_, v_b_boxed_3640_);
return v_res_3641_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__2(lean_object* v_toPure_3642_, lean_object* v_toBind_3643_, lean_object* v___f_3644_, lean_object* v_p_3645_, lean_object* v_v_3646_){
_start:
{
if (!lean_is_scalar(v_v_3646_))
{
lean_object* v_val_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; 
lean_dec(v_toPure_3642_);
v_val_3651_ = lean_ctor_get(v_v_3646_, 0);
lean_inc(v_val_3651_);
lean_dec_ref_known(v_v_3646_, 1);
v___x_3652_ = lean_apply_1(v_p_3645_, v_val_3651_);
v___x_3653_ = lean_apply_4(v_toBind_3643_, lean_box(0), lean_box(0), v___x_3652_, v___f_3644_);
return v___x_3653_;
}
else
{
uint8_t v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; 
lean_dec(v_p_3645_);
v___x_3647_ = 1;
v___x_3648_ = lean_box(v___x_3647_);
v___x_3649_ = lean_apply_2(v_toPure_3642_, lean_box(0), v___x_3648_);
v___x_3650_ = lean_apply_4(v_toBind_3643_, lean_box(0), lean_box(0), v___x_3649_, v___f_3644_);
return v___x_3650_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg(lean_object* v_inst_3654_, lean_object* v_lctx_3655_, lean_object* v_p_3656_){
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
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM(lean_object* v_m_3665_, lean_object* v_inst_3666_, lean_object* v_lctx_3667_, lean_object* v_p_3668_){
_start:
{
lean_object* v_toApplicative_3669_; lean_object* v_decls_3670_; lean_object* v_toBind_3671_; lean_object* v_toPure_3672_; lean_object* v___f_3673_; lean_object* v___f_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; 
v_toApplicative_3669_ = lean_ctor_get(v_inst_3666_, 0);
v_decls_3670_ = lean_ctor_get(v_lctx_3667_, 1);
lean_inc_ref(v_decls_3670_);
lean_dec_ref(v_lctx_3667_);
v_toBind_3671_ = lean_ctor_get(v_inst_3666_, 1);
lean_inc_n(v_toBind_3671_, 2);
v_toPure_3672_ = lean_ctor_get(v_toApplicative_3669_, 1);
lean_inc_n(v_toPure_3672_, 2);
v___f_3673_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3673_, 0, v_toPure_3672_);
lean_inc_ref(v___f_3673_);
v___f_3674_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3674_, 0, v_toPure_3672_);
lean_closure_set(v___f_3674_, 1, v_toBind_3671_);
lean_closure_set(v___f_3674_, 2, v___f_3673_);
lean_closure_set(v___f_3674_, 3, v_p_3668_);
v___x_3675_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3666_, v_decls_3670_, v___f_3674_);
v___x_3676_ = lean_apply_4(v_toBind_3671_, lean_box(0), lean_box(0), v___x_3675_, v___f_3673_);
return v___x_3676_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_any___lam__0(lean_object* v_p_3677_, lean_object* v_d_3678_){
_start:
{
if (!lean_is_scalar(v_d_3678_))
{
lean_object* v_val_3680_; lean_object* v___x_3681_; uint8_t v___x_3682_; 
v_val_3680_ = lean_ctor_get(v_d_3678_, 0);
lean_inc(v_val_3680_);
lean_dec_ref_known(v_d_3678_, 1);
v___x_3681_ = lean_apply_1(v_p_3677_, v_val_3680_);
v___x_3682_ = lean_unbox(v___x_3681_);
return v___x_3682_;
}
else
{
uint8_t v___x_3679_; 
lean_dec_ref(v_p_3677_);
v___x_3679_ = 0;
return v___x_3679_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___lam__0___boxed(lean_object* v_p_3683_, lean_object* v_d_3684_){
_start:
{
uint8_t v_res_3685_; lean_object* v_r_3686_; 
v_res_3685_ = l_Lean_LocalContext_any___lam__0(v_p_3683_, v_d_3684_);
v_r_3686_ = lean_box(v_res_3685_);
return v_r_3686_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_any(lean_object* v_lctx_3687_, lean_object* v_p_3688_){
_start:
{
lean_object* v___x_3689_; lean_object* v_decls_3690_; lean_object* v___f_3691_; lean_object* v___x_3692_; uint8_t v___x_3693_; 
v___x_3689_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v_decls_3690_ = lean_ctor_get(v_lctx_3687_, 1);
lean_inc_ref(v_decls_3690_);
lean_dec_ref(v_lctx_3687_);
v___f_3691_ = lean_alloc_closure((void*)(l_Lean_LocalContext_any___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3691_, 0, v_p_3688_);
v___x_3692_ = l_Lean_PersistentArray_anyM___redArg(v___x_3689_, v_decls_3690_, v___f_3691_);
v___x_3693_ = lean_unbox(v___x_3692_);
lean_dec(v___x_3692_);
return v___x_3693_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___boxed(lean_object* v_lctx_3694_, lean_object* v_p_3695_){
_start:
{
uint8_t v_res_3696_; lean_object* v_r_3697_; 
v_res_3696_ = l_Lean_LocalContext_any(v_lctx_3694_, v_p_3695_);
v_r_3697_ = lean_box(v_res_3696_);
return v_r_3697_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_all___lam__0(lean_object* v_p_3698_, lean_object* v_v_3699_){
_start:
{
if (!lean_is_scalar(v_v_3699_))
{
lean_object* v_val_3701_; lean_object* v___x_3702_; uint8_t v___x_3703_; 
v_val_3701_ = lean_ctor_get(v_v_3699_, 0);
lean_inc(v_val_3701_);
lean_dec_ref_known(v_v_3699_, 1);
v___x_3702_ = lean_apply_1(v_p_3698_, v_val_3701_);
v___x_3703_ = lean_unbox(v___x_3702_);
if (v___x_3703_ == 0)
{
uint8_t v___x_3704_; 
v___x_3704_ = 1;
return v___x_3704_;
}
else
{
uint8_t v___x_3705_; 
v___x_3705_ = 0;
return v___x_3705_;
}
}
else
{
uint8_t v___x_3700_; 
lean_dec_ref(v_p_3698_);
v___x_3700_ = 0;
return v___x_3700_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___lam__0___boxed(lean_object* v_p_3706_, lean_object* v_v_3707_){
_start:
{
uint8_t v_res_3708_; lean_object* v_r_3709_; 
v_res_3708_ = l_Lean_LocalContext_all___lam__0(v_p_3706_, v_v_3707_);
v_r_3709_ = lean_box(v_res_3708_);
return v_r_3709_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_all(lean_object* v_lctx_3710_, lean_object* v_p_3711_){
_start:
{
lean_object* v___x_3712_; lean_object* v_decls_3713_; lean_object* v___f_3714_; lean_object* v___x_3715_; uint8_t v___x_3716_; 
v___x_3712_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v_decls_3713_ = lean_ctor_get(v_lctx_3710_, 1);
lean_inc_ref(v_decls_3713_);
lean_dec_ref(v_lctx_3710_);
v___f_3714_ = lean_alloc_closure((void*)(l_Lean_LocalContext_all___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3714_, 0, v_p_3711_);
v___x_3715_ = l_Lean_PersistentArray_anyM___redArg(v___x_3712_, v_decls_3713_, v___f_3714_);
v___x_3716_ = lean_unbox(v___x_3715_);
lean_dec(v___x_3715_);
if (v___x_3716_ == 0)
{
uint8_t v___x_3717_; 
v___x_3717_ = 1;
return v___x_3717_;
}
else
{
uint8_t v___x_3718_; 
v___x_3718_ = 0;
return v___x_3718_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___boxed(lean_object* v_lctx_3719_, lean_object* v_p_3720_){
_start:
{
uint8_t v_res_3721_; lean_object* v_r_3722_; 
v_res_3721_ = l_Lean_LocalContext_all(v_lctx_3719_, v_p_3720_);
v_r_3722_ = lean_box(v_res_3721_);
return v_r_3722_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(lean_object* v_i_3723_, lean_object* v_a_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_){
_start:
{
lean_object* v_zero_3727_; uint8_t v_isZero_3728_; 
v_zero_3727_ = lean_unsigned_to_nat(0u);
v_isZero_3728_ = lean_nat_dec_eq(v_i_3723_, v_zero_3727_);
if (v_isZero_3728_ == 1)
{
lean_object* v___x_3729_; lean_object* v___x_3730_; 
lean_dec(v_i_3723_);
v___x_3729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3729_, 0, v_a_3724_);
lean_ctor_set(v___x_3729_, 1, v___y_3725_);
v___x_3730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3730_, 0, v___x_3729_);
lean_ctor_set(v___x_3730_, 1, v___y_3726_);
return v___x_3730_;
}
else
{
lean_object* v_decls_3731_; lean_object* v_size_3732_; lean_object* v___x_3733_; lean_object* v_one_3734_; lean_object* v_n_3735_; lean_object* v___y_3737_; lean_object* v___y_3738_; lean_object* v___y_3739_; lean_object* v___y_3740_; lean_object* v___y_3744_; lean_object* v___y_3745_; lean_object* v___y_3752_; lean_object* v___y_3753_; uint8_t v___y_3754_; lean_object* v___y_3758_; lean_object* v___y_3759_; lean_object* v___y_3764_; uint8_t v___x_3768_; 
v_decls_3731_ = lean_ctor_get(v_a_3724_, 1);
v_size_3732_ = lean_ctor_get(v_decls_3731_, 2);
v___x_3733_ = lean_box(0);
v_one_3734_ = lean_unsigned_to_nat(1u);
v_n_3735_ = lean_nat_sub(v_i_3723_, v_one_3734_);
lean_dec(v_i_3723_);
v___x_3768_ = lean_nat_dec_lt(v_n_3735_, v_size_3732_);
if (v___x_3768_ == 0)
{
lean_object* v___x_3769_; 
v___x_3769_ = l_outOfBounds___redArg(v___x_3733_);
v___y_3764_ = v___x_3769_;
goto v___jp_3763_;
}
else
{
lean_object* v___x_3770_; 
v___x_3770_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3733_, v_decls_3731_, v_n_3735_);
v___y_3764_ = v___x_3770_;
goto v___jp_3763_;
}
v___jp_3736_:
{
lean_object* v___x_3741_; 
v___x_3741_ = l_Lean_LocalContext_setUserName(v_a_3724_, v___y_3740_, v___y_3739_);
lean_dec(v___y_3740_);
v_i_3723_ = v_n_3735_;
v_a_3724_ = v___x_3741_;
v___y_3725_ = v___y_3737_;
v___y_3726_ = v___y_3738_;
goto _start;
}
v___jp_3743_:
{
lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v_fst_3748_; lean_object* v_snd_3749_; lean_object* v_fvarId_3750_; 
lean_inc(v___y_3744_);
v___x_3746_ = l_Lean_NameSet_insert(v___y_3725_, v___y_3744_);
v___x_3747_ = l_Lean_sanitizeName(v___y_3744_, v___y_3726_);
v_fst_3748_ = lean_ctor_get(v___x_3747_, 0);
lean_inc(v_fst_3748_);
v_snd_3749_ = lean_ctor_get(v___x_3747_, 1);
lean_inc(v_snd_3749_);
lean_dec_ref(v___x_3747_);
v_fvarId_3750_ = lean_ctor_get(v___y_3745_, 1);
lean_inc(v_fvarId_3750_);
lean_dec_ref(v___y_3745_);
v___y_3737_ = v___x_3746_;
v___y_3738_ = v_snd_3749_;
v___y_3739_ = v_fst_3748_;
v___y_3740_ = v_fvarId_3750_;
goto v___jp_3736_;
}
v___jp_3751_:
{
if (v___y_3754_ == 0)
{
lean_object* v___x_3755_; 
lean_dec_ref(v___y_3753_);
v___x_3755_ = l_Lean_NameSet_insert(v___y_3725_, v___y_3752_);
v_i_3723_ = v_n_3735_;
v___y_3725_ = v___x_3755_;
goto _start;
}
else
{
v___y_3744_ = v___y_3752_;
v___y_3745_ = v___y_3753_;
goto v___jp_3743_;
}
}
v___jp_3757_:
{
uint8_t v___x_3760_; 
v___x_3760_ = l_Lean_Name_hasMacroScopes(v___y_3759_);
if (v___x_3760_ == 0)
{
lean_object* v_userName_3761_; uint8_t v___x_3762_; 
v_userName_3761_ = lean_ctor_get(v___y_3758_, 2);
v___x_3762_ = l_Lean_NameSet_contains(v___y_3725_, v_userName_3761_);
v___y_3752_ = v___y_3759_;
v___y_3753_ = v___y_3758_;
v___y_3754_ = v___x_3762_;
goto v___jp_3751_;
}
else
{
v___y_3744_ = v___y_3759_;
v___y_3745_ = v___y_3758_;
goto v___jp_3743_;
}
}
v___jp_3763_:
{
if (!lean_is_scalar(v___y_3764_))
{
lean_object* v_val_3766_; lean_object* v_userName_3767_; 
v_val_3766_ = lean_ctor_get(v___y_3764_, 0);
lean_inc(v_val_3766_);
lean_dec_ref_known(v___y_3764_, 1);
v_userName_3767_ = lean_ctor_get(v_val_3766_, 2);
lean_inc(v_userName_3767_);
v___y_3758_ = v_val_3766_;
v___y_3759_ = v_userName_3767_;
goto v___jp_3757_;
}
else
{
v_i_3723_ = v_n_3735_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sanitizeNames(lean_object* v_lctx_3771_, lean_object* v_a_3772_){
_start:
{
lean_object* v_options_3773_; uint8_t v___x_3774_; 
v_options_3773_ = lean_ctor_get(v_a_3772_, 0);
v___x_3774_ = l_Lean_getSanitizeNames(v_options_3773_);
if (v___x_3774_ == 0)
{
lean_object* v___x_3775_; 
v___x_3775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3775_, 0, v_lctx_3771_);
lean_ctor_set(v___x_3775_, 1, v_a_3772_);
return v___x_3775_;
}
else
{
lean_object* v_decls_3776_; lean_object* v_size_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v_fst_3780_; lean_object* v_snd_3781_; lean_object* v_fst_3782_; lean_object* v___x_3784_; uint8_t v_isShared_3785_; uint8_t v_isSharedCheck_3789_; 
v_decls_3776_ = lean_ctor_get(v_lctx_3771_, 1);
v_size_3777_ = lean_ctor_get(v_decls_3776_, 2);
lean_inc(v_size_3777_);
v___x_3778_ = l_Lean_NameSet_empty;
v___x_3779_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(v_size_3777_, v_lctx_3771_, v___x_3778_, v_a_3772_);
v_fst_3780_ = lean_ctor_get(v___x_3779_, 0);
lean_inc(v_fst_3780_);
v_snd_3781_ = lean_ctor_get(v___x_3779_, 1);
lean_inc(v_snd_3781_);
lean_dec_ref(v___x_3779_);
v_fst_3782_ = lean_ctor_get(v_fst_3780_, 0);
v_isSharedCheck_3789_ = !lean_is_exclusive(v_fst_3780_);
if (v_isSharedCheck_3789_ == 0)
{
lean_object* v_unused_3790_; 
v_unused_3790_ = lean_ctor_get(v_fst_3780_, 1);
lean_dec(v_unused_3790_);
v___x_3784_ = v_fst_3780_;
v_isShared_3785_ = v_isSharedCheck_3789_;
goto v_resetjp_3783_;
}
else
{
lean_inc(v_fst_3782_);
lean_dec(v_fst_3780_);
v___x_3784_ = lean_box(0);
v_isShared_3785_ = v_isSharedCheck_3789_;
goto v_resetjp_3783_;
}
v_resetjp_3783_:
{
lean_object* v___x_3787_; 
if (v_isShared_3785_ == 0)
{
lean_ctor_set(v___x_3784_, 1, v_snd_3781_);
v___x_3787_ = v___x_3784_;
goto v_reusejp_3786_;
}
else
{
lean_object* v_reuseFailAlloc_3788_; 
v_reuseFailAlloc_3788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3788_, 0, v_fst_3782_);
lean_ctor_set(v_reuseFailAlloc_3788_, 1, v_snd_3781_);
v___x_3787_ = v_reuseFailAlloc_3788_;
goto v_reusejp_3786_;
}
v_reusejp_3786_:
{
return v___x_3787_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(lean_object* v_n_3791_, lean_object* v_i_3792_, lean_object* v_a_3793_, lean_object* v_a_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_){
_start:
{
lean_object* v___x_3797_; 
v___x_3797_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(v_i_3792_, v_a_3794_, v___y_3795_, v___y_3796_);
return v___x_3797_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___boxed(lean_object* v_n_3798_, lean_object* v_i_3799_, lean_object* v_a_3800_, lean_object* v_a_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_){
_start:
{
lean_object* v_res_3804_; 
v_res_3804_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(v_n_3798_, v_i_3799_, v_a_3800_, v_a_3801_, v___y_3802_, v___y_3803_);
lean_dec(v_n_3798_);
return v_res_3804_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f(lean_object* v_lctx_3805_, lean_object* v_fvarId_3806_){
_start:
{
lean_object* v___y_3808_; lean_object* v___y_3809_; lean_object* v___y_3810_; lean_object* v___y_3815_; lean_object* v___y_3816_; lean_object* v___y_3817_; lean_object* v___x_3819_; 
v___x_3819_ = lean_local_ctx_find(v_lctx_3805_, v_fvarId_3806_);
if (!lean_is_scalar(v___x_3819_))
{
lean_object* v_val_3821_; lean_object* v___y_3823_; lean_object* v_userName_3828_; 
v_val_3821_ = lean_ctor_get(v___x_3819_, 0);
lean_inc(v_val_3821_);
lean_dec_ref_known(v___x_3819_, 1);
v_userName_3828_ = lean_ctor_get(v_val_3821_, 2);
lean_inc(v_userName_3828_);
v___y_3823_ = v_userName_3828_;
goto v___jp_3822_;
v___jp_3822_:
{
lean_object* v___x_3824_; 
v___x_3824_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_3805_, v___y_3823_);
if (!lean_is_scalar(v___x_3824_))
{
lean_object* v_val_3826_; lean_object* v_fvarId_3827_; 
v_val_3826_ = lean_ctor_get(v___x_3824_, 0);
lean_inc(v_val_3826_);
lean_dec_ref_known(v___x_3824_, 1);
v_fvarId_3827_ = lean_ctor_get(v_val_3821_, 1);
lean_inc(v_fvarId_3827_);
lean_dec(v_val_3821_);
v___y_3815_ = v___y_3823_;
v___y_3816_ = v_val_3826_;
v___y_3817_ = v_fvarId_3827_;
goto v___jp_3814_;
}
else
{
lean_object* v___x_3825_; 
lean_dec(v___y_3823_);
lean_dec(v_val_3821_);
v___x_3825_ = lean_box(0);
return v___x_3825_;
}
}
}
else
{
lean_object* v___x_3820_; 
v___x_3820_ = lean_box(0);
return v___x_3820_;
}
v___jp_3807_:
{
uint8_t v___x_3811_; 
v___x_3811_ = l_Lean_instBEqFVarId_beq(v___y_3809_, v___y_3810_);
lean_dec(v___y_3810_);
lean_dec(v___y_3809_);
if (v___x_3811_ == 0)
{
lean_object* v___x_3812_; 
lean_dec(v___y_3808_);
v___x_3812_ = lean_box(0);
return v___x_3812_;
}
else
{
lean_object* v___x_3813_; 
v___x_3813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3813_, 0, v___y_3808_);
return v___x_3813_;
}
}
v___jp_3814_:
{
lean_object* v_fvarId_3818_; 
v_fvarId_3818_ = lean_ctor_get(v___y_3816_, 1);
lean_inc(v_fvarId_3818_);
lean_dec_ref(v___y_3816_);
v___y_3808_ = v___y_3815_;
v___y_3809_ = v___y_3817_;
v___y_3810_ = v_fvarId_3818_;
goto v___jp_3807_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f___boxed(lean_object* v_lctx_3829_, lean_object* v_fvarId_3830_){
_start:
{
lean_object* v_res_3831_; 
v_res_3831_ = l_Lean_LocalContext_getRoundtrippingUserName_x3f(v_lctx_3829_, v_fvarId_3830_);
lean_dec(v_fvarId_3830_);
lean_dec_ref(v_lctx_3829_);
return v_res_3831_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(size_t v_sz_3832_, size_t v_i_3833_, lean_object* v_bs_3834_){
_start:
{
uint8_t v___x_3835_; 
v___x_3835_ = lean_usize_dec_lt(v_i_3833_, v_sz_3832_);
if (v___x_3835_ == 0)
{
return v_bs_3834_;
}
else
{
lean_object* v_v_3836_; lean_object* v_snd_3837_; lean_object* v___x_3838_; lean_object* v_bs_x27_3839_; size_t v___x_3840_; size_t v___x_3841_; lean_object* v___x_3842_; 
v_v_3836_ = lean_array_uget_borrowed(v_bs_3834_, v_i_3833_);
v_snd_3837_ = lean_ctor_get(v_v_3836_, 1);
lean_inc(v_snd_3837_);
v___x_3838_ = lean_unsigned_to_nat(0u);
v_bs_x27_3839_ = lean_array_uset(v_bs_3834_, v_i_3833_, v___x_3838_);
v___x_3840_ = ((size_t)1ULL);
v___x_3841_ = lean_usize_add(v_i_3833_, v___x_3840_);
v___x_3842_ = lean_array_uset(v_bs_x27_3839_, v_i_3833_, v_snd_3837_);
v_i_3833_ = v___x_3841_;
v_bs_3834_ = v___x_3842_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0___boxed(lean_object* v_sz_3844_, lean_object* v_i_3845_, lean_object* v_bs_3846_){
_start:
{
size_t v_sz_boxed_3847_; size_t v_i_boxed_3848_; lean_object* v_res_3849_; 
v_sz_boxed_3847_ = lean_unbox_usize(v_sz_3844_);
lean_dec(v_sz_3844_);
v_i_boxed_3848_ = lean_unbox_usize(v_i_3845_);
lean_dec(v_i_3845_);
v_res_3849_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(v_sz_boxed_3847_, v_i_boxed_3848_, v_bs_3846_);
return v_res_3849_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(lean_object* v_lctx_3850_, size_t v_sz_3851_, size_t v_i_3852_, lean_object* v_bs_3853_){
_start:
{
uint8_t v___x_3854_; 
v___x_3854_ = lean_usize_dec_lt(v_i_3852_, v_sz_3851_);
if (v___x_3854_ == 0)
{
return v_bs_3853_;
}
else
{
lean_object* v_fvarIdToDecl_3855_; lean_object* v_v_3856_; lean_object* v___x_3857_; lean_object* v_bs_x27_3858_; lean_object* v___y_3860_; lean_object* v___x_3865_; 
v_fvarIdToDecl_3855_ = lean_ctor_get(v_lctx_3850_, 0);
v_v_3856_ = lean_array_uget(v_bs_3853_, v_i_3852_);
v___x_3857_ = lean_unsigned_to_nat(0u);
v_bs_x27_3858_ = lean_array_uset(v_bs_3853_, v_i_3852_, v___x_3857_);
v___x_3865_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_3855_, v_v_3856_);
if (!lean_is_scalar(v___x_3865_))
{
lean_object* v_val_3867_; lean_object* v_index_3868_; lean_object* v___x_3869_; 
v_val_3867_ = lean_ctor_get(v___x_3865_, 0);
lean_inc(v_val_3867_);
lean_dec_ref_known(v___x_3865_, 1);
v_index_3868_ = lean_ctor_get(v_val_3867_, 0);
lean_inc(v_index_3868_);
lean_dec(v_val_3867_);
v___x_3869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3869_, 0, v_index_3868_);
lean_ctor_set(v___x_3869_, 1, v_v_3856_);
v___y_3860_ = v___x_3869_;
goto v___jp_3859_;
}
else
{
lean_object* v___x_3866_; 
v___x_3866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3866_, 0, v___x_3857_);
lean_ctor_set(v___x_3866_, 1, v_v_3856_);
v___y_3860_ = v___x_3866_;
goto v___jp_3859_;
}
v___jp_3859_:
{
size_t v___x_3861_; size_t v___x_3862_; lean_object* v___x_3863_; 
v___x_3861_ = ((size_t)1ULL);
v___x_3862_ = lean_usize_add(v_i_3852_, v___x_3861_);
v___x_3863_ = lean_array_uset(v_bs_x27_3858_, v_i_3852_, v___y_3860_);
v_i_3852_ = v___x_3862_;
v_bs_3853_ = v___x_3863_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1___boxed(lean_object* v_lctx_3870_, lean_object* v_sz_3871_, lean_object* v_i_3872_, lean_object* v_bs_3873_){
_start:
{
size_t v_sz_boxed_3874_; size_t v_i_boxed_3875_; lean_object* v_res_3876_; 
v_sz_boxed_3874_ = lean_unbox_usize(v_sz_3871_);
lean_dec(v_sz_3871_);
v_i_boxed_3875_ = lean_unbox_usize(v_i_3872_);
lean_dec(v_i_3872_);
v_res_3876_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(v_lctx_3870_, v_sz_boxed_3874_, v_i_boxed_3875_, v_bs_3873_);
lean_dec_ref(v_lctx_3870_);
return v_res_3876_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(lean_object* v_hi_3877_, lean_object* v_pivot_3878_, lean_object* v_as_3879_, lean_object* v_i_3880_, lean_object* v_k_3881_){
_start:
{
uint8_t v___x_3882_; 
v___x_3882_ = lean_nat_dec_lt(v_k_3881_, v_hi_3877_);
if (v___x_3882_ == 0)
{
lean_object* v___x_3883_; lean_object* v___x_3884_; 
lean_dec(v_k_3881_);
v___x_3883_ = lean_array_fswap(v_as_3879_, v_i_3880_, v_hi_3877_);
v___x_3884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3884_, 0, v_i_3880_);
lean_ctor_set(v___x_3884_, 1, v___x_3883_);
return v___x_3884_;
}
else
{
lean_object* v___x_3885_; lean_object* v_fst_3886_; lean_object* v_fst_3887_; uint8_t v___x_3888_; 
v___x_3885_ = lean_array_fget_borrowed(v_as_3879_, v_k_3881_);
v_fst_3886_ = lean_ctor_get(v___x_3885_, 0);
v_fst_3887_ = lean_ctor_get(v_pivot_3878_, 0);
v___x_3888_ = lean_nat_dec_lt(v_fst_3886_, v_fst_3887_);
if (v___x_3888_ == 0)
{
lean_object* v___x_3889_; lean_object* v___x_3890_; 
v___x_3889_ = lean_unsigned_to_nat(1u);
v___x_3890_ = lean_nat_add(v_k_3881_, v___x_3889_);
lean_dec(v_k_3881_);
v_k_3881_ = v___x_3890_;
goto _start;
}
else
{
lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; 
v___x_3892_ = lean_array_fswap(v_as_3879_, v_i_3880_, v_k_3881_);
v___x_3893_ = lean_unsigned_to_nat(1u);
v___x_3894_ = lean_nat_add(v_i_3880_, v___x_3893_);
lean_dec(v_i_3880_);
v___x_3895_ = lean_nat_add(v_k_3881_, v___x_3893_);
lean_dec(v_k_3881_);
v_as_3879_ = v___x_3892_;
v_i_3880_ = v___x_3894_;
v_k_3881_ = v___x_3895_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg___boxed(lean_object* v_hi_3897_, lean_object* v_pivot_3898_, lean_object* v_as_3899_, lean_object* v_i_3900_, lean_object* v_k_3901_){
_start:
{
lean_object* v_res_3902_; 
v_res_3902_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(v_hi_3897_, v_pivot_3898_, v_as_3899_, v_i_3900_, v_k_3901_);
lean_dec_ref(v_pivot_3898_);
lean_dec(v_hi_3897_);
return v_res_3902_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(lean_object* v_h_3903_, lean_object* v_i_3904_){
_start:
{
lean_object* v_fst_3905_; lean_object* v_fst_3906_; uint8_t v___x_3907_; 
v_fst_3905_ = lean_ctor_get(v_h_3903_, 0);
v_fst_3906_ = lean_ctor_get(v_i_3904_, 0);
v___x_3907_ = lean_nat_dec_lt(v_fst_3905_, v_fst_3906_);
return v___x_3907_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0___boxed(lean_object* v_h_3908_, lean_object* v_i_3909_){
_start:
{
uint8_t v_res_3910_; lean_object* v_r_3911_; 
v_res_3910_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v_h_3908_, v_i_3909_);
lean_dec_ref(v_i_3909_);
lean_dec_ref(v_h_3908_);
v_r_3911_ = lean_box(v_res_3910_);
return v_r_3911_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(lean_object* v_n_3912_, lean_object* v_as_3913_, lean_object* v_lo_3914_, lean_object* v_hi_3915_){
_start:
{
lean_object* v___y_3917_; uint8_t v___x_3927_; 
v___x_3927_ = lean_nat_dec_lt(v_lo_3914_, v_hi_3915_);
if (v___x_3927_ == 0)
{
lean_dec(v_lo_3914_);
return v_as_3913_;
}
else
{
lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v_mid_3930_; lean_object* v___y_3932_; lean_object* v___y_3938_; lean_object* v___x_3943_; lean_object* v___x_3944_; uint8_t v___x_3945_; 
v___x_3928_ = lean_nat_add(v_lo_3914_, v_hi_3915_);
v___x_3929_ = lean_unsigned_to_nat(1u);
v_mid_3930_ = lean_nat_shiftr(v___x_3928_, v___x_3929_);
lean_dec(v___x_3928_);
v___x_3943_ = lean_array_fget_borrowed(v_as_3913_, v_mid_3930_);
v___x_3944_ = lean_array_fget_borrowed(v_as_3913_, v_lo_3914_);
v___x_3945_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v___x_3943_, v___x_3944_);
if (v___x_3945_ == 0)
{
v___y_3938_ = v_as_3913_;
goto v___jp_3937_;
}
else
{
lean_object* v___x_3946_; 
v___x_3946_ = lean_array_fswap(v_as_3913_, v_lo_3914_, v_mid_3930_);
v___y_3938_ = v___x_3946_;
goto v___jp_3937_;
}
v___jp_3931_:
{
lean_object* v___x_3933_; lean_object* v___x_3934_; uint8_t v___x_3935_; 
v___x_3933_ = lean_array_fget_borrowed(v___y_3932_, v_mid_3930_);
v___x_3934_ = lean_array_fget_borrowed(v___y_3932_, v_hi_3915_);
v___x_3935_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v___x_3933_, v___x_3934_);
if (v___x_3935_ == 0)
{
lean_dec(v_mid_3930_);
v___y_3917_ = v___y_3932_;
goto v___jp_3916_;
}
else
{
lean_object* v___x_3936_; 
v___x_3936_ = lean_array_fswap(v___y_3932_, v_mid_3930_, v_hi_3915_);
lean_dec(v_mid_3930_);
v___y_3917_ = v___x_3936_;
goto v___jp_3916_;
}
}
v___jp_3937_:
{
lean_object* v___x_3939_; lean_object* v___x_3940_; uint8_t v___x_3941_; 
v___x_3939_ = lean_array_fget_borrowed(v___y_3938_, v_hi_3915_);
v___x_3940_ = lean_array_fget_borrowed(v___y_3938_, v_lo_3914_);
v___x_3941_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v___x_3939_, v___x_3940_);
if (v___x_3941_ == 0)
{
v___y_3932_ = v___y_3938_;
goto v___jp_3931_;
}
else
{
lean_object* v___x_3942_; 
v___x_3942_ = lean_array_fswap(v___y_3938_, v_lo_3914_, v_hi_3915_);
v___y_3932_ = v___x_3942_;
goto v___jp_3931_;
}
}
}
v___jp_3916_:
{
lean_object* v_pivot_3918_; lean_object* v___x_3919_; lean_object* v_fst_3920_; lean_object* v_snd_3921_; uint8_t v___x_3922_; 
v_pivot_3918_ = lean_array_fget(v___y_3917_, v_hi_3915_);
lean_inc_n(v_lo_3914_, 2);
v___x_3919_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(v_hi_3915_, v_pivot_3918_, v___y_3917_, v_lo_3914_, v_lo_3914_);
lean_dec(v_pivot_3918_);
v_fst_3920_ = lean_ctor_get(v___x_3919_, 0);
lean_inc(v_fst_3920_);
v_snd_3921_ = lean_ctor_get(v___x_3919_, 1);
lean_inc(v_snd_3921_);
lean_dec_ref(v___x_3919_);
v___x_3922_ = lean_nat_dec_le(v_hi_3915_, v_fst_3920_);
if (v___x_3922_ == 0)
{
lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; 
v___x_3923_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_n_3912_, v_snd_3921_, v_lo_3914_, v_fst_3920_);
v___x_3924_ = lean_unsigned_to_nat(1u);
v___x_3925_ = lean_nat_add(v_fst_3920_, v___x_3924_);
lean_dec(v_fst_3920_);
v_as_3913_ = v___x_3923_;
v_lo_3914_ = v___x_3925_;
goto _start;
}
else
{
lean_dec(v_fst_3920_);
lean_dec(v_lo_3914_);
return v_snd_3921_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___boxed(lean_object* v_n_3947_, lean_object* v_as_3948_, lean_object* v_lo_3949_, lean_object* v_hi_3950_){
_start:
{
lean_object* v_res_3951_; 
v_res_3951_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_n_3947_, v_as_3948_, v_lo_3949_, v_hi_3950_);
lean_dec(v_hi_3950_);
lean_dec(v_n_3947_);
return v_res_3951_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder(lean_object* v_lctx_3952_, lean_object* v_hyps_3953_){
_start:
{
lean_object* v___y_3955_; size_t v_sz_3959_; size_t v___x_3960_; lean_object* v_hyps_3961_; lean_object* v___x_3962_; lean_object* v___y_3964_; lean_object* v___y_3965_; lean_object* v___x_3967_; uint8_t v___x_3968_; 
v_sz_3959_ = lean_array_size(v_hyps_3953_);
v___x_3960_ = ((size_t)0ULL);
v_hyps_3961_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(v_lctx_3952_, v_sz_3959_, v___x_3960_, v_hyps_3953_);
v___x_3962_ = lean_array_get_size(v_hyps_3961_);
v___x_3967_ = lean_unsigned_to_nat(0u);
v___x_3968_ = lean_nat_dec_eq(v___x_3962_, v___x_3967_);
if (v___x_3968_ == 0)
{
lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___y_3972_; uint8_t v___x_3974_; 
v___x_3969_ = lean_unsigned_to_nat(1u);
v___x_3970_ = lean_nat_sub(v___x_3962_, v___x_3969_);
v___x_3974_ = lean_nat_dec_le(v___x_3967_, v___x_3970_);
if (v___x_3974_ == 0)
{
lean_inc(v___x_3970_);
v___y_3972_ = v___x_3970_;
goto v___jp_3971_;
}
else
{
v___y_3972_ = v___x_3967_;
goto v___jp_3971_;
}
v___jp_3971_:
{
uint8_t v___x_3973_; 
v___x_3973_ = lean_nat_dec_le(v___y_3972_, v___x_3970_);
if (v___x_3973_ == 0)
{
lean_dec(v___x_3970_);
lean_inc(v___y_3972_);
v___y_3964_ = v___y_3972_;
v___y_3965_ = v___y_3972_;
goto v___jp_3963_;
}
else
{
v___y_3964_ = v___y_3972_;
v___y_3965_ = v___x_3970_;
goto v___jp_3963_;
}
}
}
else
{
v___y_3955_ = v_hyps_3961_;
goto v___jp_3954_;
}
v___jp_3954_:
{
size_t v_sz_3956_; size_t v___x_3957_; lean_object* v___x_3958_; 
v_sz_3956_ = lean_array_size(v___y_3955_);
v___x_3957_ = ((size_t)0ULL);
v___x_3958_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(v_sz_3956_, v___x_3957_, v___y_3955_);
return v___x_3958_;
}
v___jp_3963_:
{
lean_object* v___x_3966_; 
v___x_3966_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v___x_3962_, v_hyps_3961_, v___y_3964_, v___y_3965_);
lean_dec(v___y_3965_);
v___y_3955_ = v___x_3966_;
goto v___jp_3954_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___boxed(lean_object* v_lctx_3975_, lean_object* v_hyps_3976_){
_start:
{
lean_object* v_res_3977_; 
v_res_3977_ = l_Lean_LocalContext_sortFVarsByContextOrder(v_lctx_3975_, v_hyps_3976_);
lean_dec_ref(v_lctx_3975_);
return v_res_3977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(lean_object* v_n_3978_, lean_object* v_as_3979_, lean_object* v_lo_3980_, lean_object* v_hi_3981_, lean_object* v_w_3982_, lean_object* v_hlo_3983_, lean_object* v_hhi_3984_){
_start:
{
lean_object* v___x_3985_; 
v___x_3985_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_n_3978_, v_as_3979_, v_lo_3980_, v_hi_3981_);
return v___x_3985_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___boxed(lean_object* v_n_3986_, lean_object* v_as_3987_, lean_object* v_lo_3988_, lean_object* v_hi_3989_, lean_object* v_w_3990_, lean_object* v_hlo_3991_, lean_object* v_hhi_3992_){
_start:
{
lean_object* v_res_3993_; 
v_res_3993_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(v_n_3986_, v_as_3987_, v_lo_3988_, v_hi_3989_, v_w_3990_, v_hlo_3991_, v_hhi_3992_);
lean_dec(v_hi_3989_);
lean_dec(v_n_3986_);
return v_res_3993_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2(lean_object* v_n_3994_, lean_object* v_lo_3995_, lean_object* v_hi_3996_, lean_object* v_hhi_3997_, lean_object* v_pivot_3998_, lean_object* v_as_3999_, lean_object* v_i_4000_, lean_object* v_k_4001_, lean_object* v_ilo_4002_, lean_object* v_ik_4003_, lean_object* v_w_4004_){
_start:
{
lean_object* v___x_4005_; 
v___x_4005_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(v_hi_3996_, v_pivot_3998_, v_as_3999_, v_i_4000_, v_k_4001_);
return v___x_4005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___boxed(lean_object* v_n_4006_, lean_object* v_lo_4007_, lean_object* v_hi_4008_, lean_object* v_hhi_4009_, lean_object* v_pivot_4010_, lean_object* v_as_4011_, lean_object* v_i_4012_, lean_object* v_k_4013_, lean_object* v_ilo_4014_, lean_object* v_ik_4015_, lean_object* v_w_4016_){
_start:
{
lean_object* v_res_4017_; 
v_res_4017_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2(v_n_4006_, v_lo_4007_, v_hi_4008_, v_hhi_4009_, v_pivot_4010_, v_as_4011_, v_i_4012_, v_k_4013_, v_ilo_4014_, v_ik_4015_, v_w_4016_);
lean_dec_ref(v_pivot_4010_);
lean_dec(v_hi_4008_);
lean_dec(v_lo_4007_);
lean_dec(v_n_4006_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(lean_object* v_fvarId_4485_, lean_object* v_e_4486_, size_t v_sz_4487_, size_t v_i_4488_, lean_object* v_bs_4489_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3___boxed(lean_object* v_fvarId_4509_, lean_object* v_e_4510_, lean_object* v_sz_4511_, lean_object* v_i_4512_, lean_object* v_bs_4513_){
_start:
{
size_t v_sz_boxed_4514_; size_t v_i_boxed_4515_; lean_object* v_res_4516_; 
v_sz_boxed_4514_ = lean_unbox_usize(v_sz_4511_);
lean_dec(v_sz_4511_);
v_i_boxed_4515_ = lean_unbox_usize(v_i_4512_);
lean_dec(v_i_4512_);
v_res_4516_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(v_fvarId_4509_, v_e_4510_, v_sz_boxed_4514_, v_i_boxed_4515_, v_bs_4513_);
lean_dec_ref(v_e_4510_);
return v_res_4516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4(lean_object* v_fvarId_4517_, lean_object* v_e_4518_, size_t v_sz_4519_, size_t v_i_4520_, lean_object* v_bs_4521_){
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
v___x_4526_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4517_, v_e_4518_, v_v_4523_);
v___x_4527_ = ((size_t)1ULL);
v___x_4528_ = lean_usize_add(v_i_4520_, v___x_4527_);
v___x_4529_ = lean_array_uset(v_bs_x27_4525_, v_i_4520_, v___x_4526_);
v_i_4520_ = v___x_4528_;
v_bs_4521_ = v___x_4529_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(lean_object* v_fvarId_4531_, lean_object* v_e_4532_, lean_object* v_x_4533_){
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
v___x_4540_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4(v_fvarId_4531_, v_e_4532_, v_sz_4538_, v___x_4539_, v_cs_4534_);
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
v___x_4551_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(v_fvarId_4531_, v_e_4532_, v_sz_4549_, v___x_4550_, v_vs_4545_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2___boxed(lean_object* v_fvarId_4556_, lean_object* v_e_4557_, lean_object* v_x_4558_){
_start:
{
lean_object* v_res_4559_; 
v_res_4559_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4556_, v_e_4557_, v_x_4558_);
lean_dec_ref(v_e_4557_);
return v_res_4559_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4___boxed(lean_object* v_fvarId_4560_, lean_object* v_e_4561_, lean_object* v_sz_4562_, lean_object* v_i_4563_, lean_object* v_bs_4564_){
_start:
{
size_t v_sz_boxed_4565_; size_t v_i_boxed_4566_; lean_object* v_res_4567_; 
v_sz_boxed_4565_ = lean_unbox_usize(v_sz_4562_);
lean_dec(v_sz_4562_);
v_i_boxed_4566_ = lean_unbox_usize(v_i_4563_);
lean_dec(v_i_4563_);
v_res_4567_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4(v_fvarId_4560_, v_e_4561_, v_sz_boxed_4565_, v_i_boxed_4566_, v_bs_4564_);
lean_dec_ref(v_e_4561_);
return v_res_4567_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1(lean_object* v_fvarId_4568_, lean_object* v_e_4569_, lean_object* v_t_4570_){
_start:
{
lean_object* v_root_4571_; lean_object* v_tail_4572_; lean_object* v_size_4573_; size_t v_shift_4574_; lean_object* v_tailOff_4575_; lean_object* v___x_4577_; uint8_t v_isShared_4578_; uint8_t v_isSharedCheck_4586_; 
v_root_4571_ = lean_ctor_get(v_t_4570_, 0);
v_tail_4572_ = lean_ctor_get(v_t_4570_, 1);
v_size_4573_ = lean_ctor_get(v_t_4570_, 2);
v_shift_4574_ = lean_ctor_get_usize(v_t_4570_, 4);
v_tailOff_4575_ = lean_ctor_get(v_t_4570_, 3);
v_isSharedCheck_4586_ = !lean_is_exclusive(v_t_4570_);
if (v_isSharedCheck_4586_ == 0)
{
v___x_4577_ = v_t_4570_;
v_isShared_4578_ = v_isSharedCheck_4586_;
goto v_resetjp_4576_;
}
else
{
lean_inc(v_tailOff_4575_);
lean_inc(v_size_4573_);
lean_inc(v_tail_4572_);
lean_inc(v_root_4571_);
lean_dec(v_t_4570_);
v___x_4577_ = lean_box(0);
v_isShared_4578_ = v_isSharedCheck_4586_;
goto v_resetjp_4576_;
}
v_resetjp_4576_:
{
lean_object* v___x_4579_; size_t v_sz_4580_; size_t v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4584_; 
lean_inc(v_fvarId_4568_);
v___x_4579_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4568_, v_e_4569_, v_root_4571_);
v_sz_4580_ = lean_array_size(v_tail_4572_);
v___x_4581_ = ((size_t)0ULL);
v___x_4582_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(v_fvarId_4568_, v_e_4569_, v_sz_4580_, v___x_4581_, v_tail_4572_);
if (v_isShared_4578_ == 0)
{
lean_ctor_set(v___x_4577_, 1, v___x_4582_);
lean_ctor_set(v___x_4577_, 0, v___x_4579_);
v___x_4584_ = v___x_4577_;
goto v_reusejp_4583_;
}
else
{
lean_object* v_reuseFailAlloc_4585_; 
v_reuseFailAlloc_4585_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_4585_, 0, v___x_4579_);
lean_ctor_set(v_reuseFailAlloc_4585_, 1, v___x_4582_);
lean_ctor_set(v_reuseFailAlloc_4585_, 2, v_size_4573_);
lean_ctor_set(v_reuseFailAlloc_4585_, 3, v_tailOff_4575_);
lean_ctor_set_usize(v_reuseFailAlloc_4585_, 4, v_shift_4574_);
v___x_4584_ = v_reuseFailAlloc_4585_;
goto v_reusejp_4583_;
}
v_reusejp_4583_:
{
return v___x_4584_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1___boxed(lean_object* v_fvarId_4587_, lean_object* v_e_4588_, lean_object* v_t_4589_){
_start:
{
lean_object* v_res_4590_; 
v_res_4590_ = l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1(v_fvarId_4587_, v_e_4588_, v_t_4589_);
lean_dec_ref(v_e_4588_);
return v_res_4590_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0(lean_object* v_f_4591_, lean_object* v_x_4592_){
_start:
{
lean_object* v___x_4593_; 
v___x_4593_ = lean_apply_1(v_f_4591_, v_x_4592_);
return v___x_4593_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(lean_object* v_f_4594_, lean_object* v_as_4595_, lean_object* v_i_4596_, lean_object* v_acc_4597_){
_start:
{
lean_object* v___x_4598_; uint8_t v___x_4599_; 
v___x_4598_ = lean_array_get_size(v_as_4595_);
v___x_4599_ = lean_nat_dec_eq(v_i_4596_, v___x_4598_);
if (v___x_4599_ == 0)
{
lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; 
v___x_4600_ = lean_array_fget_borrowed(v_as_4595_, v_i_4596_);
lean_inc(v_f_4594_);
lean_inc(v___x_4600_);
v___x_4601_ = lean_apply_1(v_f_4594_, v___x_4600_);
v___x_4602_ = lean_unsigned_to_nat(1u);
v___x_4603_ = lean_nat_add(v_i_4596_, v___x_4602_);
lean_dec(v_i_4596_);
v___x_4604_ = lean_array_push(v_acc_4597_, v___x_4601_);
v_i_4596_ = v___x_4603_;
v_acc_4597_ = v___x_4604_;
goto _start;
}
else
{
lean_dec(v_i_4596_);
lean_dec(v_f_4594_);
return v_acc_4597_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg___boxed(lean_object* v_f_4606_, lean_object* v_as_4607_, lean_object* v_i_4608_, lean_object* v_acc_4609_){
_start:
{
lean_object* v_res_4610_; 
v_res_4610_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(v_f_4606_, v_as_4607_, v_i_4608_, v_acc_4609_);
lean_dec_ref(v_as_4607_);
return v_res_4610_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_f_4611_, lean_object* v_as_4612_){
_start:
{
lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; 
v___x_4613_ = lean_unsigned_to_nat(0u);
v___x_4614_ = lean_array_get_size(v_as_4612_);
v___x_4615_ = lean_mk_empty_array_with_capacity(v___x_4614_);
v___x_4616_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(v_f_4611_, v_as_4612_, v___x_4613_, v___x_4615_);
return v___x_4616_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_f_4617_, lean_object* v_as_4618_){
_start:
{
lean_object* v_res_4619_; 
v_res_4619_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4617_, v_as_4618_);
lean_dec_ref(v_as_4618_);
return v_res_4619_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_4620_, size_t v_sz_4621_, size_t v_i_4622_, lean_object* v_bs_4623_){
_start:
{
uint8_t v___x_4624_; 
v___x_4624_ = lean_usize_dec_lt(v_i_4622_, v_sz_4621_);
if (v___x_4624_ == 0)
{
lean_dec(v_f_4620_);
return v_bs_4623_;
}
else
{
lean_object* v_v_4625_; lean_object* v___x_4626_; lean_object* v_bs_x27_4627_; lean_object* v___y_4629_; 
v_v_4625_ = lean_array_uget(v_bs_4623_, v_i_4622_);
v___x_4626_ = lean_unsigned_to_nat(0u);
v_bs_x27_4627_ = lean_array_uset(v_bs_4623_, v_i_4622_, v___x_4626_);
switch(lean_obj_tag(v_v_4625_))
{
case 0:
{
lean_object* v_key_4634_; lean_object* v_val_4635_; lean_object* v___x_4637_; uint8_t v_isShared_4638_; uint8_t v_isSharedCheck_4643_; 
v_key_4634_ = lean_ctor_get(v_v_4625_, 0);
v_val_4635_ = lean_ctor_get(v_v_4625_, 1);
v_isSharedCheck_4643_ = !lean_is_exclusive(v_v_4625_);
if (v_isSharedCheck_4643_ == 0)
{
v___x_4637_ = v_v_4625_;
v_isShared_4638_ = v_isSharedCheck_4643_;
goto v_resetjp_4636_;
}
else
{
lean_inc(v_val_4635_);
lean_inc(v_key_4634_);
lean_dec(v_v_4625_);
v___x_4637_ = lean_box(0);
v_isShared_4638_ = v_isSharedCheck_4643_;
goto v_resetjp_4636_;
}
v_resetjp_4636_:
{
lean_object* v___x_4639_; lean_object* v___x_4641_; 
lean_inc(v_f_4620_);
v___x_4639_ = lean_apply_1(v_f_4620_, v_val_4635_);
if (v_isShared_4638_ == 0)
{
lean_ctor_set(v___x_4637_, 1, v___x_4639_);
v___x_4641_ = v___x_4637_;
goto v_reusejp_4640_;
}
else
{
lean_object* v_reuseFailAlloc_4642_; 
v_reuseFailAlloc_4642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4642_, 0, v_key_4634_);
lean_ctor_set(v_reuseFailAlloc_4642_, 1, v___x_4639_);
v___x_4641_ = v_reuseFailAlloc_4642_;
goto v_reusejp_4640_;
}
v_reusejp_4640_:
{
v___y_4629_ = v___x_4641_;
goto v___jp_4628_;
}
}
}
case 1:
{
lean_object* v_node_4644_; lean_object* v___x_4646_; uint8_t v_isShared_4647_; uint8_t v_isSharedCheck_4652_; 
v_node_4644_ = lean_ctor_get(v_v_4625_, 0);
v_isSharedCheck_4652_ = !lean_is_exclusive(v_v_4625_);
if (v_isSharedCheck_4652_ == 0)
{
v___x_4646_ = v_v_4625_;
v_isShared_4647_ = v_isSharedCheck_4652_;
goto v_resetjp_4645_;
}
else
{
lean_inc(v_node_4644_);
lean_dec(v_v_4625_);
v___x_4646_ = lean_box(0);
v_isShared_4647_ = v_isSharedCheck_4652_;
goto v_resetjp_4645_;
}
v_resetjp_4645_:
{
lean_object* v___x_4648_; lean_object* v___x_4650_; 
lean_inc(v_f_4620_);
v___x_4648_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4620_, v_node_4644_);
if (v_isShared_4647_ == 0)
{
lean_ctor_set(v___x_4646_, 0, v___x_4648_);
v___x_4650_ = v___x_4646_;
goto v_reusejp_4649_;
}
else
{
lean_object* v_reuseFailAlloc_4651_; 
v_reuseFailAlloc_4651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4651_, 0, v___x_4648_);
v___x_4650_ = v_reuseFailAlloc_4651_;
goto v_reusejp_4649_;
}
v_reusejp_4649_:
{
v___y_4629_ = v___x_4650_;
goto v___jp_4628_;
}
}
}
default: 
{
lean_object* v___x_4653_; 
v___x_4653_ = lean_box(2);
v___y_4629_ = v___x_4653_;
goto v___jp_4628_;
}
}
v___jp_4628_:
{
size_t v___x_4630_; size_t v___x_4631_; lean_object* v___x_4632_; 
v___x_4630_ = ((size_t)1ULL);
v___x_4631_ = lean_usize_add(v_i_4622_, v___x_4630_);
v___x_4632_ = lean_array_uset(v_bs_x27_4627_, v_i_4622_, v___y_4629_);
v_i_4622_ = v___x_4631_;
v_bs_4623_ = v___x_4632_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(lean_object* v_f_4654_, lean_object* v_n_4655_){
_start:
{
if (lean_ptr_tag(v_n_4655_) == 0)
{
lean_object* v_es_4656_; lean_object* v___x_4658_; uint8_t v_isShared_4659_; uint8_t v_isSharedCheck_4666_; 
v_es_4656_ = lean_ctor_get(v_n_4655_, 0);
v_isSharedCheck_4666_ = !lean_is_exclusive(v_n_4655_);
if (v_isSharedCheck_4666_ == 0)
{
v___x_4658_ = v_n_4655_;
v_isShared_4659_ = v_isSharedCheck_4666_;
goto v_resetjp_4657_;
}
else
{
lean_inc(v_es_4656_);
lean_dec(v_n_4655_);
v___x_4658_ = lean_box(0);
v_isShared_4659_ = v_isSharedCheck_4666_;
goto v_resetjp_4657_;
}
v_resetjp_4657_:
{
size_t v_sz_4660_; size_t v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4664_; 
v_sz_4660_ = lean_array_size(v_es_4656_);
v___x_4661_ = ((size_t)0ULL);
v___x_4662_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(v_f_4654_, v_sz_4660_, v___x_4661_, v_es_4656_);
if (v_isShared_4659_ == 0)
{
lean_ctor_set(v___x_4658_, 0, v___x_4662_);
v___x_4664_ = v___x_4658_;
goto v_reusejp_4663_;
}
else
{
lean_object* v_reuseFailAlloc_4665_; 
v_reuseFailAlloc_4665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4665_, 0, v___x_4662_);
v___x_4664_ = v_reuseFailAlloc_4665_;
goto v_reusejp_4663_;
}
v_reusejp_4663_:
{
return v___x_4664_;
}
}
}
else
{
lean_object* v_ks_4667_; lean_object* v_vs_4668_; lean_object* v___x_4670_; uint8_t v_isShared_4671_; uint8_t v_isSharedCheck_4676_; 
v_ks_4667_ = lean_ctor_get(v_n_4655_, 0);
v_vs_4668_ = lean_ctor_get(v_n_4655_, 1);
v_isSharedCheck_4676_ = !lean_is_exclusive(v_n_4655_);
if (v_isSharedCheck_4676_ == 0)
{
v___x_4670_ = v_n_4655_;
v_isShared_4671_ = v_isSharedCheck_4676_;
goto v_resetjp_4669_;
}
else
{
lean_inc(v_vs_4668_);
lean_inc(v_ks_4667_);
lean_dec(v_n_4655_);
v___x_4670_ = lean_box(0);
v_isShared_4671_ = v_isSharedCheck_4676_;
goto v_resetjp_4669_;
}
v_resetjp_4669_:
{
lean_object* v_val_4672_; lean_object* v___x_4674_; 
v_val_4672_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4654_, v_vs_4668_);
lean_dec_ref(v_vs_4668_);
if (v_isShared_4671_ == 0)
{
lean_ctor_set(v___x_4670_, 1, v_val_4672_);
v___x_4674_ = v___x_4670_;
goto v_reusejp_4673_;
}
else
{
lean_object* v_reuseFailAlloc_4675_; 
v_reuseFailAlloc_4675_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4675_, 0, v_ks_4667_);
lean_ctor_set(v_reuseFailAlloc_4675_, 1, v_val_4672_);
v___x_4674_ = v_reuseFailAlloc_4675_;
goto v_reusejp_4673_;
}
v_reusejp_4673_:
{
return v___x_4674_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_4677_, lean_object* v_sz_4678_, lean_object* v_i_4679_, lean_object* v_bs_4680_){
_start:
{
size_t v_sz_boxed_4681_; size_t v_i_boxed_4682_; lean_object* v_res_4683_; 
v_sz_boxed_4681_ = lean_unbox_usize(v_sz_4678_);
lean_dec(v_sz_4678_);
v_i_boxed_4682_ = lean_unbox_usize(v_i_4679_);
lean_dec(v_i_4679_);
v_res_4683_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(v_f_4677_, v_sz_boxed_4681_, v_i_boxed_4682_, v_bs_4680_);
return v_res_4683_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(lean_object* v_pm_4684_, lean_object* v_f_4685_){
_start:
{
lean_object* v___f_4686_; lean_object* v___x_4687_; 
v___f_4686_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4686_, 0, v_f_4685_);
v___x_4687_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v___f_4686_, v_pm_4684_);
return v___x_4687_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId(lean_object* v_fvarId_4688_, lean_object* v_e_4689_, lean_object* v_lctx_4690_){
_start:
{
lean_object* v_lctx_4691_; lean_object* v_fvarIdToDecl_4692_; lean_object* v_decls_4693_; lean_object* v_auxDeclToFullName_4694_; lean_object* v___x_4696_; uint8_t v_isShared_4697_; uint8_t v_isSharedCheck_4704_; 
v_lctx_4691_ = l_Lean_LocalContext_erase(v_lctx_4690_, v_fvarId_4688_);
v_fvarIdToDecl_4692_ = lean_ctor_get(v_lctx_4691_, 0);
v_decls_4693_ = lean_ctor_get(v_lctx_4691_, 1);
v_auxDeclToFullName_4694_ = lean_ctor_get(v_lctx_4691_, 2);
v_isSharedCheck_4704_ = !lean_is_exclusive(v_lctx_4691_);
if (v_isSharedCheck_4704_ == 0)
{
v___x_4696_ = v_lctx_4691_;
v_isShared_4697_ = v_isSharedCheck_4704_;
goto v_resetjp_4695_;
}
else
{
lean_inc(v_auxDeclToFullName_4694_);
lean_inc(v_decls_4693_);
lean_inc(v_fvarIdToDecl_4692_);
lean_dec(v_lctx_4691_);
v___x_4696_ = lean_box(0);
v_isShared_4697_ = v_isSharedCheck_4704_;
goto v_resetjp_4695_;
}
v_resetjp_4695_:
{
lean_object* v___f_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4702_; 
lean_inc_ref(v_e_4689_);
lean_inc(v_fvarId_4688_);
v___f_4698_ = lean_alloc_closure((void*)(l_Lean_LocalContext_replaceFVarId___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4698_, 0, v_fvarId_4688_);
lean_closure_set(v___f_4698_, 1, v_e_4689_);
v___x_4699_ = l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(v_fvarIdToDecl_4692_, v___f_4698_);
v___x_4700_ = l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1(v_fvarId_4688_, v_e_4689_, v_decls_4693_);
lean_dec_ref(v_e_4689_);
if (v_isShared_4697_ == 0)
{
lean_ctor_set(v___x_4696_, 1, v___x_4700_);
lean_ctor_set(v___x_4696_, 0, v___x_4699_);
v___x_4702_ = v___x_4696_;
goto v_reusejp_4701_;
}
else
{
lean_object* v_reuseFailAlloc_4703_; 
v_reuseFailAlloc_4703_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4703_, 0, v___x_4699_);
lean_ctor_set(v_reuseFailAlloc_4703_, 1, v___x_4700_);
lean_ctor_set(v_reuseFailAlloc_4703_, 2, v_auxDeclToFullName_4694_);
v___x_4702_ = v_reuseFailAlloc_4703_;
goto v_reusejp_4701_;
}
v_reusejp_4701_:
{
return v___x_4702_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0(lean_object* v_00_u03b2_4705_, lean_object* v_00_u03c3_4706_, lean_object* v_pm_4707_, lean_object* v_f_4708_){
_start:
{
lean_object* v___x_4709_; 
v___x_4709_ = l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(v_pm_4707_, v_f_4708_);
return v___x_4709_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0___redArg(lean_object* v_pm_4710_, lean_object* v_f_4711_){
_start:
{
lean_object* v___x_4712_; 
v___x_4712_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4711_, v_pm_4710_);
return v___x_4712_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0(lean_object* v_00_u03b2_4713_, lean_object* v_00_u03c3_4714_, lean_object* v_pm_4715_, lean_object* v_f_4716_){
_start:
{
lean_object* v___x_4717_; 
v___x_4717_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4716_, v_pm_4715_);
return v___x_4717_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4718_, lean_object* v_00_u03b2_4719_, lean_object* v_00_u03c3_4720_, lean_object* v_f_4721_, lean_object* v_n_4722_){
_start:
{
lean_object* v___x_4723_; 
v___x_4723_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4721_, v_n_4722_);
return v___x_4723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_4724_, lean_object* v_00_u03b2_4725_, lean_object* v_00_u03c3_4726_, lean_object* v_f_4727_, size_t v_sz_4728_, size_t v_i_4729_, lean_object* v_bs_4730_){
_start:
{
lean_object* v___x_4731_; 
v___x_4731_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(v_f_4727_, v_sz_4728_, v_i_4729_, v_bs_4730_);
return v___x_4731_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_4732_, lean_object* v_00_u03b2_4733_, lean_object* v_00_u03c3_4734_, lean_object* v_f_4735_, lean_object* v_sz_4736_, lean_object* v_i_4737_, lean_object* v_bs_4738_){
_start:
{
size_t v_sz_boxed_4739_; size_t v_i_boxed_4740_; lean_object* v_res_4741_; 
v_sz_boxed_4739_ = lean_unbox_usize(v_sz_4736_);
lean_dec(v_sz_4736_);
v_i_boxed_4740_ = lean_unbox_usize(v_i_4737_);
lean_dec(v_i_4737_);
v_res_4741_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_4732_, v_00_u03b2_4733_, v_00_u03c3_4734_, v_f_4735_, v_sz_boxed_4739_, v_i_boxed_4740_, v_bs_4738_);
return v_res_4741_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_4742_, lean_object* v_00_u03b2_4743_, lean_object* v_f_4744_, lean_object* v_as_4745_){
_start:
{
lean_object* v___x_4746_; 
v___x_4746_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4744_, v_as_4745_);
return v___x_4746_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_4747_, lean_object* v_00_u03b2_4748_, lean_object* v_f_4749_, lean_object* v_as_4750_){
_start:
{
lean_object* v_res_4751_; 
v_res_4751_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(v_00_u03b1_4747_, v_00_u03b2_4748_, v_f_4749_, v_as_4750_);
lean_dec_ref(v_as_4750_);
return v_res_4751_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7(lean_object* v_00_u03b1_4752_, lean_object* v_00_u03b2_4753_, lean_object* v_f_4754_, lean_object* v_as_4755_, lean_object* v_i_4756_, lean_object* v_acc_4757_, lean_object* v_hle_4758_){
_start:
{
lean_object* v___x_4759_; 
v___x_4759_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(v_f_4754_, v_as_4755_, v_i_4756_, v_acc_4757_);
return v___x_4759_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___boxed(lean_object* v_00_u03b1_4760_, lean_object* v_00_u03b2_4761_, lean_object* v_f_4762_, lean_object* v_as_4763_, lean_object* v_i_4764_, lean_object* v_acc_4765_, lean_object* v_hle_4766_){
_start:
{
lean_object* v_res_4767_; 
v_res_4767_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7(v_00_u03b1_4760_, v_00_u03b2_4761_, v_f_4762_, v_as_4763_, v_i_4764_, v_acc_4765_, v_hle_4766_);
lean_dec_ref(v_as_4763_);
return v_res_4767_;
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
