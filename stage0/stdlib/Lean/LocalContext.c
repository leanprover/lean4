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
if (lean_obj_tag(v_t_162_) == 0)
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
if (lean_obj_tag(v_x_255_) == 1)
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
if (lean_obj_tag(v_x_261_) == 0)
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
if (lean_obj_tag(v_x_267_) == 0)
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
if (lean_obj_tag(v_x_281_) == 0)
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
if (lean_obj_tag(v_x_322_) == 0)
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
if (lean_obj_tag(v_x_351_) == 0)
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
if (lean_obj_tag(v_x_357_) == 0)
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
if (lean_obj_tag(v_d_363_) == 0)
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
if (lean_obj_tag(v_d_375_) == 0)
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
if (lean_obj_tag(v_x_389_) == 1)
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
if (lean_obj_tag(v_x_421_) == 0)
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
if (lean_obj_tag(v_x_434_) == 0)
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
if (lean_obj_tag(v_x_444_) == 1)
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
if (lean_obj_tag(v_x_460_) == 1)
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
if (lean_obj_tag(v_x_479_) == 1)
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
if (lean_obj_tag(v_x_485_) == 0)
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
if (lean_obj_tag(v_x_525_) == 0)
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
if (lean_obj_tag(v_x_548_) == 0)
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
if (lean_obj_tag(v_x_558_) == 0)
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
if (lean_obj_tag(v_x_673_) == 0)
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
lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_722_; 
lean_inc_ref(v_es_678_);
v_isSharedCheck_722_ = !lean_is_exclusive(v_x_673_);
if (v_isSharedCheck_722_ == 0)
{
lean_object* v_unused_723_; 
v_unused_723_ = lean_ctor_get(v_x_673_, 0);
lean_dec(v_unused_723_);
v___x_685_ = v_x_673_;
v_isShared_686_ = v_isSharedCheck_722_;
goto v_resetjp_684_;
}
else
{
lean_dec(v_x_673_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_722_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v_v_687_; lean_object* v___x_688_; lean_object* v_xs_x27_689_; lean_object* v___y_691_; 
v_v_687_ = lean_array_fget(v_es_678_, v_j_681_);
v___x_688_ = lean_box(0);
v_xs_x27_689_ = lean_array_fset(v_es_678_, v_j_681_, v___x_688_);
switch(lean_obj_tag(v_v_687_))
{
case 0:
{
lean_object* v_key_696_; lean_object* v_val_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_707_; 
v_key_696_ = lean_ctor_get(v_v_687_, 0);
v_val_697_ = lean_ctor_get(v_v_687_, 1);
v_isSharedCheck_707_ = !lean_is_exclusive(v_v_687_);
if (v_isSharedCheck_707_ == 0)
{
v___x_699_ = v_v_687_;
v_isShared_700_ = v_isSharedCheck_707_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_val_697_);
lean_inc(v_key_696_);
lean_dec(v_v_687_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_707_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
uint8_t v___x_701_; 
v___x_701_ = l_Lean_instBEqFVarId_beq(v_x_676_, v_key_696_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; lean_object* v___x_703_; 
lean_del_object(v___x_699_);
v___x_702_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_696_, v_val_697_, v_x_676_, v_x_677_);
v___x_703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_703_, 0, v___x_702_);
v___y_691_ = v___x_703_;
goto v___jp_690_;
}
else
{
lean_object* v___x_705_; 
lean_dec(v_val_697_);
lean_dec(v_key_696_);
if (v_isShared_700_ == 0)
{
lean_ctor_set(v___x_699_, 1, v_x_677_);
lean_ctor_set(v___x_699_, 0, v_x_676_);
v___x_705_ = v___x_699_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v_x_676_);
lean_ctor_set(v_reuseFailAlloc_706_, 1, v_x_677_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
v___y_691_ = v___x_705_;
goto v___jp_690_;
}
}
}
}
case 1:
{
lean_object* v_node_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_720_; 
v_node_708_ = lean_ctor_get(v_v_687_, 0);
v_isSharedCheck_720_ = !lean_is_exclusive(v_v_687_);
if (v_isSharedCheck_720_ == 0)
{
v___x_710_ = v_v_687_;
v_isShared_711_ = v_isSharedCheck_720_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_node_708_);
lean_dec(v_v_687_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_720_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
size_t v___x_712_; size_t v___x_713_; size_t v___x_714_; size_t v___x_715_; lean_object* v___x_716_; lean_object* v___x_718_; 
v___x_712_ = ((size_t)5ULL);
v___x_713_ = lean_usize_shift_right(v_x_674_, v___x_712_);
v___x_714_ = ((size_t)1ULL);
v___x_715_ = lean_usize_add(v_x_675_, v___x_714_);
v___x_716_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_node_708_, v___x_713_, v___x_715_, v_x_676_, v_x_677_);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_716_);
v___x_718_ = v___x_710_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_716_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
v___y_691_ = v___x_718_;
goto v___jp_690_;
}
}
}
default: 
{
lean_object* v___x_721_; 
v___x_721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_721_, 0, v_x_676_);
lean_ctor_set(v___x_721_, 1, v_x_677_);
v___y_691_ = v___x_721_;
goto v___jp_690_;
}
}
v___jp_690_:
{
lean_object* v___x_692_; lean_object* v___x_694_; 
v___x_692_ = lean_array_fset(v_xs_x27_689_, v_j_681_, v___y_691_);
lean_dec(v_j_681_);
if (v_isShared_686_ == 0)
{
lean_ctor_set(v___x_685_, 0, v___x_692_);
v___x_694_ = v___x_685_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v___x_692_);
v___x_694_ = v_reuseFailAlloc_695_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
return v___x_694_;
}
}
}
}
}
else
{
lean_object* v_ks_724_; lean_object* v_vs_725_; lean_object* v___x_727_; uint8_t v_isShared_728_; uint8_t v_isSharedCheck_743_; 
v_ks_724_ = lean_ctor_get(v_x_673_, 0);
v_vs_725_ = lean_ctor_get(v_x_673_, 1);
v_isSharedCheck_743_ = !lean_is_exclusive(v_x_673_);
if (v_isSharedCheck_743_ == 0)
{
v___x_727_ = v_x_673_;
v_isShared_728_ = v_isSharedCheck_743_;
goto v_resetjp_726_;
}
else
{
lean_inc(v_vs_725_);
lean_inc(v_ks_724_);
lean_dec(v_x_673_);
v___x_727_ = lean_box(0);
v_isShared_728_ = v_isSharedCheck_743_;
goto v_resetjp_726_;
}
v_resetjp_726_:
{
lean_object* v___x_730_; 
if (v_isShared_728_ == 0)
{
v___x_730_ = v___x_727_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_ks_724_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_vs_725_);
v___x_730_ = v_reuseFailAlloc_742_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
lean_object* v_newNode_731_; size_t v___x_732_; uint8_t v___x_733_; 
v_newNode_731_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1___redArg(v___x_730_, v_x_676_, v_x_677_);
v___x_732_ = ((size_t)7ULL);
v___x_733_ = lean_usize_dec_le(v___x_732_, v_x_675_);
if (v___x_733_ == 0)
{
lean_object* v___x_734_; lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_734_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_731_);
v___x_735_ = lean_unsigned_to_nat(4u);
v___x_736_ = lean_nat_dec_lt(v___x_734_, v___x_735_);
lean_dec(v___x_734_);
if (v___x_736_ == 0)
{
lean_object* v_ks_737_; lean_object* v_vs_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; 
v_ks_737_ = lean_ctor_get(v_newNode_731_, 0);
lean_inc_ref(v_ks_737_);
v_vs_738_ = lean_ctor_get(v_newNode_731_, 1);
lean_inc_ref(v_vs_738_);
lean_dec_ref(v_newNode_731_);
v___x_739_ = lean_unsigned_to_nat(0u);
v___x_740_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0);
v___x_741_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(v_x_675_, v_ks_737_, v_vs_738_, v___x_739_, v___x_740_);
lean_dec_ref(v_vs_738_);
lean_dec_ref(v_ks_737_);
return v___x_741_;
}
else
{
return v_newNode_731_;
}
}
else
{
return v_newNode_731_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(size_t v_depth_744_, lean_object* v_keys_745_, lean_object* v_vals_746_, lean_object* v_i_747_, lean_object* v_entries_748_){
_start:
{
lean_object* v___x_749_; uint8_t v___x_750_; 
v___x_749_ = lean_array_get_size(v_keys_745_);
v___x_750_ = lean_nat_dec_lt(v_i_747_, v___x_749_);
if (v___x_750_ == 0)
{
lean_dec(v_i_747_);
return v_entries_748_;
}
else
{
lean_object* v_k_751_; lean_object* v_v_752_; uint64_t v___x_753_; size_t v_h_754_; size_t v___x_755_; lean_object* v___x_756_; size_t v___x_757_; size_t v___x_758_; size_t v___x_759_; size_t v_h_760_; lean_object* v___x_761_; lean_object* v___x_762_; 
v_k_751_ = lean_array_fget_borrowed(v_keys_745_, v_i_747_);
v_v_752_ = lean_array_fget_borrowed(v_vals_746_, v_i_747_);
v___x_753_ = l_Lean_instHashableFVarId_hash(v_k_751_);
v_h_754_ = lean_uint64_to_usize(v___x_753_);
v___x_755_ = ((size_t)5ULL);
v___x_756_ = lean_unsigned_to_nat(1u);
v___x_757_ = ((size_t)1ULL);
v___x_758_ = lean_usize_sub(v_depth_744_, v___x_757_);
v___x_759_ = lean_usize_mul(v___x_755_, v___x_758_);
v_h_760_ = lean_usize_shift_right(v_h_754_, v___x_759_);
v___x_761_ = lean_nat_add(v_i_747_, v___x_756_);
lean_dec(v_i_747_);
lean_inc(v_v_752_);
lean_inc(v_k_751_);
v___x_762_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_entries_748_, v_h_760_, v_depth_744_, v_k_751_, v_v_752_);
v_i_747_ = v___x_761_;
v_entries_748_ = v___x_762_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_764_, lean_object* v_keys_765_, lean_object* v_vals_766_, lean_object* v_i_767_, lean_object* v_entries_768_){
_start:
{
size_t v_depth_boxed_769_; lean_object* v_res_770_; 
v_depth_boxed_769_ = lean_unbox_usize(v_depth_764_);
lean_dec(v_depth_764_);
v_res_770_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(v_depth_boxed_769_, v_keys_765_, v_vals_766_, v_i_767_, v_entries_768_);
lean_dec_ref(v_vals_766_);
lean_dec_ref(v_keys_765_);
return v_res_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___boxed(lean_object* v_x_771_, lean_object* v_x_772_, lean_object* v_x_773_, lean_object* v_x_774_, lean_object* v_x_775_){
_start:
{
size_t v_x_365__boxed_776_; size_t v_x_366__boxed_777_; lean_object* v_res_778_; 
v_x_365__boxed_776_ = lean_unbox_usize(v_x_772_);
lean_dec(v_x_772_);
v_x_366__boxed_777_ = lean_unbox_usize(v_x_773_);
lean_dec(v_x_773_);
v_res_778_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_x_771_, v_x_365__boxed_776_, v_x_366__boxed_777_, v_x_774_, v_x_775_);
return v_res_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(lean_object* v_x_779_, lean_object* v_x_780_, lean_object* v_x_781_){
_start:
{
uint64_t v___x_782_; size_t v___x_783_; size_t v___x_784_; lean_object* v___x_785_; 
v___x_782_ = l_Lean_instHashableFVarId_hash(v_x_780_);
v___x_783_ = lean_uint64_to_usize(v___x_782_);
v___x_784_ = ((size_t)1ULL);
v___x_785_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_x_779_, v___x_783_, v___x_784_, v_x_780_, v_x_781_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object* v_lctx_786_, lean_object* v_fvarId_787_, lean_object* v_userName_788_, lean_object* v_type_789_, uint8_t v_bi_790_, uint8_t v_kind_791_){
_start:
{
lean_object* v_decls_792_; lean_object* v_fvarIdToDecl_793_; lean_object* v_auxDeclToFullName_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_806_; 
v_decls_792_ = lean_ctor_get(v_lctx_786_, 1);
v_fvarIdToDecl_793_ = lean_ctor_get(v_lctx_786_, 0);
v_auxDeclToFullName_794_ = lean_ctor_get(v_lctx_786_, 2);
v_isSharedCheck_806_ = !lean_is_exclusive(v_lctx_786_);
if (v_isSharedCheck_806_ == 0)
{
v___x_796_ = v_lctx_786_;
v_isShared_797_ = v_isSharedCheck_806_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_auxDeclToFullName_794_);
lean_inc(v_decls_792_);
lean_inc(v_fvarIdToDecl_793_);
lean_dec(v_lctx_786_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_806_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v_size_798_; lean_object* v_decl_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_804_; 
v_size_798_ = lean_ctor_get(v_decls_792_, 2);
lean_inc(v_fvarId_787_);
lean_inc(v_size_798_);
v_decl_799_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_decl_799_, 0, v_size_798_);
lean_ctor_set(v_decl_799_, 1, v_fvarId_787_);
lean_ctor_set(v_decl_799_, 2, v_userName_788_);
lean_ctor_set(v_decl_799_, 3, v_type_789_);
lean_ctor_set_uint8(v_decl_799_, sizeof(void*)*4, v_bi_790_);
lean_ctor_set_uint8(v_decl_799_, sizeof(void*)*4 + 1, v_kind_791_);
lean_inc_ref(v_decl_799_);
v___x_800_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_793_, v_fvarId_787_, v_decl_799_);
v___x_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_801_, 0, v_decl_799_);
v___x_802_ = l_Lean_PersistentArray_push___redArg(v_decls_792_, v___x_801_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 1, v___x_802_);
lean_ctor_set(v___x_796_, 0, v___x_800_);
v___x_804_ = v___x_796_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v___x_800_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v___x_802_);
lean_ctor_set(v_reuseFailAlloc_805_, 2, v_auxDeclToFullName_794_);
v___x_804_ = v_reuseFailAlloc_805_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
return v___x_804_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLocalDecl___boxed(lean_object* v_lctx_807_, lean_object* v_fvarId_808_, lean_object* v_userName_809_, lean_object* v_type_810_, lean_object* v_bi_811_, lean_object* v_kind_812_){
_start:
{
uint8_t v_bi_boxed_813_; uint8_t v_kind_boxed_814_; lean_object* v_res_815_; 
v_bi_boxed_813_ = lean_unbox(v_bi_811_);
v_kind_boxed_814_ = lean_unbox(v_kind_812_);
v_res_815_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_807_, v_fvarId_808_, v_userName_809_, v_type_810_, v_bi_boxed_813_, v_kind_boxed_814_);
return v_res_815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0(lean_object* v_00_u03b2_816_, lean_object* v_x_817_, lean_object* v_x_818_, lean_object* v_x_819_){
_start:
{
lean_object* v___x_820_; 
v___x_820_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_x_817_, v_x_818_, v_x_819_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0(lean_object* v_00_u03b2_821_, lean_object* v_x_822_, size_t v_x_823_, size_t v_x_824_, lean_object* v_x_825_, lean_object* v_x_826_){
_start:
{
lean_object* v___x_827_; 
v___x_827_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_x_822_, v_x_823_, v_x_824_, v_x_825_, v_x_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_828_, lean_object* v_x_829_, lean_object* v_x_830_, lean_object* v_x_831_, lean_object* v_x_832_, lean_object* v_x_833_){
_start:
{
size_t v_x_565__boxed_834_; size_t v_x_566__boxed_835_; lean_object* v_res_836_; 
v_x_565__boxed_834_ = lean_unbox_usize(v_x_830_);
lean_dec(v_x_830_);
v_x_566__boxed_835_ = lean_unbox_usize(v_x_831_);
lean_dec(v_x_831_);
v_res_836_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0(v_00_u03b2_828_, v_x_829_, v_x_565__boxed_834_, v_x_566__boxed_835_, v_x_832_, v_x_833_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_837_, lean_object* v_n_838_, lean_object* v_k_839_, lean_object* v_v_840_){
_start:
{
lean_object* v___x_841_; 
v___x_841_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1___redArg(v_n_838_, v_k_839_, v_v_840_);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_842_, size_t v_depth_843_, lean_object* v_keys_844_, lean_object* v_vals_845_, lean_object* v_heq_846_, lean_object* v_i_847_, lean_object* v_entries_848_){
_start:
{
lean_object* v___x_849_; 
v___x_849_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(v_depth_843_, v_keys_844_, v_vals_845_, v_i_847_, v_entries_848_);
return v___x_849_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_850_, lean_object* v_depth_851_, lean_object* v_keys_852_, lean_object* v_vals_853_, lean_object* v_heq_854_, lean_object* v_i_855_, lean_object* v_entries_856_){
_start:
{
size_t v_depth_boxed_857_; lean_object* v_res_858_; 
v_depth_boxed_857_ = lean_unbox_usize(v_depth_851_);
lean_dec(v_depth_851_);
v_res_858_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2(v_00_u03b2_850_, v_depth_boxed_857_, v_keys_852_, v_vals_853_, v_heq_854_, v_i_855_, v_entries_856_);
lean_dec_ref(v_vals_853_);
lean_dec_ref(v_keys_852_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_859_, lean_object* v_x_860_, lean_object* v_x_861_, lean_object* v_x_862_, lean_object* v_x_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2___redArg(v_x_860_, v_x_861_, v_x_862_, v_x_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_mk_local_decl(lean_object* v_lctx_865_, lean_object* v_fvarId_866_, lean_object* v_userName_867_, lean_object* v_type_868_, uint8_t v_bi_869_){
_start:
{
uint8_t v___x_870_; lean_object* v___x_871_; 
v___x_870_ = 0;
v___x_871_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_865_, v_fvarId_866_, v_userName_867_, v_type_868_, v_bi_869_, v___x_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_mkLocalDeclExported___boxed(lean_object* v_lctx_872_, lean_object* v_fvarId_873_, lean_object* v_userName_874_, lean_object* v_type_875_, lean_object* v_bi_876_){
_start:
{
uint8_t v_bi_boxed_877_; lean_object* v_res_878_; 
v_bi_boxed_877_ = lean_unbox(v_bi_876_);
v_res_878_ = lean_local_ctx_mk_local_decl(v_lctx_872_, v_fvarId_873_, v_userName_874_, v_type_875_, v_bi_boxed_877_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLetDecl(lean_object* v_lctx_879_, lean_object* v_fvarId_880_, lean_object* v_userName_881_, lean_object* v_type_882_, lean_object* v_value_883_, uint8_t v_nondep_884_, uint8_t v_kind_885_){
_start:
{
lean_object* v_decls_886_; lean_object* v_fvarIdToDecl_887_; lean_object* v_auxDeclToFullName_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_900_; 
v_decls_886_ = lean_ctor_get(v_lctx_879_, 1);
v_fvarIdToDecl_887_ = lean_ctor_get(v_lctx_879_, 0);
v_auxDeclToFullName_888_ = lean_ctor_get(v_lctx_879_, 2);
v_isSharedCheck_900_ = !lean_is_exclusive(v_lctx_879_);
if (v_isSharedCheck_900_ == 0)
{
v___x_890_ = v_lctx_879_;
v_isShared_891_ = v_isSharedCheck_900_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_auxDeclToFullName_888_);
lean_inc(v_decls_886_);
lean_inc(v_fvarIdToDecl_887_);
lean_dec(v_lctx_879_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_900_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v_size_892_; lean_object* v_decl_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_898_; 
v_size_892_ = lean_ctor_get(v_decls_886_, 2);
lean_inc(v_fvarId_880_);
lean_inc(v_size_892_);
v_decl_893_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_decl_893_, 0, v_size_892_);
lean_ctor_set(v_decl_893_, 1, v_fvarId_880_);
lean_ctor_set(v_decl_893_, 2, v_userName_881_);
lean_ctor_set(v_decl_893_, 3, v_type_882_);
lean_ctor_set(v_decl_893_, 4, v_value_883_);
lean_ctor_set_uint8(v_decl_893_, sizeof(void*)*5, v_nondep_884_);
lean_ctor_set_uint8(v_decl_893_, sizeof(void*)*5 + 1, v_kind_885_);
lean_inc_ref(v_decl_893_);
v___x_894_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_887_, v_fvarId_880_, v_decl_893_);
v___x_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_895_, 0, v_decl_893_);
v___x_896_ = l_Lean_PersistentArray_push___redArg(v_decls_886_, v___x_895_);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 1, v___x_896_);
lean_ctor_set(v___x_890_, 0, v___x_894_);
v___x_898_ = v___x_890_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v___x_894_);
lean_ctor_set(v_reuseFailAlloc_899_, 1, v___x_896_);
lean_ctor_set(v_reuseFailAlloc_899_, 2, v_auxDeclToFullName_888_);
v___x_898_ = v_reuseFailAlloc_899_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
return v___x_898_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLetDecl___boxed(lean_object* v_lctx_901_, lean_object* v_fvarId_902_, lean_object* v_userName_903_, lean_object* v_type_904_, lean_object* v_value_905_, lean_object* v_nondep_906_, lean_object* v_kind_907_){
_start:
{
uint8_t v_nondep_boxed_908_; uint8_t v_kind_boxed_909_; lean_object* v_res_910_; 
v_nondep_boxed_908_ = lean_unbox(v_nondep_906_);
v_kind_boxed_909_ = lean_unbox(v_kind_907_);
v_res_910_ = l_Lean_LocalContext_mkLetDecl(v_lctx_901_, v_fvarId_902_, v_userName_903_, v_type_904_, v_value_905_, v_nondep_boxed_908_, v_kind_boxed_909_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_mk_let_decl(lean_object* v_lctx_911_, lean_object* v_fvarId_912_, lean_object* v_userName_913_, lean_object* v_type_914_, lean_object* v_value_915_, uint8_t v_nondep_916_){
_start:
{
uint8_t v___x_917_; lean_object* v___x_918_; 
v___x_917_ = 0;
v___x_918_ = l_Lean_LocalContext_mkLetDecl(v_lctx_911_, v_fvarId_912_, v_userName_913_, v_type_914_, v_value_915_, v_nondep_916_, v___x_917_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_mkLetDeclExported___boxed(lean_object* v_lctx_919_, lean_object* v_fvarId_920_, lean_object* v_userName_921_, lean_object* v_type_922_, lean_object* v_value_923_, lean_object* v_nondep_924_){
_start:
{
uint8_t v_nondep_boxed_925_; lean_object* v_res_926_; 
v_nondep_boxed_925_ = lean_unbox(v_nondep_924_);
v_res_926_ = lean_local_ctx_mk_let_decl(v_lctx_919_, v_fvarId_920_, v_userName_921_, v_type_922_, v_value_923_, v_nondep_boxed_925_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkAuxDecl(lean_object* v_lctx_927_, lean_object* v_fvarId_928_, lean_object* v_userName_929_, lean_object* v_type_930_, lean_object* v_fullName_931_){
_start:
{
lean_object* v_decls_932_; lean_object* v_fvarIdToDecl_933_; lean_object* v_auxDeclToFullName_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_949_; 
v_decls_932_ = lean_ctor_get(v_lctx_927_, 1);
v_fvarIdToDecl_933_ = lean_ctor_get(v_lctx_927_, 0);
v_auxDeclToFullName_934_ = lean_ctor_get(v_lctx_927_, 2);
v_isSharedCheck_949_ = !lean_is_exclusive(v_lctx_927_);
if (v_isSharedCheck_949_ == 0)
{
v___x_936_ = v_lctx_927_;
v_isShared_937_ = v_isSharedCheck_949_;
goto v_resetjp_935_;
}
else
{
lean_inc(v_auxDeclToFullName_934_);
lean_inc(v_decls_932_);
lean_inc(v_fvarIdToDecl_933_);
lean_dec(v_lctx_927_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_949_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v_size_938_; uint8_t v___x_939_; uint8_t v___x_940_; lean_object* v_decl_941_; lean_object* v_auxDeclToFullName_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_947_; 
v_size_938_ = lean_ctor_get(v_decls_932_, 2);
v___x_939_ = 0;
v___x_940_ = 2;
lean_inc_n(v_fvarId_928_, 2);
lean_inc(v_size_938_);
v_decl_941_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_decl_941_, 0, v_size_938_);
lean_ctor_set(v_decl_941_, 1, v_fvarId_928_);
lean_ctor_set(v_decl_941_, 2, v_userName_929_);
lean_ctor_set(v_decl_941_, 3, v_type_930_);
lean_ctor_set_uint8(v_decl_941_, sizeof(void*)*4, v___x_939_);
lean_ctor_set_uint8(v_decl_941_, sizeof(void*)*4 + 1, v___x_940_);
v_auxDeclToFullName_942_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_928_, v_fullName_931_, v_auxDeclToFullName_934_);
lean_inc_ref(v_decl_941_);
v___x_943_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_933_, v_fvarId_928_, v_decl_941_);
v___x_944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_944_, 0, v_decl_941_);
v___x_945_ = l_Lean_PersistentArray_push___redArg(v_decls_932_, v___x_944_);
if (v_isShared_937_ == 0)
{
lean_ctor_set(v___x_936_, 2, v_auxDeclToFullName_942_);
lean_ctor_set(v___x_936_, 1, v___x_945_);
lean_ctor_set(v___x_936_, 0, v___x_943_);
v___x_947_ = v___x_936_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v___x_943_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v___x_945_);
lean_ctor_set(v_reuseFailAlloc_948_, 2, v_auxDeclToFullName_942_);
v___x_947_ = v_reuseFailAlloc_948_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
return v___x_947_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_addDecl(lean_object* v_lctx_950_, lean_object* v_newDecl_951_){
_start:
{
lean_object* v_decls_952_; lean_object* v_fvarIdToDecl_953_; lean_object* v_auxDeclToFullName_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_969_; 
v_decls_952_ = lean_ctor_get(v_lctx_950_, 1);
v_fvarIdToDecl_953_ = lean_ctor_get(v_lctx_950_, 0);
v_auxDeclToFullName_954_ = lean_ctor_get(v_lctx_950_, 2);
v_isSharedCheck_969_ = !lean_is_exclusive(v_lctx_950_);
if (v_isSharedCheck_969_ == 0)
{
v___x_956_ = v_lctx_950_;
v_isShared_957_ = v_isSharedCheck_969_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_auxDeclToFullName_954_);
lean_inc(v_decls_952_);
lean_inc(v_fvarIdToDecl_953_);
lean_dec(v_lctx_950_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_969_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
lean_object* v_size_958_; lean_object* v_newDecl_959_; lean_object* v___y_961_; lean_object* v_fvarId_968_; 
v_size_958_ = lean_ctor_get(v_decls_952_, 2);
lean_inc(v_size_958_);
v_newDecl_959_ = l_Lean_LocalDecl_setIndex(v_newDecl_951_, v_size_958_);
v_fvarId_968_ = lean_ctor_get(v_newDecl_959_, 1);
lean_inc(v_fvarId_968_);
v___y_961_ = v_fvarId_968_;
goto v___jp_960_;
v___jp_960_:
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_966_; 
lean_inc_ref(v_newDecl_959_);
v___x_962_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_953_, v___y_961_, v_newDecl_959_);
v___x_963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_963_, 0, v_newDecl_959_);
v___x_964_ = l_Lean_PersistentArray_push___redArg(v_decls_952_, v___x_963_);
if (v_isShared_957_ == 0)
{
lean_ctor_set(v___x_956_, 1, v___x_964_);
lean_ctor_set(v___x_956_, 0, v___x_962_);
v___x_966_ = v___x_956_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v___x_962_);
lean_ctor_set(v_reuseFailAlloc_967_, 1, v___x_964_);
lean_ctor_set(v_reuseFailAlloc_967_, 2, v_auxDeclToFullName_954_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_970_, lean_object* v_vals_971_, lean_object* v_i_972_, lean_object* v_k_973_){
_start:
{
lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_974_ = lean_array_get_size(v_keys_970_);
v___x_975_ = lean_nat_dec_lt(v_i_972_, v___x_974_);
if (v___x_975_ == 0)
{
lean_object* v___x_976_; 
lean_dec(v_i_972_);
v___x_976_ = lean_box(0);
return v___x_976_;
}
else
{
lean_object* v_k_x27_977_; uint8_t v___x_978_; 
v_k_x27_977_ = lean_array_fget_borrowed(v_keys_970_, v_i_972_);
v___x_978_ = l_Lean_instBEqFVarId_beq(v_k_973_, v_k_x27_977_);
if (v___x_978_ == 0)
{
lean_object* v___x_979_; lean_object* v___x_980_; 
v___x_979_ = lean_unsigned_to_nat(1u);
v___x_980_ = lean_nat_add(v_i_972_, v___x_979_);
lean_dec(v_i_972_);
v_i_972_ = v___x_980_;
goto _start;
}
else
{
lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_982_ = lean_array_fget_borrowed(v_vals_971_, v_i_972_);
lean_dec(v_i_972_);
lean_inc(v___x_982_);
v___x_983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_983_, 0, v___x_982_);
return v___x_983_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_984_, lean_object* v_vals_985_, lean_object* v_i_986_, lean_object* v_k_987_){
_start:
{
lean_object* v_res_988_; 
v_res_988_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_984_, v_vals_985_, v_i_986_, v_k_987_);
lean_dec(v_k_987_);
lean_dec_ref(v_vals_985_);
lean_dec_ref(v_keys_984_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_989_, size_t v_x_990_, lean_object* v_x_991_){
_start:
{
if (lean_obj_tag(v_x_989_) == 0)
{
lean_object* v_es_992_; lean_object* v___x_993_; size_t v___x_994_; size_t v___x_995_; lean_object* v_j_996_; lean_object* v___x_997_; 
v_es_992_ = lean_ctor_get(v_x_989_, 0);
v___x_993_ = lean_box(2);
v___x_994_ = ((size_t)31ULL);
v___x_995_ = lean_usize_land(v_x_990_, v___x_994_);
v_j_996_ = lean_usize_to_nat(v___x_995_);
v___x_997_ = lean_array_get_borrowed(v___x_993_, v_es_992_, v_j_996_);
lean_dec(v_j_996_);
switch(lean_obj_tag(v___x_997_))
{
case 0:
{
lean_object* v_key_998_; lean_object* v_val_999_; uint8_t v___x_1000_; 
v_key_998_ = lean_ctor_get(v___x_997_, 0);
v_val_999_ = lean_ctor_get(v___x_997_, 1);
v___x_1000_ = l_Lean_instBEqFVarId_beq(v_x_991_, v_key_998_);
if (v___x_1000_ == 0)
{
lean_object* v___x_1001_; 
v___x_1001_ = lean_box(0);
return v___x_1001_;
}
else
{
lean_object* v___x_1002_; 
lean_inc(v_val_999_);
v___x_1002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1002_, 0, v_val_999_);
return v___x_1002_;
}
}
case 1:
{
lean_object* v_node_1003_; size_t v___x_1004_; size_t v___x_1005_; 
v_node_1003_ = lean_ctor_get(v___x_997_, 0);
v___x_1004_ = ((size_t)5ULL);
v___x_1005_ = lean_usize_shift_right(v_x_990_, v___x_1004_);
v_x_989_ = v_node_1003_;
v_x_990_ = v___x_1005_;
goto _start;
}
default: 
{
lean_object* v___x_1007_; 
v___x_1007_ = lean_box(0);
return v___x_1007_;
}
}
}
else
{
lean_object* v_ks_1008_; lean_object* v_vs_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v_ks_1008_ = lean_ctor_get(v_x_989_, 0);
v_vs_1009_ = lean_ctor_get(v_x_989_, 1);
v___x_1010_ = lean_unsigned_to_nat(0u);
v___x_1011_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1008_, v_vs_1009_, v___x_1010_, v_x_991_);
return v___x_1011_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1012_, lean_object* v_x_1013_, lean_object* v_x_1014_){
_start:
{
size_t v_x_135__boxed_1015_; lean_object* v_res_1016_; 
v_x_135__boxed_1015_ = lean_unbox_usize(v_x_1013_);
lean_dec(v_x_1013_);
v_res_1016_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1012_, v_x_135__boxed_1015_, v_x_1014_);
lean_dec(v_x_1014_);
lean_dec_ref(v_x_1012_);
return v_res_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(lean_object* v_x_1017_, lean_object* v_x_1018_){
_start:
{
uint64_t v___x_1019_; size_t v___x_1020_; lean_object* v___x_1021_; 
v___x_1019_ = l_Lean_instHashableFVarId_hash(v_x_1018_);
v___x_1020_ = lean_uint64_to_usize(v___x_1019_);
v___x_1021_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1017_, v___x_1020_, v_x_1018_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg___boxed(lean_object* v_x_1022_, lean_object* v_x_1023_){
_start:
{
lean_object* v_res_1024_; 
v_res_1024_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_x_1022_, v_x_1023_);
lean_dec(v_x_1023_);
lean_dec_ref(v_x_1022_);
return v_res_1024_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_find(lean_object* v_lctx_1025_, lean_object* v_fvarId_1026_){
_start:
{
lean_object* v_fvarIdToDecl_1027_; lean_object* v___x_1028_; 
v_fvarIdToDecl_1027_ = lean_ctor_get(v_lctx_1025_, 0);
v___x_1028_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_1027_, v_fvarId_1026_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_find_x3f___boxed(lean_object* v_lctx_1029_, lean_object* v_fvarId_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = lean_local_ctx_find(v_lctx_1029_, v_fvarId_1030_);
lean_dec(v_fvarId_1030_);
lean_dec_ref(v_lctx_1029_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0(lean_object* v_00_u03b2_1032_, lean_object* v_x_1033_, lean_object* v_x_1034_){
_start:
{
lean_object* v___x_1035_; 
v___x_1035_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_x_1033_, v_x_1034_);
return v___x_1035_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_){
_start:
{
lean_object* v_res_1039_; 
v_res_1039_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0(v_00_u03b2_1036_, v_x_1037_, v_x_1038_);
lean_dec(v_x_1038_);
lean_dec_ref(v_x_1037_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1040_, lean_object* v_x_1041_, size_t v_x_1042_, lean_object* v_x_1043_){
_start:
{
lean_object* v___x_1044_; 
v___x_1044_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1041_, v_x_1042_, v_x_1043_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1045_, lean_object* v_x_1046_, lean_object* v_x_1047_, lean_object* v_x_1048_){
_start:
{
size_t v_x_204__boxed_1049_; lean_object* v_res_1050_; 
v_x_204__boxed_1049_ = lean_unbox_usize(v_x_1047_);
lean_dec(v_x_1047_);
v_res_1050_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0(v_00_u03b2_1045_, v_x_1046_, v_x_204__boxed_1049_, v_x_1048_);
lean_dec(v_x_1048_);
lean_dec_ref(v_x_1046_);
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1051_, lean_object* v_keys_1052_, lean_object* v_vals_1053_, lean_object* v_heq_1054_, lean_object* v_i_1055_, lean_object* v_k_1056_){
_start:
{
lean_object* v___x_1057_; 
v___x_1057_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1052_, v_vals_1053_, v_i_1055_, v_k_1056_);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1058_, lean_object* v_keys_1059_, lean_object* v_vals_1060_, lean_object* v_heq_1061_, lean_object* v_i_1062_, lean_object* v_k_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1058_, v_keys_1059_, v_vals_1060_, v_heq_1061_, v_i_1062_, v_k_1063_);
lean_dec(v_k_1063_);
lean_dec_ref(v_vals_1060_);
lean_dec_ref(v_keys_1059_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFVar_x3f(lean_object* v_lctx_1065_, lean_object* v_e_1066_){
_start:
{
lean_object* v___x_1067_; lean_object* v___x_1068_; 
v___x_1067_ = l_Lean_Expr_fvarId_x21(v_e_1066_);
v___x_1068_ = lean_local_ctx_find(v_lctx_1065_, v___x_1067_);
lean_dec(v___x_1067_);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFVar_x3f___boxed(lean_object* v_lctx_1069_, lean_object* v_e_1070_){
_start:
{
lean_object* v_res_1071_; 
v_res_1071_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_1069_, v_e_1070_);
lean_dec_ref(v_e_1070_);
lean_dec_ref(v_lctx_1069_);
return v_res_1071_;
}
}
static lean_object* _init_l_Lean_LocalContext_get_x21___closed__2(void){
_start:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1074_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__1));
v___x_1075_ = lean_unsigned_to_nat(14u);
v___x_1076_ = lean_unsigned_to_nat(357u);
v___x_1077_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__0));
v___x_1078_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_1079_ = l_mkPanicMessageWithDecl(v___x_1078_, v___x_1077_, v___x_1076_, v___x_1075_, v___x_1074_);
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_get_x21(lean_object* v_lctx_1080_, lean_object* v_fvarId_1081_){
_start:
{
lean_object* v___x_1082_; 
v___x_1082_ = lean_local_ctx_find(v_lctx_1080_, v_fvarId_1081_);
if (lean_obj_tag(v___x_1082_) == 0)
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1083_ = lean_obj_once(&l_Lean_LocalContext_get_x21___closed__2, &l_Lean_LocalContext_get_x21___closed__2_once, _init_l_Lean_LocalContext_get_x21___closed__2);
v___x_1084_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_1083_);
return v___x_1084_;
}
else
{
lean_object* v_val_1085_; 
v_val_1085_ = lean_ctor_get(v___x_1082_, 0);
lean_inc(v_val_1085_);
lean_dec_ref_known(v___x_1082_, 1);
return v_val_1085_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_get_x21___boxed(lean_object* v_lctx_1086_, lean_object* v_fvarId_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l_Lean_LocalContext_get_x21(v_lctx_1086_, v_fvarId_1087_);
lean_dec(v_fvarId_1087_);
lean_dec_ref(v_lctx_1086_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVar_x21(lean_object* v_lctx_1089_, lean_object* v_e_1090_){
_start:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1091_ = l_Lean_Expr_fvarId_x21(v_e_1090_);
v___x_1092_ = l_Lean_LocalContext_get_x21(v_lctx_1089_, v___x_1091_);
lean_dec(v___x_1091_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVar_x21___boxed(lean_object* v_lctx_1093_, lean_object* v_e_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l_Lean_LocalContext_getFVar_x21(v_lctx_1093_, v_e_1094_);
lean_dec_ref(v_e_1094_);
lean_dec_ref(v_lctx_1093_);
return v_res_1095_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1096_, lean_object* v_i_1097_, lean_object* v_k_1098_){
_start:
{
lean_object* v___x_1099_; uint8_t v___x_1100_; 
v___x_1099_ = lean_array_get_size(v_keys_1096_);
v___x_1100_ = lean_nat_dec_lt(v_i_1097_, v___x_1099_);
if (v___x_1100_ == 0)
{
lean_dec(v_i_1097_);
return v___x_1100_;
}
else
{
lean_object* v_k_x27_1101_; uint8_t v___x_1102_; 
v_k_x27_1101_ = lean_array_fget_borrowed(v_keys_1096_, v_i_1097_);
v___x_1102_ = l_Lean_instBEqFVarId_beq(v_k_1098_, v_k_x27_1101_);
if (v___x_1102_ == 0)
{
lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___x_1103_ = lean_unsigned_to_nat(1u);
v___x_1104_ = lean_nat_add(v_i_1097_, v___x_1103_);
lean_dec(v_i_1097_);
v_i_1097_ = v___x_1104_;
goto _start;
}
else
{
lean_dec(v_i_1097_);
return v___x_1100_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1106_, lean_object* v_i_1107_, lean_object* v_k_1108_){
_start:
{
uint8_t v_res_1109_; lean_object* v_r_1110_; 
v_res_1109_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_keys_1106_, v_i_1107_, v_k_1108_);
lean_dec(v_k_1108_);
lean_dec_ref(v_keys_1106_);
v_r_1110_ = lean_box(v_res_1109_);
return v_r_1110_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(lean_object* v_x_1111_, size_t v_x_1112_, lean_object* v_x_1113_){
_start:
{
if (lean_obj_tag(v_x_1111_) == 0)
{
lean_object* v_es_1114_; lean_object* v___x_1115_; size_t v___x_1116_; size_t v___x_1117_; lean_object* v_j_1118_; lean_object* v___x_1119_; 
v_es_1114_ = lean_ctor_get(v_x_1111_, 0);
v___x_1115_ = lean_box(2);
v___x_1116_ = ((size_t)31ULL);
v___x_1117_ = lean_usize_land(v_x_1112_, v___x_1116_);
v_j_1118_ = lean_usize_to_nat(v___x_1117_);
v___x_1119_ = lean_array_get_borrowed(v___x_1115_, v_es_1114_, v_j_1118_);
lean_dec(v_j_1118_);
switch(lean_obj_tag(v___x_1119_))
{
case 0:
{
lean_object* v_key_1120_; uint8_t v___x_1121_; 
v_key_1120_ = lean_ctor_get(v___x_1119_, 0);
v___x_1121_ = l_Lean_instBEqFVarId_beq(v_x_1113_, v_key_1120_);
return v___x_1121_;
}
case 1:
{
lean_object* v_node_1122_; size_t v___x_1123_; size_t v___x_1124_; 
v_node_1122_ = lean_ctor_get(v___x_1119_, 0);
v___x_1123_ = ((size_t)5ULL);
v___x_1124_ = lean_usize_shift_right(v_x_1112_, v___x_1123_);
v_x_1111_ = v_node_1122_;
v_x_1112_ = v___x_1124_;
goto _start;
}
default: 
{
uint8_t v___x_1126_; 
v___x_1126_ = 0;
return v___x_1126_;
}
}
}
else
{
lean_object* v_ks_1127_; lean_object* v___x_1128_; uint8_t v___x_1129_; 
v_ks_1127_ = lean_ctor_get(v_x_1111_, 0);
v___x_1128_ = lean_unsigned_to_nat(0u);
v___x_1129_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_ks_1127_, v___x_1128_, v_x_1113_);
return v___x_1129_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg___boxed(lean_object* v_x_1130_, lean_object* v_x_1131_, lean_object* v_x_1132_){
_start:
{
size_t v_x_119__boxed_1133_; uint8_t v_res_1134_; lean_object* v_r_1135_; 
v_x_119__boxed_1133_ = lean_unbox_usize(v_x_1131_);
lean_dec(v_x_1131_);
v_res_1134_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1130_, v_x_119__boxed_1133_, v_x_1132_);
lean_dec(v_x_1132_);
lean_dec_ref(v_x_1130_);
v_r_1135_ = lean_box(v_res_1134_);
return v_r_1135_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(lean_object* v_x_1136_, lean_object* v_x_1137_){
_start:
{
uint64_t v___x_1138_; size_t v___x_1139_; uint8_t v___x_1140_; 
v___x_1138_ = l_Lean_instHashableFVarId_hash(v_x_1137_);
v___x_1139_ = lean_uint64_to_usize(v___x_1138_);
v___x_1140_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1136_, v___x_1139_, v_x_1137_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg___boxed(lean_object* v_x_1141_, lean_object* v_x_1142_){
_start:
{
uint8_t v_res_1143_; lean_object* v_r_1144_; 
v_res_1143_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_x_1141_, v_x_1142_);
lean_dec(v_x_1142_);
lean_dec_ref(v_x_1141_);
v_r_1144_ = lean_box(v_res_1143_);
return v_r_1144_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_contains(lean_object* v_lctx_1145_, lean_object* v_fvarId_1146_){
_start:
{
lean_object* v_fvarIdToDecl_1147_; uint8_t v___x_1148_; 
v_fvarIdToDecl_1147_ = lean_ctor_get(v_lctx_1145_, 0);
v___x_1148_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_fvarIdToDecl_1147_, v_fvarId_1146_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_contains___boxed(lean_object* v_lctx_1149_, lean_object* v_fvarId_1150_){
_start:
{
uint8_t v_res_1151_; lean_object* v_r_1152_; 
v_res_1151_ = l_Lean_LocalContext_contains(v_lctx_1149_, v_fvarId_1150_);
lean_dec(v_fvarId_1150_);
lean_dec_ref(v_lctx_1149_);
v_r_1152_ = lean_box(v_res_1151_);
return v_r_1152_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0(lean_object* v_00_u03b2_1153_, lean_object* v_x_1154_, lean_object* v_x_1155_){
_start:
{
uint8_t v___x_1156_; 
v___x_1156_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_x_1154_, v_x_1155_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___boxed(lean_object* v_00_u03b2_1157_, lean_object* v_x_1158_, lean_object* v_x_1159_){
_start:
{
uint8_t v_res_1160_; lean_object* v_r_1161_; 
v_res_1160_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0(v_00_u03b2_1157_, v_x_1158_, v_x_1159_);
lean_dec(v_x_1159_);
lean_dec_ref(v_x_1158_);
v_r_1161_ = lean_box(v_res_1160_);
return v_r_1161_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0(lean_object* v_00_u03b2_1162_, lean_object* v_x_1163_, size_t v_x_1164_, lean_object* v_x_1165_){
_start:
{
uint8_t v___x_1166_; 
v___x_1166_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1163_, v_x_1164_, v_x_1165_);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1167_, lean_object* v_x_1168_, lean_object* v_x_1169_, lean_object* v_x_1170_){
_start:
{
size_t v_x_182__boxed_1171_; uint8_t v_res_1172_; lean_object* v_r_1173_; 
v_x_182__boxed_1171_ = lean_unbox_usize(v_x_1169_);
lean_dec(v_x_1169_);
v_res_1172_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0(v_00_u03b2_1167_, v_x_1168_, v_x_182__boxed_1171_, v_x_1170_);
lean_dec(v_x_1170_);
lean_dec_ref(v_x_1168_);
v_r_1173_ = lean_box(v_res_1172_);
return v_r_1173_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1174_, lean_object* v_keys_1175_, lean_object* v_vals_1176_, lean_object* v_heq_1177_, lean_object* v_i_1178_, lean_object* v_k_1179_){
_start:
{
uint8_t v___x_1180_; 
v___x_1180_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_keys_1175_, v_i_1178_, v_k_1179_);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1181_, lean_object* v_keys_1182_, lean_object* v_vals_1183_, lean_object* v_heq_1184_, lean_object* v_i_1185_, lean_object* v_k_1186_){
_start:
{
uint8_t v_res_1187_; lean_object* v_r_1188_; 
v_res_1187_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1(v_00_u03b2_1181_, v_keys_1182_, v_vals_1183_, v_heq_1184_, v_i_1185_, v_k_1186_);
lean_dec(v_k_1186_);
lean_dec_ref(v_vals_1183_);
lean_dec_ref(v_keys_1182_);
v_r_1188_ = lean_box(v_res_1187_);
return v_r_1188_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_containsFVar(lean_object* v_lctx_1189_, lean_object* v_e_1190_){
_start:
{
lean_object* v___x_1191_; uint8_t v___x_1192_; 
v___x_1191_ = l_Lean_Expr_fvarId_x21(v_e_1190_);
v___x_1192_ = l_Lean_LocalContext_contains(v_lctx_1189_, v___x_1191_);
lean_dec(v___x_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_containsFVar___boxed(lean_object* v_lctx_1193_, lean_object* v_e_1194_){
_start:
{
uint8_t v_res_1195_; lean_object* v_r_1196_; 
v_res_1195_ = l_Lean_LocalContext_containsFVar(v_lctx_1193_, v_e_1194_);
lean_dec_ref(v_e_1194_);
lean_dec_ref(v_lctx_1193_);
v_r_1196_ = lean_box(v_res_1195_);
return v_r_1196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(lean_object* v_as_1197_, size_t v_i_1198_, size_t v_stop_1199_, lean_object* v_b_1200_){
_start:
{
lean_object* v___y_1202_; uint8_t v___x_1206_; 
v___x_1206_ = lean_usize_dec_eq(v_i_1198_, v_stop_1199_);
if (v___x_1206_ == 0)
{
lean_object* v___x_1207_; 
v___x_1207_ = lean_array_uget_borrowed(v_as_1197_, v_i_1198_);
if (lean_obj_tag(v___x_1207_) == 0)
{
v___y_1202_ = v_b_1200_;
goto v___jp_1201_;
}
else
{
lean_object* v_val_1208_; lean_object* v_fvarId_1209_; lean_object* v___x_1210_; 
v_val_1208_ = lean_ctor_get(v___x_1207_, 0);
v_fvarId_1209_ = lean_ctor_get(v_val_1208_, 1);
lean_inc(v_fvarId_1209_);
v___x_1210_ = lean_array_push(v_b_1200_, v_fvarId_1209_);
v___y_1202_ = v___x_1210_;
goto v___jp_1201_;
}
}
else
{
return v_b_1200_;
}
v___jp_1201_:
{
size_t v___x_1203_; size_t v___x_1204_; 
v___x_1203_ = ((size_t)1ULL);
v___x_1204_ = lean_usize_add(v_i_1198_, v___x_1203_);
v_i_1198_ = v___x_1204_;
v_b_1200_ = v___y_1202_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1___boxed(lean_object* v_as_1211_, lean_object* v_i_1212_, lean_object* v_stop_1213_, lean_object* v_b_1214_){
_start:
{
size_t v_i_boxed_1215_; size_t v_stop_boxed_1216_; lean_object* v_res_1217_; 
v_i_boxed_1215_ = lean_unbox_usize(v_i_1212_);
lean_dec(v_i_1212_);
v_stop_boxed_1216_ = lean_unbox_usize(v_stop_1213_);
lean_dec(v_stop_1213_);
v_res_1217_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_as_1211_, v_i_boxed_1215_, v_stop_boxed_1216_, v_b_1214_);
lean_dec_ref(v_as_1211_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(lean_object* v_x_1218_, lean_object* v_x_1219_){
_start:
{
if (lean_obj_tag(v_x_1218_) == 0)
{
lean_object* v_cs_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; uint8_t v___x_1223_; 
v_cs_1220_ = lean_ctor_get(v_x_1218_, 0);
v___x_1221_ = lean_unsigned_to_nat(0u);
v___x_1222_ = lean_array_get_size(v_cs_1220_);
v___x_1223_ = lean_nat_dec_lt(v___x_1221_, v___x_1222_);
if (v___x_1223_ == 0)
{
return v_x_1219_;
}
else
{
size_t v___x_1224_; size_t v___x_1225_; lean_object* v___x_1226_; 
v___x_1224_ = ((size_t)0ULL);
v___x_1225_ = lean_usize_of_nat(v___x_1222_);
v___x_1226_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_cs_1220_, v___x_1224_, v___x_1225_, v_x_1219_);
return v___x_1226_;
}
}
else
{
lean_object* v_vs_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; uint8_t v___x_1230_; 
v_vs_1227_ = lean_ctor_get(v_x_1218_, 0);
v___x_1228_ = lean_unsigned_to_nat(0u);
v___x_1229_ = lean_array_get_size(v_vs_1227_);
v___x_1230_ = lean_nat_dec_lt(v___x_1228_, v___x_1229_);
if (v___x_1230_ == 0)
{
return v_x_1219_;
}
else
{
size_t v___x_1231_; size_t v___x_1232_; lean_object* v___x_1233_; 
v___x_1231_ = ((size_t)0ULL);
v___x_1232_ = lean_usize_of_nat(v___x_1229_);
v___x_1233_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_vs_1227_, v___x_1231_, v___x_1232_, v_x_1219_);
return v___x_1233_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(lean_object* v_as_1234_, size_t v_i_1235_, size_t v_stop_1236_, lean_object* v_b_1237_){
_start:
{
uint8_t v___x_1238_; 
v___x_1238_ = lean_usize_dec_eq(v_i_1235_, v_stop_1236_);
if (v___x_1238_ == 0)
{
lean_object* v___x_1239_; lean_object* v___x_1240_; size_t v___x_1241_; size_t v___x_1242_; 
v___x_1239_ = lean_array_uget_borrowed(v_as_1234_, v_i_1235_);
v___x_1240_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v___x_1239_, v_b_1237_);
v___x_1241_ = ((size_t)1ULL);
v___x_1242_ = lean_usize_add(v_i_1235_, v___x_1241_);
v_i_1235_ = v___x_1242_;
v_b_1237_ = v___x_1240_;
goto _start;
}
else
{
return v_b_1237_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1___boxed(lean_object* v_as_1244_, lean_object* v_i_1245_, lean_object* v_stop_1246_, lean_object* v_b_1247_){
_start:
{
size_t v_i_boxed_1248_; size_t v_stop_boxed_1249_; lean_object* v_res_1250_; 
v_i_boxed_1248_ = lean_unbox_usize(v_i_1245_);
lean_dec(v_i_1245_);
v_stop_boxed_1249_ = lean_unbox_usize(v_stop_1246_);
lean_dec(v_stop_1246_);
v_res_1250_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_as_1244_, v_i_boxed_1248_, v_stop_boxed_1249_, v_b_1247_);
lean_dec_ref(v_as_1244_);
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2___boxed(lean_object* v_x_1251_, lean_object* v_x_1252_){
_start:
{
lean_object* v_res_1253_; 
v_res_1253_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v_x_1251_, v_x_1252_);
lean_dec_ref(v_x_1251_);
return v_res_1253_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1254_; 
v___x_1254_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(lean_object* v_x_1255_, size_t v_x_1256_, size_t v_x_1257_, lean_object* v_x_1258_){
_start:
{
if (lean_obj_tag(v_x_1255_) == 0)
{
lean_object* v_cs_1259_; lean_object* v___x_1260_; size_t v___x_1261_; lean_object* v_j_1262_; lean_object* v___x_1263_; size_t v___x_1264_; size_t v___x_1265_; size_t v___x_1266_; size_t v___x_1267_; size_t v___x_1268_; size_t v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; uint8_t v___x_1274_; 
v_cs_1259_ = lean_ctor_get(v_x_1255_, 0);
v___x_1260_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_1261_ = lean_usize_shift_right(v_x_1256_, v_x_1257_);
v_j_1262_ = lean_usize_to_nat(v___x_1261_);
v___x_1263_ = lean_array_get_borrowed(v___x_1260_, v_cs_1259_, v_j_1262_);
v___x_1264_ = ((size_t)1ULL);
v___x_1265_ = lean_usize_shift_left(v___x_1264_, v_x_1257_);
v___x_1266_ = lean_usize_sub(v___x_1265_, v___x_1264_);
v___x_1267_ = lean_usize_land(v_x_1256_, v___x_1266_);
v___x_1268_ = ((size_t)5ULL);
v___x_1269_ = lean_usize_sub(v_x_1257_, v___x_1268_);
v___x_1270_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v___x_1263_, v___x_1267_, v___x_1269_, v_x_1258_);
v___x_1271_ = lean_unsigned_to_nat(1u);
v___x_1272_ = lean_nat_add(v_j_1262_, v___x_1271_);
lean_dec(v_j_1262_);
v___x_1273_ = lean_array_get_size(v_cs_1259_);
v___x_1274_ = lean_nat_dec_lt(v___x_1272_, v___x_1273_);
if (v___x_1274_ == 0)
{
lean_dec(v___x_1272_);
return v___x_1270_;
}
else
{
size_t v___x_1275_; size_t v___x_1276_; lean_object* v___x_1277_; 
v___x_1275_ = lean_usize_of_nat(v___x_1272_);
lean_dec(v___x_1272_);
v___x_1276_ = lean_usize_of_nat(v___x_1273_);
v___x_1277_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_cs_1259_, v___x_1275_, v___x_1276_, v___x_1270_);
return v___x_1277_;
}
}
else
{
lean_object* v_vs_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v___x_1281_; 
v_vs_1278_ = lean_ctor_get(v_x_1255_, 0);
v___x_1279_ = lean_usize_to_nat(v_x_1256_);
v___x_1280_ = lean_array_get_size(v_vs_1278_);
v___x_1281_ = lean_nat_dec_lt(v___x_1279_, v___x_1280_);
if (v___x_1281_ == 0)
{
lean_dec(v___x_1279_);
return v_x_1258_;
}
else
{
size_t v___x_1282_; size_t v___x_1283_; lean_object* v___x_1284_; 
v___x_1282_ = lean_usize_of_nat(v___x_1279_);
lean_dec(v___x_1279_);
v___x_1283_ = lean_usize_of_nat(v___x_1280_);
v___x_1284_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_vs_1278_, v___x_1282_, v___x_1283_, v_x_1258_);
return v___x_1284_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___boxed(lean_object* v_x_1285_, lean_object* v_x_1286_, lean_object* v_x_1287_, lean_object* v_x_1288_){
_start:
{
size_t v_x_1260__boxed_1289_; size_t v_x_1261__boxed_1290_; lean_object* v_res_1291_; 
v_x_1260__boxed_1289_ = lean_unbox_usize(v_x_1286_);
lean_dec(v_x_1286_);
v_x_1261__boxed_1290_ = lean_unbox_usize(v_x_1287_);
lean_dec(v_x_1287_);
v_res_1291_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v_x_1285_, v_x_1260__boxed_1289_, v_x_1261__boxed_1290_, v_x_1288_);
lean_dec_ref(v_x_1285_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(lean_object* v_t_1292_, lean_object* v_init_1293_, lean_object* v_start_1294_){
_start:
{
lean_object* v___x_1295_; uint8_t v___x_1296_; 
v___x_1295_ = lean_unsigned_to_nat(0u);
v___x_1296_ = lean_nat_dec_eq(v_start_1294_, v___x_1295_);
if (v___x_1296_ == 0)
{
lean_object* v_root_1297_; lean_object* v_tail_1298_; size_t v_shift_1299_; lean_object* v_tailOff_1300_; uint8_t v___x_1301_; 
v_root_1297_ = lean_ctor_get(v_t_1292_, 0);
v_tail_1298_ = lean_ctor_get(v_t_1292_, 1);
v_shift_1299_ = lean_ctor_get_usize(v_t_1292_, 4);
v_tailOff_1300_ = lean_ctor_get(v_t_1292_, 3);
v___x_1301_ = lean_nat_dec_le(v_tailOff_1300_, v_start_1294_);
if (v___x_1301_ == 0)
{
size_t v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; uint8_t v___x_1305_; 
v___x_1302_ = lean_usize_of_nat(v_start_1294_);
v___x_1303_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v_root_1297_, v___x_1302_, v_shift_1299_, v_init_1293_);
v___x_1304_ = lean_array_get_size(v_tail_1298_);
v___x_1305_ = lean_nat_dec_lt(v___x_1295_, v___x_1304_);
if (v___x_1305_ == 0)
{
return v___x_1303_;
}
else
{
size_t v___x_1306_; size_t v___x_1307_; lean_object* v___x_1308_; 
v___x_1306_ = ((size_t)0ULL);
v___x_1307_ = lean_usize_of_nat(v___x_1304_);
v___x_1308_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1298_, v___x_1306_, v___x_1307_, v___x_1303_);
return v___x_1308_;
}
}
else
{
lean_object* v___x_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
v___x_1309_ = lean_nat_sub(v_start_1294_, v_tailOff_1300_);
v___x_1310_ = lean_array_get_size(v_tail_1298_);
v___x_1311_ = lean_nat_dec_lt(v___x_1309_, v___x_1310_);
if (v___x_1311_ == 0)
{
lean_dec(v___x_1309_);
return v_init_1293_;
}
else
{
size_t v___x_1312_; size_t v___x_1313_; lean_object* v___x_1314_; 
v___x_1312_ = lean_usize_of_nat(v___x_1309_);
lean_dec(v___x_1309_);
v___x_1313_ = lean_usize_of_nat(v___x_1310_);
v___x_1314_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1298_, v___x_1312_, v___x_1313_, v_init_1293_);
return v___x_1314_;
}
}
}
else
{
lean_object* v_root_1315_; lean_object* v_tail_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; uint8_t v___x_1319_; 
v_root_1315_ = lean_ctor_get(v_t_1292_, 0);
v_tail_1316_ = lean_ctor_get(v_t_1292_, 1);
v___x_1317_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v_root_1315_, v_init_1293_);
v___x_1318_ = lean_array_get_size(v_tail_1316_);
v___x_1319_ = lean_nat_dec_lt(v___x_1295_, v___x_1318_);
if (v___x_1319_ == 0)
{
return v___x_1317_;
}
else
{
size_t v___x_1320_; size_t v___x_1321_; lean_object* v___x_1322_; 
v___x_1320_ = ((size_t)0ULL);
v___x_1321_ = lean_usize_of_nat(v___x_1318_);
v___x_1322_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1316_, v___x_1320_, v___x_1321_, v___x_1317_);
return v___x_1322_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0___boxed(lean_object* v_t_1323_, lean_object* v_init_1324_, lean_object* v_start_1325_){
_start:
{
lean_object* v_res_1326_; 
v_res_1326_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(v_t_1323_, v_init_1324_, v_start_1325_);
lean_dec(v_start_1325_);
lean_dec_ref(v_t_1323_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVarIds(lean_object* v_lctx_1329_){
_start:
{
lean_object* v_decls_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v_decls_1330_ = lean_ctor_get(v_lctx_1329_, 1);
v___x_1331_ = lean_unsigned_to_nat(0u);
v___x_1332_ = ((lean_object*)(l_Lean_LocalContext_getFVarIds___closed__0));
v___x_1333_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(v_decls_1330_, v___x_1332_, v___x_1331_);
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVarIds___boxed(lean_object* v_lctx_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l_Lean_LocalContext_getFVarIds(v_lctx_1334_);
lean_dec_ref(v_lctx_1334_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(size_t v_sz_1336_, size_t v_i_1337_, lean_object* v_bs_1338_){
_start:
{
uint8_t v___x_1339_; 
v___x_1339_ = lean_usize_dec_lt(v_i_1337_, v_sz_1336_);
if (v___x_1339_ == 0)
{
return v_bs_1338_;
}
else
{
lean_object* v_v_1340_; lean_object* v___x_1341_; lean_object* v_bs_x27_1342_; lean_object* v___x_1343_; size_t v___x_1344_; size_t v___x_1345_; lean_object* v___x_1346_; 
v_v_1340_ = lean_array_uget(v_bs_1338_, v_i_1337_);
v___x_1341_ = lean_unsigned_to_nat(0u);
v_bs_x27_1342_ = lean_array_uset(v_bs_1338_, v_i_1337_, v___x_1341_);
v___x_1343_ = l_Lean_mkFVar(v_v_1340_);
v___x_1344_ = ((size_t)1ULL);
v___x_1345_ = lean_usize_add(v_i_1337_, v___x_1344_);
v___x_1346_ = lean_array_uset(v_bs_x27_1342_, v_i_1337_, v___x_1343_);
v_i_1337_ = v___x_1345_;
v_bs_1338_ = v___x_1346_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0___boxed(lean_object* v_sz_1348_, lean_object* v_i_1349_, lean_object* v_bs_1350_){
_start:
{
size_t v_sz_boxed_1351_; size_t v_i_boxed_1352_; lean_object* v_res_1353_; 
v_sz_boxed_1351_ = lean_unbox_usize(v_sz_1348_);
lean_dec(v_sz_1348_);
v_i_boxed_1352_ = lean_unbox_usize(v_i_1349_);
lean_dec(v_i_1349_);
v_res_1353_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(v_sz_boxed_1351_, v_i_boxed_1352_, v_bs_1350_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVars(lean_object* v_lctx_1354_){
_start:
{
lean_object* v___x_1355_; size_t v_sz_1356_; size_t v___x_1357_; lean_object* v___x_1358_; 
v___x_1355_ = l_Lean_LocalContext_getFVarIds(v_lctx_1354_);
v_sz_1356_ = lean_array_size(v___x_1355_);
v___x_1357_ = ((size_t)0ULL);
v___x_1358_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(v_sz_1356_, v___x_1357_, v___x_1355_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVars___boxed(lean_object* v_lctx_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l_Lean_LocalContext_getFVars(v_lctx_1359_);
lean_dec_ref(v_lctx_1359_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(lean_object* v_a_1361_){
_start:
{
lean_object* v_size_1362_; lean_object* v___x_1363_; uint8_t v___x_1364_; 
v_size_1362_ = lean_ctor_get(v_a_1361_, 2);
v___x_1363_ = lean_unsigned_to_nat(0u);
v___x_1364_ = lean_nat_dec_eq(v_size_1362_, v___x_1363_);
if (v___x_1364_ == 0)
{
lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1365_ = lean_box(0);
v___x_1366_ = lean_unsigned_to_nat(1u);
v___x_1367_ = lean_nat_sub(v_size_1362_, v___x_1366_);
v___x_1368_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1365_, v_a_1361_, v___x_1367_);
lean_dec(v___x_1367_);
if (lean_obj_tag(v___x_1368_) == 0)
{
lean_object* v___x_1369_; 
v___x_1369_ = l_Lean_PersistentArray_pop___redArg(v_a_1361_);
v_a_1361_ = v___x_1369_;
goto _start;
}
else
{
lean_dec_ref_known(v___x_1368_, 1);
return v_a_1361_;
}
}
else
{
return v_a_1361_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(lean_object* v_k_1371_, lean_object* v_t_1372_){
_start:
{
if (lean_obj_tag(v_t_1372_) == 0)
{
lean_object* v_k_1373_; lean_object* v_v_1374_; lean_object* v_l_1375_; lean_object* v_r_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_2030_; 
v_k_1373_ = lean_ctor_get(v_t_1372_, 1);
v_v_1374_ = lean_ctor_get(v_t_1372_, 2);
v_l_1375_ = lean_ctor_get(v_t_1372_, 3);
v_r_1376_ = lean_ctor_get(v_t_1372_, 4);
v_isSharedCheck_2030_ = !lean_is_exclusive(v_t_1372_);
if (v_isSharedCheck_2030_ == 0)
{
lean_object* v_unused_2031_; 
v_unused_2031_ = lean_ctor_get(v_t_1372_, 0);
lean_dec(v_unused_2031_);
v___x_1378_ = v_t_1372_;
v_isShared_1379_ = v_isSharedCheck_2030_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_r_1376_);
lean_inc(v_l_1375_);
lean_inc(v_v_1374_);
lean_inc(v_k_1373_);
lean_dec(v_t_1372_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_2030_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
uint8_t v___x_1380_; 
v___x_1380_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1371_, v_k_1373_);
switch(v___x_1380_)
{
case 0:
{
lean_object* v_impl_1381_; lean_object* v___x_1382_; 
v_impl_1381_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_1371_, v_l_1375_);
v___x_1382_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_1381_) == 0)
{
if (lean_obj_tag(v_r_1376_) == 0)
{
lean_object* v_size_1383_; lean_object* v_size_1384_; lean_object* v_k_1385_; lean_object* v_v_1386_; lean_object* v_l_1387_; lean_object* v_r_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; uint8_t v___x_1391_; 
v_size_1383_ = lean_ctor_get(v_impl_1381_, 0);
v_size_1384_ = lean_ctor_get(v_r_1376_, 0);
v_k_1385_ = lean_ctor_get(v_r_1376_, 1);
v_v_1386_ = lean_ctor_get(v_r_1376_, 2);
v_l_1387_ = lean_ctor_get(v_r_1376_, 3);
lean_inc(v_l_1387_);
v_r_1388_ = lean_ctor_get(v_r_1376_, 4);
v___x_1389_ = lean_unsigned_to_nat(3u);
v___x_1390_ = lean_nat_mul(v___x_1389_, v_size_1383_);
v___x_1391_ = lean_nat_dec_lt(v___x_1390_, v_size_1384_);
lean_dec(v___x_1390_);
if (v___x_1391_ == 0)
{
lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1395_; 
lean_dec(v_l_1387_);
v___x_1392_ = lean_nat_add(v___x_1382_, v_size_1383_);
v___x_1393_ = lean_nat_add(v___x_1392_, v_size_1384_);
lean_dec(v___x_1392_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 3, v_impl_1381_);
lean_ctor_set(v___x_1378_, 0, v___x_1393_);
v___x_1395_ = v___x_1378_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v___x_1393_);
lean_ctor_set(v_reuseFailAlloc_1396_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1396_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1396_, 3, v_impl_1381_);
lean_ctor_set(v_reuseFailAlloc_1396_, 4, v_r_1376_);
v___x_1395_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
return v___x_1395_;
}
}
else
{
lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1460_; 
lean_inc(v_r_1388_);
lean_inc(v_v_1386_);
lean_inc(v_k_1385_);
lean_inc(v_size_1384_);
v_isSharedCheck_1460_ = !lean_is_exclusive(v_r_1376_);
if (v_isSharedCheck_1460_ == 0)
{
lean_object* v_unused_1461_; lean_object* v_unused_1462_; lean_object* v_unused_1463_; lean_object* v_unused_1464_; lean_object* v_unused_1465_; 
v_unused_1461_ = lean_ctor_get(v_r_1376_, 4);
lean_dec(v_unused_1461_);
v_unused_1462_ = lean_ctor_get(v_r_1376_, 3);
lean_dec(v_unused_1462_);
v_unused_1463_ = lean_ctor_get(v_r_1376_, 2);
lean_dec(v_unused_1463_);
v_unused_1464_ = lean_ctor_get(v_r_1376_, 1);
lean_dec(v_unused_1464_);
v_unused_1465_ = lean_ctor_get(v_r_1376_, 0);
lean_dec(v_unused_1465_);
v___x_1398_ = v_r_1376_;
v_isShared_1399_ = v_isSharedCheck_1460_;
goto v_resetjp_1397_;
}
else
{
lean_dec(v_r_1376_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1460_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v_size_1400_; lean_object* v_k_1401_; lean_object* v_v_1402_; lean_object* v_l_1403_; lean_object* v_r_1404_; lean_object* v_size_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; uint8_t v___x_1408_; 
v_size_1400_ = lean_ctor_get(v_l_1387_, 0);
v_k_1401_ = lean_ctor_get(v_l_1387_, 1);
v_v_1402_ = lean_ctor_get(v_l_1387_, 2);
v_l_1403_ = lean_ctor_get(v_l_1387_, 3);
v_r_1404_ = lean_ctor_get(v_l_1387_, 4);
v_size_1405_ = lean_ctor_get(v_r_1388_, 0);
v___x_1406_ = lean_unsigned_to_nat(2u);
v___x_1407_ = lean_nat_mul(v___x_1406_, v_size_1405_);
v___x_1408_ = lean_nat_dec_lt(v_size_1400_, v___x_1407_);
lean_dec(v___x_1407_);
if (v___x_1408_ == 0)
{
lean_object* v___x_1410_; uint8_t v_isShared_1411_; uint8_t v_isSharedCheck_1436_; 
lean_inc(v_r_1404_);
lean_inc(v_l_1403_);
lean_inc(v_v_1402_);
lean_inc(v_k_1401_);
v_isSharedCheck_1436_ = !lean_is_exclusive(v_l_1387_);
if (v_isSharedCheck_1436_ == 0)
{
lean_object* v_unused_1437_; lean_object* v_unused_1438_; lean_object* v_unused_1439_; lean_object* v_unused_1440_; lean_object* v_unused_1441_; 
v_unused_1437_ = lean_ctor_get(v_l_1387_, 4);
lean_dec(v_unused_1437_);
v_unused_1438_ = lean_ctor_get(v_l_1387_, 3);
lean_dec(v_unused_1438_);
v_unused_1439_ = lean_ctor_get(v_l_1387_, 2);
lean_dec(v_unused_1439_);
v_unused_1440_ = lean_ctor_get(v_l_1387_, 1);
lean_dec(v_unused_1440_);
v_unused_1441_ = lean_ctor_get(v_l_1387_, 0);
lean_dec(v_unused_1441_);
v___x_1410_ = v_l_1387_;
v_isShared_1411_ = v_isSharedCheck_1436_;
goto v_resetjp_1409_;
}
else
{
lean_dec(v_l_1387_);
v___x_1410_ = lean_box(0);
v_isShared_1411_ = v_isSharedCheck_1436_;
goto v_resetjp_1409_;
}
v_resetjp_1409_:
{
lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___y_1415_; lean_object* v___y_1416_; lean_object* v___y_1417_; lean_object* v___y_1426_; 
v___x_1412_ = lean_nat_add(v___x_1382_, v_size_1383_);
v___x_1413_ = lean_nat_add(v___x_1412_, v_size_1384_);
lean_dec(v_size_1384_);
if (lean_obj_tag(v_l_1403_) == 0)
{
lean_object* v_size_1434_; 
v_size_1434_ = lean_ctor_get(v_l_1403_, 0);
lean_inc(v_size_1434_);
v___y_1426_ = v_size_1434_;
goto v___jp_1425_;
}
else
{
lean_object* v___x_1435_; 
v___x_1435_ = lean_unsigned_to_nat(0u);
v___y_1426_ = v___x_1435_;
goto v___jp_1425_;
}
v___jp_1414_:
{
lean_object* v___x_1418_; lean_object* v___x_1420_; 
v___x_1418_ = lean_nat_add(v___y_1415_, v___y_1417_);
lean_dec(v___y_1417_);
lean_dec(v___y_1415_);
if (v_isShared_1411_ == 0)
{
lean_ctor_set(v___x_1410_, 4, v_r_1388_);
lean_ctor_set(v___x_1410_, 3, v_r_1404_);
lean_ctor_set(v___x_1410_, 2, v_v_1386_);
lean_ctor_set(v___x_1410_, 1, v_k_1385_);
lean_ctor_set(v___x_1410_, 0, v___x_1418_);
v___x_1420_ = v___x_1410_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v___x_1418_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v_k_1385_);
lean_ctor_set(v_reuseFailAlloc_1424_, 2, v_v_1386_);
lean_ctor_set(v_reuseFailAlloc_1424_, 3, v_r_1404_);
lean_ctor_set(v_reuseFailAlloc_1424_, 4, v_r_1388_);
v___x_1420_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
lean_object* v___x_1422_; 
if (v_isShared_1399_ == 0)
{
lean_ctor_set(v___x_1398_, 4, v___x_1420_);
lean_ctor_set(v___x_1398_, 3, v___y_1416_);
lean_ctor_set(v___x_1398_, 2, v_v_1402_);
lean_ctor_set(v___x_1398_, 1, v_k_1401_);
lean_ctor_set(v___x_1398_, 0, v___x_1413_);
v___x_1422_ = v___x_1398_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v___x_1413_);
lean_ctor_set(v_reuseFailAlloc_1423_, 1, v_k_1401_);
lean_ctor_set(v_reuseFailAlloc_1423_, 2, v_v_1402_);
lean_ctor_set(v_reuseFailAlloc_1423_, 3, v___y_1416_);
lean_ctor_set(v_reuseFailAlloc_1423_, 4, v___x_1420_);
v___x_1422_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
return v___x_1422_;
}
}
}
v___jp_1425_:
{
lean_object* v___x_1427_; lean_object* v___x_1429_; 
v___x_1427_ = lean_nat_add(v___x_1412_, v___y_1426_);
lean_dec(v___y_1426_);
lean_dec(v___x_1412_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_l_1403_);
lean_ctor_set(v___x_1378_, 3, v_impl_1381_);
lean_ctor_set(v___x_1378_, 0, v___x_1427_);
v___x_1429_ = v___x_1378_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1427_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1433_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1433_, 3, v_impl_1381_);
lean_ctor_set(v_reuseFailAlloc_1433_, 4, v_l_1403_);
v___x_1429_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
lean_object* v___x_1430_; 
v___x_1430_ = lean_nat_add(v___x_1382_, v_size_1405_);
if (lean_obj_tag(v_r_1404_) == 0)
{
lean_object* v_size_1431_; 
v_size_1431_ = lean_ctor_get(v_r_1404_, 0);
lean_inc(v_size_1431_);
v___y_1415_ = v___x_1430_;
v___y_1416_ = v___x_1429_;
v___y_1417_ = v_size_1431_;
goto v___jp_1414_;
}
else
{
lean_object* v___x_1432_; 
v___x_1432_ = lean_unsigned_to_nat(0u);
v___y_1415_ = v___x_1430_;
v___y_1416_ = v___x_1429_;
v___y_1417_ = v___x_1432_;
goto v___jp_1414_;
}
}
}
}
}
else
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1446_; 
lean_del_object(v___x_1378_);
v___x_1442_ = lean_nat_add(v___x_1382_, v_size_1383_);
v___x_1443_ = lean_nat_add(v___x_1442_, v_size_1384_);
lean_dec(v_size_1384_);
v___x_1444_ = lean_nat_add(v___x_1442_, v_size_1400_);
lean_dec(v___x_1442_);
lean_inc_ref(v_impl_1381_);
if (v_isShared_1399_ == 0)
{
lean_ctor_set(v___x_1398_, 4, v_l_1387_);
lean_ctor_set(v___x_1398_, 3, v_impl_1381_);
lean_ctor_set(v___x_1398_, 2, v_v_1374_);
lean_ctor_set(v___x_1398_, 1, v_k_1373_);
lean_ctor_set(v___x_1398_, 0, v___x_1444_);
v___x_1446_ = v___x_1398_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v___x_1444_);
lean_ctor_set(v_reuseFailAlloc_1459_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1459_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1459_, 3, v_impl_1381_);
lean_ctor_set(v_reuseFailAlloc_1459_, 4, v_l_1387_);
v___x_1446_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1453_; 
v_isSharedCheck_1453_ = !lean_is_exclusive(v_impl_1381_);
if (v_isSharedCheck_1453_ == 0)
{
lean_object* v_unused_1454_; lean_object* v_unused_1455_; lean_object* v_unused_1456_; lean_object* v_unused_1457_; lean_object* v_unused_1458_; 
v_unused_1454_ = lean_ctor_get(v_impl_1381_, 4);
lean_dec(v_unused_1454_);
v_unused_1455_ = lean_ctor_get(v_impl_1381_, 3);
lean_dec(v_unused_1455_);
v_unused_1456_ = lean_ctor_get(v_impl_1381_, 2);
lean_dec(v_unused_1456_);
v_unused_1457_ = lean_ctor_get(v_impl_1381_, 1);
lean_dec(v_unused_1457_);
v_unused_1458_ = lean_ctor_get(v_impl_1381_, 0);
lean_dec(v_unused_1458_);
v___x_1448_ = v_impl_1381_;
v_isShared_1449_ = v_isSharedCheck_1453_;
goto v_resetjp_1447_;
}
else
{
lean_dec(v_impl_1381_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1453_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
lean_object* v___x_1451_; 
if (v_isShared_1449_ == 0)
{
lean_ctor_set(v___x_1448_, 4, v_r_1388_);
lean_ctor_set(v___x_1448_, 3, v___x_1446_);
lean_ctor_set(v___x_1448_, 2, v_v_1386_);
lean_ctor_set(v___x_1448_, 1, v_k_1385_);
lean_ctor_set(v___x_1448_, 0, v___x_1443_);
v___x_1451_ = v___x_1448_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v___x_1443_);
lean_ctor_set(v_reuseFailAlloc_1452_, 1, v_k_1385_);
lean_ctor_set(v_reuseFailAlloc_1452_, 2, v_v_1386_);
lean_ctor_set(v_reuseFailAlloc_1452_, 3, v___x_1446_);
lean_ctor_set(v_reuseFailAlloc_1452_, 4, v_r_1388_);
v___x_1451_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
return v___x_1451_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1466_; lean_object* v___x_1467_; lean_object* v___x_1469_; 
v_size_1466_ = lean_ctor_get(v_impl_1381_, 0);
v___x_1467_ = lean_nat_add(v___x_1382_, v_size_1466_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 3, v_impl_1381_);
lean_ctor_set(v___x_1378_, 0, v___x_1467_);
v___x_1469_ = v___x_1378_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1467_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1470_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1470_, 3, v_impl_1381_);
lean_ctor_set(v_reuseFailAlloc_1470_, 4, v_r_1376_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
else
{
if (lean_obj_tag(v_r_1376_) == 0)
{
lean_object* v_l_1471_; 
v_l_1471_ = lean_ctor_get(v_r_1376_, 3);
lean_inc(v_l_1471_);
if (lean_obj_tag(v_l_1471_) == 0)
{
lean_object* v_r_1472_; 
v_r_1472_ = lean_ctor_get(v_r_1376_, 4);
lean_inc(v_r_1472_);
if (lean_obj_tag(v_r_1472_) == 0)
{
lean_object* v_size_1473_; lean_object* v_k_1474_; lean_object* v_v_1475_; lean_object* v___x_1477_; uint8_t v_isShared_1478_; uint8_t v_isSharedCheck_1488_; 
v_size_1473_ = lean_ctor_get(v_r_1376_, 0);
v_k_1474_ = lean_ctor_get(v_r_1376_, 1);
v_v_1475_ = lean_ctor_get(v_r_1376_, 2);
v_isSharedCheck_1488_ = !lean_is_exclusive(v_r_1376_);
if (v_isSharedCheck_1488_ == 0)
{
lean_object* v_unused_1489_; lean_object* v_unused_1490_; 
v_unused_1489_ = lean_ctor_get(v_r_1376_, 4);
lean_dec(v_unused_1489_);
v_unused_1490_ = lean_ctor_get(v_r_1376_, 3);
lean_dec(v_unused_1490_);
v___x_1477_ = v_r_1376_;
v_isShared_1478_ = v_isSharedCheck_1488_;
goto v_resetjp_1476_;
}
else
{
lean_inc(v_v_1475_);
lean_inc(v_k_1474_);
lean_inc(v_size_1473_);
lean_dec(v_r_1376_);
v___x_1477_ = lean_box(0);
v_isShared_1478_ = v_isSharedCheck_1488_;
goto v_resetjp_1476_;
}
v_resetjp_1476_:
{
lean_object* v_size_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1483_; 
v_size_1479_ = lean_ctor_get(v_l_1471_, 0);
v___x_1480_ = lean_nat_add(v___x_1382_, v_size_1473_);
lean_dec(v_size_1473_);
v___x_1481_ = lean_nat_add(v___x_1382_, v_size_1479_);
if (v_isShared_1478_ == 0)
{
lean_ctor_set(v___x_1477_, 4, v_l_1471_);
lean_ctor_set(v___x_1477_, 3, v_impl_1381_);
lean_ctor_set(v___x_1477_, 2, v_v_1374_);
lean_ctor_set(v___x_1477_, 1, v_k_1373_);
lean_ctor_set(v___x_1477_, 0, v___x_1481_);
v___x_1483_ = v___x_1477_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v___x_1481_);
lean_ctor_set(v_reuseFailAlloc_1487_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1487_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1487_, 3, v_impl_1381_);
lean_ctor_set(v_reuseFailAlloc_1487_, 4, v_l_1471_);
v___x_1483_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
lean_object* v___x_1485_; 
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_r_1472_);
lean_ctor_set(v___x_1378_, 3, v___x_1483_);
lean_ctor_set(v___x_1378_, 2, v_v_1475_);
lean_ctor_set(v___x_1378_, 1, v_k_1474_);
lean_ctor_set(v___x_1378_, 0, v___x_1480_);
v___x_1485_ = v___x_1378_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v___x_1480_);
lean_ctor_set(v_reuseFailAlloc_1486_, 1, v_k_1474_);
lean_ctor_set(v_reuseFailAlloc_1486_, 2, v_v_1475_);
lean_ctor_set(v_reuseFailAlloc_1486_, 3, v___x_1483_);
lean_ctor_set(v_reuseFailAlloc_1486_, 4, v_r_1472_);
v___x_1485_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
return v___x_1485_;
}
}
}
}
else
{
lean_object* v_k_1491_; lean_object* v_v_1492_; lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1515_; 
v_k_1491_ = lean_ctor_get(v_r_1376_, 1);
v_v_1492_ = lean_ctor_get(v_r_1376_, 2);
v_isSharedCheck_1515_ = !lean_is_exclusive(v_r_1376_);
if (v_isSharedCheck_1515_ == 0)
{
lean_object* v_unused_1516_; lean_object* v_unused_1517_; lean_object* v_unused_1518_; 
v_unused_1516_ = lean_ctor_get(v_r_1376_, 4);
lean_dec(v_unused_1516_);
v_unused_1517_ = lean_ctor_get(v_r_1376_, 3);
lean_dec(v_unused_1517_);
v_unused_1518_ = lean_ctor_get(v_r_1376_, 0);
lean_dec(v_unused_1518_);
v___x_1494_ = v_r_1376_;
v_isShared_1495_ = v_isSharedCheck_1515_;
goto v_resetjp_1493_;
}
else
{
lean_inc(v_v_1492_);
lean_inc(v_k_1491_);
lean_dec(v_r_1376_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1515_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v_k_1496_; lean_object* v_v_1497_; lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1511_; 
v_k_1496_ = lean_ctor_get(v_l_1471_, 1);
v_v_1497_ = lean_ctor_get(v_l_1471_, 2);
v_isSharedCheck_1511_ = !lean_is_exclusive(v_l_1471_);
if (v_isSharedCheck_1511_ == 0)
{
lean_object* v_unused_1512_; lean_object* v_unused_1513_; lean_object* v_unused_1514_; 
v_unused_1512_ = lean_ctor_get(v_l_1471_, 4);
lean_dec(v_unused_1512_);
v_unused_1513_ = lean_ctor_get(v_l_1471_, 3);
lean_dec(v_unused_1513_);
v_unused_1514_ = lean_ctor_get(v_l_1471_, 0);
lean_dec(v_unused_1514_);
v___x_1499_ = v_l_1471_;
v_isShared_1500_ = v_isSharedCheck_1511_;
goto v_resetjp_1498_;
}
else
{
lean_inc(v_v_1497_);
lean_inc(v_k_1496_);
lean_dec(v_l_1471_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1511_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
lean_object* v___x_1501_; lean_object* v___x_1503_; 
v___x_1501_ = lean_unsigned_to_nat(3u);
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 4, v_r_1472_);
lean_ctor_set(v___x_1499_, 3, v_r_1472_);
lean_ctor_set(v___x_1499_, 2, v_v_1374_);
lean_ctor_set(v___x_1499_, 1, v_k_1373_);
lean_ctor_set(v___x_1499_, 0, v___x_1382_);
v___x_1503_ = v___x_1499_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1382_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1510_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1510_, 3, v_r_1472_);
lean_ctor_set(v_reuseFailAlloc_1510_, 4, v_r_1472_);
v___x_1503_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
lean_object* v___x_1505_; 
if (v_isShared_1495_ == 0)
{
lean_ctor_set(v___x_1494_, 3, v_r_1472_);
lean_ctor_set(v___x_1494_, 0, v___x_1382_);
v___x_1505_ = v___x_1494_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___x_1382_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v_k_1491_);
lean_ctor_set(v_reuseFailAlloc_1509_, 2, v_v_1492_);
lean_ctor_set(v_reuseFailAlloc_1509_, 3, v_r_1472_);
lean_ctor_set(v_reuseFailAlloc_1509_, 4, v_r_1472_);
v___x_1505_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
lean_object* v___x_1507_; 
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v___x_1505_);
lean_ctor_set(v___x_1378_, 3, v___x_1503_);
lean_ctor_set(v___x_1378_, 2, v_v_1497_);
lean_ctor_set(v___x_1378_, 1, v_k_1496_);
lean_ctor_set(v___x_1378_, 0, v___x_1501_);
v___x_1507_ = v___x_1378_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v___x_1501_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_k_1496_);
lean_ctor_set(v_reuseFailAlloc_1508_, 2, v_v_1497_);
lean_ctor_set(v_reuseFailAlloc_1508_, 3, v___x_1503_);
lean_ctor_set(v_reuseFailAlloc_1508_, 4, v___x_1505_);
v___x_1507_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
return v___x_1507_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1519_; 
v_r_1519_ = lean_ctor_get(v_r_1376_, 4);
lean_inc(v_r_1519_);
if (lean_obj_tag(v_r_1519_) == 0)
{
lean_object* v_k_1520_; lean_object* v_v_1521_; lean_object* v___x_1523_; uint8_t v_isShared_1524_; uint8_t v_isSharedCheck_1532_; 
v_k_1520_ = lean_ctor_get(v_r_1376_, 1);
v_v_1521_ = lean_ctor_get(v_r_1376_, 2);
v_isSharedCheck_1532_ = !lean_is_exclusive(v_r_1376_);
if (v_isSharedCheck_1532_ == 0)
{
lean_object* v_unused_1533_; lean_object* v_unused_1534_; lean_object* v_unused_1535_; 
v_unused_1533_ = lean_ctor_get(v_r_1376_, 4);
lean_dec(v_unused_1533_);
v_unused_1534_ = lean_ctor_get(v_r_1376_, 3);
lean_dec(v_unused_1534_);
v_unused_1535_ = lean_ctor_get(v_r_1376_, 0);
lean_dec(v_unused_1535_);
v___x_1523_ = v_r_1376_;
v_isShared_1524_ = v_isSharedCheck_1532_;
goto v_resetjp_1522_;
}
else
{
lean_inc(v_v_1521_);
lean_inc(v_k_1520_);
lean_dec(v_r_1376_);
v___x_1523_ = lean_box(0);
v_isShared_1524_ = v_isSharedCheck_1532_;
goto v_resetjp_1522_;
}
v_resetjp_1522_:
{
lean_object* v___x_1525_; lean_object* v___x_1527_; 
v___x_1525_ = lean_unsigned_to_nat(3u);
if (v_isShared_1524_ == 0)
{
lean_ctor_set(v___x_1523_, 4, v_l_1471_);
lean_ctor_set(v___x_1523_, 2, v_v_1374_);
lean_ctor_set(v___x_1523_, 1, v_k_1373_);
lean_ctor_set(v___x_1523_, 0, v___x_1382_);
v___x_1527_ = v___x_1523_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1531_; 
v_reuseFailAlloc_1531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1531_, 0, v___x_1382_);
lean_ctor_set(v_reuseFailAlloc_1531_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1531_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1531_, 3, v_l_1471_);
lean_ctor_set(v_reuseFailAlloc_1531_, 4, v_l_1471_);
v___x_1527_ = v_reuseFailAlloc_1531_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
lean_object* v___x_1529_; 
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_r_1519_);
lean_ctor_set(v___x_1378_, 3, v___x_1527_);
lean_ctor_set(v___x_1378_, 2, v_v_1521_);
lean_ctor_set(v___x_1378_, 1, v_k_1520_);
lean_ctor_set(v___x_1378_, 0, v___x_1525_);
v___x_1529_ = v___x_1378_;
goto v_reusejp_1528_;
}
else
{
lean_object* v_reuseFailAlloc_1530_; 
v_reuseFailAlloc_1530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1530_, 0, v___x_1525_);
lean_ctor_set(v_reuseFailAlloc_1530_, 1, v_k_1520_);
lean_ctor_set(v_reuseFailAlloc_1530_, 2, v_v_1521_);
lean_ctor_set(v_reuseFailAlloc_1530_, 3, v___x_1527_);
lean_ctor_set(v_reuseFailAlloc_1530_, 4, v_r_1519_);
v___x_1529_ = v_reuseFailAlloc_1530_;
goto v_reusejp_1528_;
}
v_reusejp_1528_:
{
return v___x_1529_;
}
}
}
}
else
{
lean_object* v_size_1536_; lean_object* v_k_1537_; lean_object* v_v_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1549_; 
v_size_1536_ = lean_ctor_get(v_r_1376_, 0);
v_k_1537_ = lean_ctor_get(v_r_1376_, 1);
v_v_1538_ = lean_ctor_get(v_r_1376_, 2);
v_isSharedCheck_1549_ = !lean_is_exclusive(v_r_1376_);
if (v_isSharedCheck_1549_ == 0)
{
lean_object* v_unused_1550_; lean_object* v_unused_1551_; 
v_unused_1550_ = lean_ctor_get(v_r_1376_, 4);
lean_dec(v_unused_1550_);
v_unused_1551_ = lean_ctor_get(v_r_1376_, 3);
lean_dec(v_unused_1551_);
v___x_1540_ = v_r_1376_;
v_isShared_1541_ = v_isSharedCheck_1549_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_v_1538_);
lean_inc(v_k_1537_);
lean_inc(v_size_1536_);
lean_dec(v_r_1376_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1549_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v___x_1543_; 
if (v_isShared_1541_ == 0)
{
lean_ctor_set(v___x_1540_, 3, v_r_1519_);
v___x_1543_ = v___x_1540_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1548_; 
v_reuseFailAlloc_1548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1548_, 0, v_size_1536_);
lean_ctor_set(v_reuseFailAlloc_1548_, 1, v_k_1537_);
lean_ctor_set(v_reuseFailAlloc_1548_, 2, v_v_1538_);
lean_ctor_set(v_reuseFailAlloc_1548_, 3, v_r_1519_);
lean_ctor_set(v_reuseFailAlloc_1548_, 4, v_r_1519_);
v___x_1543_ = v_reuseFailAlloc_1548_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
lean_object* v___x_1544_; lean_object* v___x_1546_; 
v___x_1544_ = lean_unsigned_to_nat(2u);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v___x_1543_);
lean_ctor_set(v___x_1378_, 3, v_r_1519_);
lean_ctor_set(v___x_1378_, 0, v___x_1544_);
v___x_1546_ = v___x_1378_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v___x_1544_);
lean_ctor_set(v_reuseFailAlloc_1547_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1547_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1547_, 3, v_r_1519_);
lean_ctor_set(v_reuseFailAlloc_1547_, 4, v___x_1543_);
v___x_1546_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
return v___x_1546_;
}
}
}
}
}
}
else
{
lean_object* v___x_1553_; 
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 3, v_r_1376_);
lean_ctor_set(v___x_1378_, 0, v___x_1382_);
v___x_1553_ = v___x_1378_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v___x_1382_);
lean_ctor_set(v_reuseFailAlloc_1554_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1554_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1554_, 3, v_r_1376_);
lean_ctor_set(v_reuseFailAlloc_1554_, 4, v_r_1376_);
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
case 1:
{
lean_del_object(v___x_1378_);
lean_dec(v_v_1374_);
lean_dec(v_k_1373_);
if (lean_obj_tag(v_l_1375_) == 0)
{
if (lean_obj_tag(v_r_1376_) == 0)
{
lean_object* v_size_1555_; lean_object* v_k_1556_; lean_object* v_v_1557_; lean_object* v_l_1558_; lean_object* v_r_1559_; lean_object* v_size_1560_; lean_object* v_k_1561_; lean_object* v_v_1562_; lean_object* v_l_1563_; lean_object* v_r_1564_; lean_object* v___x_1565_; uint8_t v___x_1566_; 
v_size_1555_ = lean_ctor_get(v_l_1375_, 0);
v_k_1556_ = lean_ctor_get(v_l_1375_, 1);
v_v_1557_ = lean_ctor_get(v_l_1375_, 2);
v_l_1558_ = lean_ctor_get(v_l_1375_, 3);
v_r_1559_ = lean_ctor_get(v_l_1375_, 4);
lean_inc(v_r_1559_);
v_size_1560_ = lean_ctor_get(v_r_1376_, 0);
v_k_1561_ = lean_ctor_get(v_r_1376_, 1);
v_v_1562_ = lean_ctor_get(v_r_1376_, 2);
v_l_1563_ = lean_ctor_get(v_r_1376_, 3);
lean_inc(v_l_1563_);
v_r_1564_ = lean_ctor_get(v_r_1376_, 4);
v___x_1565_ = lean_unsigned_to_nat(1u);
v___x_1566_ = lean_nat_dec_lt(v_size_1555_, v_size_1560_);
if (v___x_1566_ == 0)
{
lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1702_; 
lean_inc(v_l_1558_);
lean_inc(v_v_1557_);
lean_inc(v_k_1556_);
v_isSharedCheck_1702_ = !lean_is_exclusive(v_l_1375_);
if (v_isSharedCheck_1702_ == 0)
{
lean_object* v_unused_1703_; lean_object* v_unused_1704_; lean_object* v_unused_1705_; lean_object* v_unused_1706_; lean_object* v_unused_1707_; 
v_unused_1703_ = lean_ctor_get(v_l_1375_, 4);
lean_dec(v_unused_1703_);
v_unused_1704_ = lean_ctor_get(v_l_1375_, 3);
lean_dec(v_unused_1704_);
v_unused_1705_ = lean_ctor_get(v_l_1375_, 2);
lean_dec(v_unused_1705_);
v_unused_1706_ = lean_ctor_get(v_l_1375_, 1);
lean_dec(v_unused_1706_);
v_unused_1707_ = lean_ctor_get(v_l_1375_, 0);
lean_dec(v_unused_1707_);
v___x_1568_ = v_l_1375_;
v_isShared_1569_ = v_isSharedCheck_1702_;
goto v_resetjp_1567_;
}
else
{
lean_dec(v_l_1375_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1702_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1570_; lean_object* v_tree_1571_; 
v___x_1570_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1556_, v_v_1557_, v_l_1558_, v_r_1559_);
v_tree_1571_ = lean_ctor_get(v___x_1570_, 2);
if (lean_obj_tag(v_tree_1571_) == 0)
{
lean_object* v_k_1572_; lean_object* v_v_1573_; lean_object* v_size_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; uint8_t v___x_1577_; 
lean_inc_ref(v_tree_1571_);
v_k_1572_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_k_1572_);
v_v_1573_ = lean_ctor_get(v___x_1570_, 1);
lean_inc(v_v_1573_);
lean_dec_ref(v___x_1570_);
v_size_1574_ = lean_ctor_get(v_tree_1571_, 0);
v___x_1575_ = lean_unsigned_to_nat(3u);
v___x_1576_ = lean_nat_mul(v___x_1575_, v_size_1574_);
v___x_1577_ = lean_nat_dec_lt(v___x_1576_, v_size_1560_);
lean_dec(v___x_1576_);
if (v___x_1577_ == 0)
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1581_; 
lean_dec(v_l_1563_);
v___x_1578_ = lean_nat_add(v___x_1565_, v_size_1574_);
v___x_1579_ = lean_nat_add(v___x_1578_, v_size_1560_);
lean_dec(v___x_1578_);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 4, v_r_1376_);
lean_ctor_set(v___x_1568_, 3, v_tree_1571_);
lean_ctor_set(v___x_1568_, 2, v_v_1573_);
lean_ctor_set(v___x_1568_, 1, v_k_1572_);
lean_ctor_set(v___x_1568_, 0, v___x_1579_);
v___x_1581_ = v___x_1568_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v___x_1579_);
lean_ctor_set(v_reuseFailAlloc_1582_, 1, v_k_1572_);
lean_ctor_set(v_reuseFailAlloc_1582_, 2, v_v_1573_);
lean_ctor_set(v_reuseFailAlloc_1582_, 3, v_tree_1571_);
lean_ctor_set(v_reuseFailAlloc_1582_, 4, v_r_1376_);
v___x_1581_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
return v___x_1581_;
}
}
else
{
lean_object* v___x_1584_; uint8_t v_isShared_1585_; uint8_t v_isSharedCheck_1637_; 
lean_inc(v_r_1564_);
lean_inc(v_v_1562_);
lean_inc(v_k_1561_);
lean_inc(v_size_1560_);
v_isSharedCheck_1637_ = !lean_is_exclusive(v_r_1376_);
if (v_isSharedCheck_1637_ == 0)
{
lean_object* v_unused_1638_; lean_object* v_unused_1639_; lean_object* v_unused_1640_; lean_object* v_unused_1641_; lean_object* v_unused_1642_; 
v_unused_1638_ = lean_ctor_get(v_r_1376_, 4);
lean_dec(v_unused_1638_);
v_unused_1639_ = lean_ctor_get(v_r_1376_, 3);
lean_dec(v_unused_1639_);
v_unused_1640_ = lean_ctor_get(v_r_1376_, 2);
lean_dec(v_unused_1640_);
v_unused_1641_ = lean_ctor_get(v_r_1376_, 1);
lean_dec(v_unused_1641_);
v_unused_1642_ = lean_ctor_get(v_r_1376_, 0);
lean_dec(v_unused_1642_);
v___x_1584_ = v_r_1376_;
v_isShared_1585_ = v_isSharedCheck_1637_;
goto v_resetjp_1583_;
}
else
{
lean_dec(v_r_1376_);
v___x_1584_ = lean_box(0);
v_isShared_1585_ = v_isSharedCheck_1637_;
goto v_resetjp_1583_;
}
v_resetjp_1583_:
{
lean_object* v_size_1586_; lean_object* v_k_1587_; lean_object* v_v_1588_; lean_object* v_l_1589_; lean_object* v_r_1590_; lean_object* v_size_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; 
v_size_1586_ = lean_ctor_get(v_l_1563_, 0);
v_k_1587_ = lean_ctor_get(v_l_1563_, 1);
v_v_1588_ = lean_ctor_get(v_l_1563_, 2);
v_l_1589_ = lean_ctor_get(v_l_1563_, 3);
v_r_1590_ = lean_ctor_get(v_l_1563_, 4);
v_size_1591_ = lean_ctor_get(v_r_1564_, 0);
v___x_1592_ = lean_unsigned_to_nat(2u);
v___x_1593_ = lean_nat_mul(v___x_1592_, v_size_1591_);
v___x_1594_ = lean_nat_dec_lt(v_size_1586_, v___x_1593_);
lean_dec(v___x_1593_);
if (v___x_1594_ == 0)
{
lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1622_; 
lean_inc(v_r_1590_);
lean_inc(v_l_1589_);
lean_inc(v_v_1588_);
lean_inc(v_k_1587_);
v_isSharedCheck_1622_ = !lean_is_exclusive(v_l_1563_);
if (v_isSharedCheck_1622_ == 0)
{
lean_object* v_unused_1623_; lean_object* v_unused_1624_; lean_object* v_unused_1625_; lean_object* v_unused_1626_; lean_object* v_unused_1627_; 
v_unused_1623_ = lean_ctor_get(v_l_1563_, 4);
lean_dec(v_unused_1623_);
v_unused_1624_ = lean_ctor_get(v_l_1563_, 3);
lean_dec(v_unused_1624_);
v_unused_1625_ = lean_ctor_get(v_l_1563_, 2);
lean_dec(v_unused_1625_);
v_unused_1626_ = lean_ctor_get(v_l_1563_, 1);
lean_dec(v_unused_1626_);
v_unused_1627_ = lean_ctor_get(v_l_1563_, 0);
lean_dec(v_unused_1627_);
v___x_1596_ = v_l_1563_;
v_isShared_1597_ = v_isSharedCheck_1622_;
goto v_resetjp_1595_;
}
else
{
lean_dec(v_l_1563_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1622_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___y_1601_; lean_object* v___y_1602_; lean_object* v___y_1603_; lean_object* v___y_1612_; 
v___x_1598_ = lean_nat_add(v___x_1565_, v_size_1574_);
v___x_1599_ = lean_nat_add(v___x_1598_, v_size_1560_);
lean_dec(v_size_1560_);
if (lean_obj_tag(v_l_1589_) == 0)
{
lean_object* v_size_1620_; 
v_size_1620_ = lean_ctor_get(v_l_1589_, 0);
lean_inc(v_size_1620_);
v___y_1612_ = v_size_1620_;
goto v___jp_1611_;
}
else
{
lean_object* v___x_1621_; 
v___x_1621_ = lean_unsigned_to_nat(0u);
v___y_1612_ = v___x_1621_;
goto v___jp_1611_;
}
v___jp_1600_:
{
lean_object* v___x_1604_; lean_object* v___x_1606_; 
v___x_1604_ = lean_nat_add(v___y_1602_, v___y_1603_);
lean_dec(v___y_1603_);
lean_dec(v___y_1602_);
if (v_isShared_1597_ == 0)
{
lean_ctor_set(v___x_1596_, 4, v_r_1564_);
lean_ctor_set(v___x_1596_, 3, v_r_1590_);
lean_ctor_set(v___x_1596_, 2, v_v_1562_);
lean_ctor_set(v___x_1596_, 1, v_k_1561_);
lean_ctor_set(v___x_1596_, 0, v___x_1604_);
v___x_1606_ = v___x_1596_;
goto v_reusejp_1605_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v___x_1604_);
lean_ctor_set(v_reuseFailAlloc_1610_, 1, v_k_1561_);
lean_ctor_set(v_reuseFailAlloc_1610_, 2, v_v_1562_);
lean_ctor_set(v_reuseFailAlloc_1610_, 3, v_r_1590_);
lean_ctor_set(v_reuseFailAlloc_1610_, 4, v_r_1564_);
v___x_1606_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1605_;
}
v_reusejp_1605_:
{
lean_object* v___x_1608_; 
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 4, v___x_1606_);
lean_ctor_set(v___x_1584_, 3, v___y_1601_);
lean_ctor_set(v___x_1584_, 2, v_v_1588_);
lean_ctor_set(v___x_1584_, 1, v_k_1587_);
lean_ctor_set(v___x_1584_, 0, v___x_1599_);
v___x_1608_ = v___x_1584_;
goto v_reusejp_1607_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v___x_1599_);
lean_ctor_set(v_reuseFailAlloc_1609_, 1, v_k_1587_);
lean_ctor_set(v_reuseFailAlloc_1609_, 2, v_v_1588_);
lean_ctor_set(v_reuseFailAlloc_1609_, 3, v___y_1601_);
lean_ctor_set(v_reuseFailAlloc_1609_, 4, v___x_1606_);
v___x_1608_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1607_;
}
v_reusejp_1607_:
{
return v___x_1608_;
}
}
}
v___jp_1611_:
{
lean_object* v___x_1613_; lean_object* v___x_1615_; 
v___x_1613_ = lean_nat_add(v___x_1598_, v___y_1612_);
lean_dec(v___y_1612_);
lean_dec(v___x_1598_);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 4, v_l_1589_);
lean_ctor_set(v___x_1568_, 3, v_tree_1571_);
lean_ctor_set(v___x_1568_, 2, v_v_1573_);
lean_ctor_set(v___x_1568_, 1, v_k_1572_);
lean_ctor_set(v___x_1568_, 0, v___x_1613_);
v___x_1615_ = v___x_1568_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v___x_1613_);
lean_ctor_set(v_reuseFailAlloc_1619_, 1, v_k_1572_);
lean_ctor_set(v_reuseFailAlloc_1619_, 2, v_v_1573_);
lean_ctor_set(v_reuseFailAlloc_1619_, 3, v_tree_1571_);
lean_ctor_set(v_reuseFailAlloc_1619_, 4, v_l_1589_);
v___x_1615_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
lean_object* v___x_1616_; 
v___x_1616_ = lean_nat_add(v___x_1565_, v_size_1591_);
if (lean_obj_tag(v_r_1590_) == 0)
{
lean_object* v_size_1617_; 
v_size_1617_ = lean_ctor_get(v_r_1590_, 0);
lean_inc(v_size_1617_);
v___y_1601_ = v___x_1615_;
v___y_1602_ = v___x_1616_;
v___y_1603_ = v_size_1617_;
goto v___jp_1600_;
}
else
{
lean_object* v___x_1618_; 
v___x_1618_ = lean_unsigned_to_nat(0u);
v___y_1601_ = v___x_1615_;
v___y_1602_ = v___x_1616_;
v___y_1603_ = v___x_1618_;
goto v___jp_1600_;
}
}
}
}
}
else
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1632_; 
v___x_1628_ = lean_nat_add(v___x_1565_, v_size_1574_);
v___x_1629_ = lean_nat_add(v___x_1628_, v_size_1560_);
lean_dec(v_size_1560_);
v___x_1630_ = lean_nat_add(v___x_1628_, v_size_1586_);
lean_dec(v___x_1628_);
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 4, v_l_1563_);
lean_ctor_set(v___x_1584_, 3, v_tree_1571_);
lean_ctor_set(v___x_1584_, 2, v_v_1573_);
lean_ctor_set(v___x_1584_, 1, v_k_1572_);
lean_ctor_set(v___x_1584_, 0, v___x_1630_);
v___x_1632_ = v___x_1584_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v___x_1630_);
lean_ctor_set(v_reuseFailAlloc_1636_, 1, v_k_1572_);
lean_ctor_set(v_reuseFailAlloc_1636_, 2, v_v_1573_);
lean_ctor_set(v_reuseFailAlloc_1636_, 3, v_tree_1571_);
lean_ctor_set(v_reuseFailAlloc_1636_, 4, v_l_1563_);
v___x_1632_ = v_reuseFailAlloc_1636_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
lean_object* v___x_1634_; 
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 4, v_r_1564_);
lean_ctor_set(v___x_1568_, 3, v___x_1632_);
lean_ctor_set(v___x_1568_, 2, v_v_1562_);
lean_ctor_set(v___x_1568_, 1, v_k_1561_);
lean_ctor_set(v___x_1568_, 0, v___x_1629_);
v___x_1634_ = v___x_1568_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v___x_1629_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v_k_1561_);
lean_ctor_set(v_reuseFailAlloc_1635_, 2, v_v_1562_);
lean_ctor_set(v_reuseFailAlloc_1635_, 3, v___x_1632_);
lean_ctor_set(v_reuseFailAlloc_1635_, 4, v_r_1564_);
v___x_1634_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
return v___x_1634_;
}
}
}
}
}
}
else
{
lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1696_; 
lean_inc(v_r_1564_);
lean_inc(v_v_1562_);
lean_inc(v_k_1561_);
lean_inc(v_size_1560_);
v_isSharedCheck_1696_ = !lean_is_exclusive(v_r_1376_);
if (v_isSharedCheck_1696_ == 0)
{
lean_object* v_unused_1697_; lean_object* v_unused_1698_; lean_object* v_unused_1699_; lean_object* v_unused_1700_; lean_object* v_unused_1701_; 
v_unused_1697_ = lean_ctor_get(v_r_1376_, 4);
lean_dec(v_unused_1697_);
v_unused_1698_ = lean_ctor_get(v_r_1376_, 3);
lean_dec(v_unused_1698_);
v_unused_1699_ = lean_ctor_get(v_r_1376_, 2);
lean_dec(v_unused_1699_);
v_unused_1700_ = lean_ctor_get(v_r_1376_, 1);
lean_dec(v_unused_1700_);
v_unused_1701_ = lean_ctor_get(v_r_1376_, 0);
lean_dec(v_unused_1701_);
v___x_1644_ = v_r_1376_;
v_isShared_1645_ = v_isSharedCheck_1696_;
goto v_resetjp_1643_;
}
else
{
lean_dec(v_r_1376_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1696_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
if (lean_obj_tag(v_l_1563_) == 0)
{
if (lean_obj_tag(v_r_1564_) == 0)
{
lean_object* v_k_1646_; lean_object* v_v_1647_; lean_object* v_size_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1652_; 
lean_inc(v_tree_1571_);
v_k_1646_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_k_1646_);
v_v_1647_ = lean_ctor_get(v___x_1570_, 1);
lean_inc(v_v_1647_);
lean_dec_ref(v___x_1570_);
v_size_1648_ = lean_ctor_get(v_l_1563_, 0);
v___x_1649_ = lean_nat_add(v___x_1565_, v_size_1560_);
lean_dec(v_size_1560_);
v___x_1650_ = lean_nat_add(v___x_1565_, v_size_1648_);
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 4, v_l_1563_);
lean_ctor_set(v___x_1644_, 3, v_tree_1571_);
lean_ctor_set(v___x_1644_, 2, v_v_1647_);
lean_ctor_set(v___x_1644_, 1, v_k_1646_);
lean_ctor_set(v___x_1644_, 0, v___x_1650_);
v___x_1652_ = v___x_1644_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1650_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v_k_1646_);
lean_ctor_set(v_reuseFailAlloc_1656_, 2, v_v_1647_);
lean_ctor_set(v_reuseFailAlloc_1656_, 3, v_tree_1571_);
lean_ctor_set(v_reuseFailAlloc_1656_, 4, v_l_1563_);
v___x_1652_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_object* v___x_1654_; 
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 4, v_r_1564_);
lean_ctor_set(v___x_1568_, 3, v___x_1652_);
lean_ctor_set(v___x_1568_, 2, v_v_1562_);
lean_ctor_set(v___x_1568_, 1, v_k_1561_);
lean_ctor_set(v___x_1568_, 0, v___x_1649_);
v___x_1654_ = v___x_1568_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v___x_1649_);
lean_ctor_set(v_reuseFailAlloc_1655_, 1, v_k_1561_);
lean_ctor_set(v_reuseFailAlloc_1655_, 2, v_v_1562_);
lean_ctor_set(v_reuseFailAlloc_1655_, 3, v___x_1652_);
lean_ctor_set(v_reuseFailAlloc_1655_, 4, v_r_1564_);
v___x_1654_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1653_;
}
v_reusejp_1653_:
{
return v___x_1654_;
}
}
}
else
{
lean_object* v_k_1657_; lean_object* v_v_1658_; lean_object* v_k_1659_; lean_object* v_v_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1674_; 
lean_dec(v_size_1560_);
v_k_1657_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_k_1657_);
v_v_1658_ = lean_ctor_get(v___x_1570_, 1);
lean_inc(v_v_1658_);
lean_dec_ref(v___x_1570_);
v_k_1659_ = lean_ctor_get(v_l_1563_, 1);
v_v_1660_ = lean_ctor_get(v_l_1563_, 2);
v_isSharedCheck_1674_ = !lean_is_exclusive(v_l_1563_);
if (v_isSharedCheck_1674_ == 0)
{
lean_object* v_unused_1675_; lean_object* v_unused_1676_; lean_object* v_unused_1677_; 
v_unused_1675_ = lean_ctor_get(v_l_1563_, 4);
lean_dec(v_unused_1675_);
v_unused_1676_ = lean_ctor_get(v_l_1563_, 3);
lean_dec(v_unused_1676_);
v_unused_1677_ = lean_ctor_get(v_l_1563_, 0);
lean_dec(v_unused_1677_);
v___x_1662_ = v_l_1563_;
v_isShared_1663_ = v_isSharedCheck_1674_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_v_1660_);
lean_inc(v_k_1659_);
lean_dec(v_l_1563_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1674_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
lean_object* v___x_1664_; lean_object* v___x_1666_; 
v___x_1664_ = lean_unsigned_to_nat(3u);
if (v_isShared_1663_ == 0)
{
lean_ctor_set(v___x_1662_, 4, v_r_1564_);
lean_ctor_set(v___x_1662_, 3, v_r_1564_);
lean_ctor_set(v___x_1662_, 2, v_v_1658_);
lean_ctor_set(v___x_1662_, 1, v_k_1657_);
lean_ctor_set(v___x_1662_, 0, v___x_1565_);
v___x_1666_ = v___x_1662_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v___x_1565_);
lean_ctor_set(v_reuseFailAlloc_1673_, 1, v_k_1657_);
lean_ctor_set(v_reuseFailAlloc_1673_, 2, v_v_1658_);
lean_ctor_set(v_reuseFailAlloc_1673_, 3, v_r_1564_);
lean_ctor_set(v_reuseFailAlloc_1673_, 4, v_r_1564_);
v___x_1666_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
lean_object* v___x_1668_; 
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 3, v_r_1564_);
lean_ctor_set(v___x_1644_, 0, v___x_1565_);
v___x_1668_ = v___x_1644_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v___x_1565_);
lean_ctor_set(v_reuseFailAlloc_1672_, 1, v_k_1561_);
lean_ctor_set(v_reuseFailAlloc_1672_, 2, v_v_1562_);
lean_ctor_set(v_reuseFailAlloc_1672_, 3, v_r_1564_);
lean_ctor_set(v_reuseFailAlloc_1672_, 4, v_r_1564_);
v___x_1668_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
lean_object* v___x_1670_; 
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 4, v___x_1668_);
lean_ctor_set(v___x_1568_, 3, v___x_1666_);
lean_ctor_set(v___x_1568_, 2, v_v_1660_);
lean_ctor_set(v___x_1568_, 1, v_k_1659_);
lean_ctor_set(v___x_1568_, 0, v___x_1664_);
v___x_1670_ = v___x_1568_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1664_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_k_1659_);
lean_ctor_set(v_reuseFailAlloc_1671_, 2, v_v_1660_);
lean_ctor_set(v_reuseFailAlloc_1671_, 3, v___x_1666_);
lean_ctor_set(v_reuseFailAlloc_1671_, 4, v___x_1668_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_1564_) == 0)
{
lean_object* v_k_1678_; lean_object* v_v_1679_; lean_object* v___x_1680_; lean_object* v___x_1682_; 
lean_dec(v_size_1560_);
v_k_1678_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_k_1678_);
v_v_1679_ = lean_ctor_get(v___x_1570_, 1);
lean_inc(v_v_1679_);
lean_dec_ref(v___x_1570_);
v___x_1680_ = lean_unsigned_to_nat(3u);
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 4, v_l_1563_);
lean_ctor_set(v___x_1644_, 2, v_v_1679_);
lean_ctor_set(v___x_1644_, 1, v_k_1678_);
lean_ctor_set(v___x_1644_, 0, v___x_1565_);
v___x_1682_ = v___x_1644_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v___x_1565_);
lean_ctor_set(v_reuseFailAlloc_1686_, 1, v_k_1678_);
lean_ctor_set(v_reuseFailAlloc_1686_, 2, v_v_1679_);
lean_ctor_set(v_reuseFailAlloc_1686_, 3, v_l_1563_);
lean_ctor_set(v_reuseFailAlloc_1686_, 4, v_l_1563_);
v___x_1682_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
lean_object* v___x_1684_; 
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 4, v_r_1564_);
lean_ctor_set(v___x_1568_, 3, v___x_1682_);
lean_ctor_set(v___x_1568_, 2, v_v_1562_);
lean_ctor_set(v___x_1568_, 1, v_k_1561_);
lean_ctor_set(v___x_1568_, 0, v___x_1680_);
v___x_1684_ = v___x_1568_;
goto v_reusejp_1683_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v___x_1680_);
lean_ctor_set(v_reuseFailAlloc_1685_, 1, v_k_1561_);
lean_ctor_set(v_reuseFailAlloc_1685_, 2, v_v_1562_);
lean_ctor_set(v_reuseFailAlloc_1685_, 3, v___x_1682_);
lean_ctor_set(v_reuseFailAlloc_1685_, 4, v_r_1564_);
v___x_1684_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1683_;
}
v_reusejp_1683_:
{
return v___x_1684_;
}
}
}
else
{
lean_object* v_k_1687_; lean_object* v_v_1688_; lean_object* v___x_1690_; 
v_k_1687_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_k_1687_);
v_v_1688_ = lean_ctor_get(v___x_1570_, 1);
lean_inc(v_v_1688_);
lean_dec_ref(v___x_1570_);
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 3, v_r_1564_);
v___x_1690_ = v___x_1644_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v_size_1560_);
lean_ctor_set(v_reuseFailAlloc_1695_, 1, v_k_1561_);
lean_ctor_set(v_reuseFailAlloc_1695_, 2, v_v_1562_);
lean_ctor_set(v_reuseFailAlloc_1695_, 3, v_r_1564_);
lean_ctor_set(v_reuseFailAlloc_1695_, 4, v_r_1564_);
v___x_1690_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
lean_object* v___x_1691_; lean_object* v___x_1693_; 
v___x_1691_ = lean_unsigned_to_nat(2u);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 4, v___x_1690_);
lean_ctor_set(v___x_1568_, 3, v_r_1564_);
lean_ctor_set(v___x_1568_, 2, v_v_1688_);
lean_ctor_set(v___x_1568_, 1, v_k_1687_);
lean_ctor_set(v___x_1568_, 0, v___x_1691_);
v___x_1693_ = v___x_1568_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v___x_1691_);
lean_ctor_set(v_reuseFailAlloc_1694_, 1, v_k_1687_);
lean_ctor_set(v_reuseFailAlloc_1694_, 2, v_v_1688_);
lean_ctor_set(v_reuseFailAlloc_1694_, 3, v_r_1564_);
lean_ctor_set(v_reuseFailAlloc_1694_, 4, v___x_1690_);
v___x_1693_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
return v___x_1693_;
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
lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1860_; 
lean_inc(v_r_1564_);
lean_inc(v_v_1562_);
lean_inc(v_k_1561_);
v_isSharedCheck_1860_ = !lean_is_exclusive(v_r_1376_);
if (v_isSharedCheck_1860_ == 0)
{
lean_object* v_unused_1861_; lean_object* v_unused_1862_; lean_object* v_unused_1863_; lean_object* v_unused_1864_; lean_object* v_unused_1865_; 
v_unused_1861_ = lean_ctor_get(v_r_1376_, 4);
lean_dec(v_unused_1861_);
v_unused_1862_ = lean_ctor_get(v_r_1376_, 3);
lean_dec(v_unused_1862_);
v_unused_1863_ = lean_ctor_get(v_r_1376_, 2);
lean_dec(v_unused_1863_);
v_unused_1864_ = lean_ctor_get(v_r_1376_, 1);
lean_dec(v_unused_1864_);
v_unused_1865_ = lean_ctor_get(v_r_1376_, 0);
lean_dec(v_unused_1865_);
v___x_1709_ = v_r_1376_;
v_isShared_1710_ = v_isSharedCheck_1860_;
goto v_resetjp_1708_;
}
else
{
lean_dec(v_r_1376_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1860_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v___x_1711_; lean_object* v_tree_1712_; 
v___x_1711_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1561_, v_v_1562_, v_l_1563_, v_r_1564_);
v_tree_1712_ = lean_ctor_get(v___x_1711_, 2);
lean_inc(v_tree_1712_);
if (lean_obj_tag(v_tree_1712_) == 0)
{
lean_object* v_k_1713_; lean_object* v_v_1714_; lean_object* v_size_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; uint8_t v___x_1718_; 
v_k_1713_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_k_1713_);
v_v_1714_ = lean_ctor_get(v___x_1711_, 1);
lean_inc(v_v_1714_);
lean_dec_ref(v___x_1711_);
v_size_1715_ = lean_ctor_get(v_tree_1712_, 0);
v___x_1716_ = lean_unsigned_to_nat(3u);
v___x_1717_ = lean_nat_mul(v___x_1716_, v_size_1715_);
v___x_1718_ = lean_nat_dec_lt(v___x_1717_, v_size_1555_);
lean_dec(v___x_1717_);
if (v___x_1718_ == 0)
{
lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1722_; 
lean_dec(v_r_1559_);
v___x_1719_ = lean_nat_add(v___x_1565_, v_size_1555_);
v___x_1720_ = lean_nat_add(v___x_1719_, v_size_1715_);
lean_dec(v___x_1719_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_tree_1712_);
lean_ctor_set(v___x_1709_, 3, v_l_1375_);
lean_ctor_set(v___x_1709_, 2, v_v_1714_);
lean_ctor_set(v___x_1709_, 1, v_k_1713_);
lean_ctor_set(v___x_1709_, 0, v___x_1720_);
v___x_1722_ = v___x_1709_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v___x_1720_);
lean_ctor_set(v_reuseFailAlloc_1723_, 1, v_k_1713_);
lean_ctor_set(v_reuseFailAlloc_1723_, 2, v_v_1714_);
lean_ctor_set(v_reuseFailAlloc_1723_, 3, v_l_1375_);
lean_ctor_set(v_reuseFailAlloc_1723_, 4, v_tree_1712_);
v___x_1722_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
return v___x_1722_;
}
}
else
{
lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1789_; 
lean_inc(v_l_1558_);
lean_inc(v_v_1557_);
lean_inc(v_k_1556_);
lean_inc(v_size_1555_);
v_isSharedCheck_1789_ = !lean_is_exclusive(v_l_1375_);
if (v_isSharedCheck_1789_ == 0)
{
lean_object* v_unused_1790_; lean_object* v_unused_1791_; lean_object* v_unused_1792_; lean_object* v_unused_1793_; lean_object* v_unused_1794_; 
v_unused_1790_ = lean_ctor_get(v_l_1375_, 4);
lean_dec(v_unused_1790_);
v_unused_1791_ = lean_ctor_get(v_l_1375_, 3);
lean_dec(v_unused_1791_);
v_unused_1792_ = lean_ctor_get(v_l_1375_, 2);
lean_dec(v_unused_1792_);
v_unused_1793_ = lean_ctor_get(v_l_1375_, 1);
lean_dec(v_unused_1793_);
v_unused_1794_ = lean_ctor_get(v_l_1375_, 0);
lean_dec(v_unused_1794_);
v___x_1725_ = v_l_1375_;
v_isShared_1726_ = v_isSharedCheck_1789_;
goto v_resetjp_1724_;
}
else
{
lean_dec(v_l_1375_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1789_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
lean_object* v_size_1727_; lean_object* v_size_1728_; lean_object* v_k_1729_; lean_object* v_v_1730_; lean_object* v_l_1731_; lean_object* v_r_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; uint8_t v___x_1735_; 
v_size_1727_ = lean_ctor_get(v_l_1558_, 0);
v_size_1728_ = lean_ctor_get(v_r_1559_, 0);
v_k_1729_ = lean_ctor_get(v_r_1559_, 1);
v_v_1730_ = lean_ctor_get(v_r_1559_, 2);
v_l_1731_ = lean_ctor_get(v_r_1559_, 3);
v_r_1732_ = lean_ctor_get(v_r_1559_, 4);
v___x_1733_ = lean_unsigned_to_nat(2u);
v___x_1734_ = lean_nat_mul(v___x_1733_, v_size_1727_);
v___x_1735_ = lean_nat_dec_lt(v_size_1728_, v___x_1734_);
lean_dec(v___x_1734_);
if (v___x_1735_ == 0)
{
lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1773_; 
lean_inc(v_r_1732_);
lean_inc(v_l_1731_);
lean_inc(v_v_1730_);
lean_inc(v_k_1729_);
lean_del_object(v___x_1725_);
v_isSharedCheck_1773_ = !lean_is_exclusive(v_r_1559_);
if (v_isSharedCheck_1773_ == 0)
{
lean_object* v_unused_1774_; lean_object* v_unused_1775_; lean_object* v_unused_1776_; lean_object* v_unused_1777_; lean_object* v_unused_1778_; 
v_unused_1774_ = lean_ctor_get(v_r_1559_, 4);
lean_dec(v_unused_1774_);
v_unused_1775_ = lean_ctor_get(v_r_1559_, 3);
lean_dec(v_unused_1775_);
v_unused_1776_ = lean_ctor_get(v_r_1559_, 2);
lean_dec(v_unused_1776_);
v_unused_1777_ = lean_ctor_get(v_r_1559_, 1);
lean_dec(v_unused_1777_);
v_unused_1778_ = lean_ctor_get(v_r_1559_, 0);
lean_dec(v_unused_1778_);
v___x_1737_ = v_r_1559_;
v_isShared_1738_ = v_isSharedCheck_1773_;
goto v_resetjp_1736_;
}
else
{
lean_dec(v_r_1559_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1773_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___y_1742_; lean_object* v___y_1743_; lean_object* v___y_1744_; lean_object* v___x_1761_; lean_object* v___y_1763_; 
v___x_1739_ = lean_nat_add(v___x_1565_, v_size_1555_);
lean_dec(v_size_1555_);
v___x_1740_ = lean_nat_add(v___x_1739_, v_size_1715_);
lean_dec(v___x_1739_);
v___x_1761_ = lean_nat_add(v___x_1565_, v_size_1727_);
if (lean_obj_tag(v_l_1731_) == 0)
{
lean_object* v_size_1771_; 
v_size_1771_ = lean_ctor_get(v_l_1731_, 0);
lean_inc(v_size_1771_);
v___y_1763_ = v_size_1771_;
goto v___jp_1762_;
}
else
{
lean_object* v___x_1772_; 
v___x_1772_ = lean_unsigned_to_nat(0u);
v___y_1763_ = v___x_1772_;
goto v___jp_1762_;
}
v___jp_1741_:
{
lean_object* v___x_1745_; lean_object* v___x_1747_; 
v___x_1745_ = lean_nat_add(v___y_1743_, v___y_1744_);
lean_dec(v___y_1744_);
lean_dec(v___y_1743_);
lean_inc_ref(v_tree_1712_);
if (v_isShared_1738_ == 0)
{
lean_ctor_set(v___x_1737_, 4, v_tree_1712_);
lean_ctor_set(v___x_1737_, 3, v_r_1732_);
lean_ctor_set(v___x_1737_, 2, v_v_1714_);
lean_ctor_set(v___x_1737_, 1, v_k_1713_);
lean_ctor_set(v___x_1737_, 0, v___x_1745_);
v___x_1747_ = v___x_1737_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v___x_1745_);
lean_ctor_set(v_reuseFailAlloc_1760_, 1, v_k_1713_);
lean_ctor_set(v_reuseFailAlloc_1760_, 2, v_v_1714_);
lean_ctor_set(v_reuseFailAlloc_1760_, 3, v_r_1732_);
lean_ctor_set(v_reuseFailAlloc_1760_, 4, v_tree_1712_);
v___x_1747_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
lean_object* v___x_1749_; uint8_t v_isShared_1750_; uint8_t v_isSharedCheck_1754_; 
v_isSharedCheck_1754_ = !lean_is_exclusive(v_tree_1712_);
if (v_isSharedCheck_1754_ == 0)
{
lean_object* v_unused_1755_; lean_object* v_unused_1756_; lean_object* v_unused_1757_; lean_object* v_unused_1758_; lean_object* v_unused_1759_; 
v_unused_1755_ = lean_ctor_get(v_tree_1712_, 4);
lean_dec(v_unused_1755_);
v_unused_1756_ = lean_ctor_get(v_tree_1712_, 3);
lean_dec(v_unused_1756_);
v_unused_1757_ = lean_ctor_get(v_tree_1712_, 2);
lean_dec(v_unused_1757_);
v_unused_1758_ = lean_ctor_get(v_tree_1712_, 1);
lean_dec(v_unused_1758_);
v_unused_1759_ = lean_ctor_get(v_tree_1712_, 0);
lean_dec(v_unused_1759_);
v___x_1749_ = v_tree_1712_;
v_isShared_1750_ = v_isSharedCheck_1754_;
goto v_resetjp_1748_;
}
else
{
lean_dec(v_tree_1712_);
v___x_1749_ = lean_box(0);
v_isShared_1750_ = v_isSharedCheck_1754_;
goto v_resetjp_1748_;
}
v_resetjp_1748_:
{
lean_object* v___x_1752_; 
if (v_isShared_1750_ == 0)
{
lean_ctor_set(v___x_1749_, 4, v___x_1747_);
lean_ctor_set(v___x_1749_, 3, v___y_1742_);
lean_ctor_set(v___x_1749_, 2, v_v_1730_);
lean_ctor_set(v___x_1749_, 1, v_k_1729_);
lean_ctor_set(v___x_1749_, 0, v___x_1740_);
v___x_1752_ = v___x_1749_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1753_; 
v_reuseFailAlloc_1753_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1753_, 0, v___x_1740_);
lean_ctor_set(v_reuseFailAlloc_1753_, 1, v_k_1729_);
lean_ctor_set(v_reuseFailAlloc_1753_, 2, v_v_1730_);
lean_ctor_set(v_reuseFailAlloc_1753_, 3, v___y_1742_);
lean_ctor_set(v_reuseFailAlloc_1753_, 4, v___x_1747_);
v___x_1752_ = v_reuseFailAlloc_1753_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
return v___x_1752_;
}
}
}
}
v___jp_1762_:
{
lean_object* v___x_1764_; lean_object* v___x_1766_; 
v___x_1764_ = lean_nat_add(v___x_1761_, v___y_1763_);
lean_dec(v___y_1763_);
lean_dec(v___x_1761_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_l_1731_);
lean_ctor_set(v___x_1709_, 3, v_l_1558_);
lean_ctor_set(v___x_1709_, 2, v_v_1557_);
lean_ctor_set(v___x_1709_, 1, v_k_1556_);
lean_ctor_set(v___x_1709_, 0, v___x_1764_);
v___x_1766_ = v___x_1709_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v___x_1764_);
lean_ctor_set(v_reuseFailAlloc_1770_, 1, v_k_1556_);
lean_ctor_set(v_reuseFailAlloc_1770_, 2, v_v_1557_);
lean_ctor_set(v_reuseFailAlloc_1770_, 3, v_l_1558_);
lean_ctor_set(v_reuseFailAlloc_1770_, 4, v_l_1731_);
v___x_1766_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
lean_object* v___x_1767_; 
v___x_1767_ = lean_nat_add(v___x_1565_, v_size_1715_);
if (lean_obj_tag(v_r_1732_) == 0)
{
lean_object* v_size_1768_; 
v_size_1768_ = lean_ctor_get(v_r_1732_, 0);
lean_inc(v_size_1768_);
v___y_1742_ = v___x_1766_;
v___y_1743_ = v___x_1767_;
v___y_1744_ = v_size_1768_;
goto v___jp_1741_;
}
else
{
lean_object* v___x_1769_; 
v___x_1769_ = lean_unsigned_to_nat(0u);
v___y_1742_ = v___x_1766_;
v___y_1743_ = v___x_1767_;
v___y_1744_ = v___x_1769_;
goto v___jp_1741_;
}
}
}
}
}
else
{
lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1784_; 
v___x_1779_ = lean_nat_add(v___x_1565_, v_size_1555_);
lean_dec(v_size_1555_);
v___x_1780_ = lean_nat_add(v___x_1779_, v_size_1715_);
lean_dec(v___x_1779_);
v___x_1781_ = lean_nat_add(v___x_1565_, v_size_1715_);
v___x_1782_ = lean_nat_add(v___x_1781_, v_size_1728_);
lean_dec(v___x_1781_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_tree_1712_);
lean_ctor_set(v___x_1709_, 3, v_r_1559_);
lean_ctor_set(v___x_1709_, 2, v_v_1714_);
lean_ctor_set(v___x_1709_, 1, v_k_1713_);
lean_ctor_set(v___x_1709_, 0, v___x_1782_);
v___x_1784_ = v___x_1709_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v___x_1782_);
lean_ctor_set(v_reuseFailAlloc_1788_, 1, v_k_1713_);
lean_ctor_set(v_reuseFailAlloc_1788_, 2, v_v_1714_);
lean_ctor_set(v_reuseFailAlloc_1788_, 3, v_r_1559_);
lean_ctor_set(v_reuseFailAlloc_1788_, 4, v_tree_1712_);
v___x_1784_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
lean_object* v___x_1786_; 
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 4, v___x_1784_);
lean_ctor_set(v___x_1725_, 0, v___x_1780_);
v___x_1786_ = v___x_1725_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v___x_1780_);
lean_ctor_set(v_reuseFailAlloc_1787_, 1, v_k_1556_);
lean_ctor_set(v_reuseFailAlloc_1787_, 2, v_v_1557_);
lean_ctor_set(v_reuseFailAlloc_1787_, 3, v_l_1558_);
lean_ctor_set(v_reuseFailAlloc_1787_, 4, v___x_1784_);
v___x_1786_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
return v___x_1786_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_1558_) == 0)
{
lean_object* v___x_1796_; uint8_t v_isShared_1797_; uint8_t v_isSharedCheck_1818_; 
lean_inc_ref(v_l_1558_);
lean_inc(v_v_1557_);
lean_inc(v_k_1556_);
lean_inc(v_size_1555_);
v_isSharedCheck_1818_ = !lean_is_exclusive(v_l_1375_);
if (v_isSharedCheck_1818_ == 0)
{
lean_object* v_unused_1819_; lean_object* v_unused_1820_; lean_object* v_unused_1821_; lean_object* v_unused_1822_; lean_object* v_unused_1823_; 
v_unused_1819_ = lean_ctor_get(v_l_1375_, 4);
lean_dec(v_unused_1819_);
v_unused_1820_ = lean_ctor_get(v_l_1375_, 3);
lean_dec(v_unused_1820_);
v_unused_1821_ = lean_ctor_get(v_l_1375_, 2);
lean_dec(v_unused_1821_);
v_unused_1822_ = lean_ctor_get(v_l_1375_, 1);
lean_dec(v_unused_1822_);
v_unused_1823_ = lean_ctor_get(v_l_1375_, 0);
lean_dec(v_unused_1823_);
v___x_1796_ = v_l_1375_;
v_isShared_1797_ = v_isSharedCheck_1818_;
goto v_resetjp_1795_;
}
else
{
lean_dec(v_l_1375_);
v___x_1796_ = lean_box(0);
v_isShared_1797_ = v_isSharedCheck_1818_;
goto v_resetjp_1795_;
}
v_resetjp_1795_:
{
if (lean_obj_tag(v_r_1559_) == 0)
{
lean_object* v_k_1798_; lean_object* v_v_1799_; lean_object* v_size_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1804_; 
v_k_1798_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_k_1798_);
v_v_1799_ = lean_ctor_get(v___x_1711_, 1);
lean_inc(v_v_1799_);
lean_dec_ref(v___x_1711_);
v_size_1800_ = lean_ctor_get(v_r_1559_, 0);
v___x_1801_ = lean_nat_add(v___x_1565_, v_size_1555_);
lean_dec(v_size_1555_);
v___x_1802_ = lean_nat_add(v___x_1565_, v_size_1800_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_tree_1712_);
lean_ctor_set(v___x_1709_, 3, v_r_1559_);
lean_ctor_set(v___x_1709_, 2, v_v_1799_);
lean_ctor_set(v___x_1709_, 1, v_k_1798_);
lean_ctor_set(v___x_1709_, 0, v___x_1802_);
v___x_1804_ = v___x_1709_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v___x_1802_);
lean_ctor_set(v_reuseFailAlloc_1808_, 1, v_k_1798_);
lean_ctor_set(v_reuseFailAlloc_1808_, 2, v_v_1799_);
lean_ctor_set(v_reuseFailAlloc_1808_, 3, v_r_1559_);
lean_ctor_set(v_reuseFailAlloc_1808_, 4, v_tree_1712_);
v___x_1804_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
lean_object* v___x_1806_; 
if (v_isShared_1797_ == 0)
{
lean_ctor_set(v___x_1796_, 4, v___x_1804_);
lean_ctor_set(v___x_1796_, 0, v___x_1801_);
v___x_1806_ = v___x_1796_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v___x_1801_);
lean_ctor_set(v_reuseFailAlloc_1807_, 1, v_k_1556_);
lean_ctor_set(v_reuseFailAlloc_1807_, 2, v_v_1557_);
lean_ctor_set(v_reuseFailAlloc_1807_, 3, v_l_1558_);
lean_ctor_set(v_reuseFailAlloc_1807_, 4, v___x_1804_);
v___x_1806_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
return v___x_1806_;
}
}
}
else
{
lean_object* v_k_1809_; lean_object* v_v_1810_; lean_object* v___x_1811_; lean_object* v___x_1813_; 
lean_dec(v_size_1555_);
v_k_1809_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_k_1809_);
v_v_1810_ = lean_ctor_get(v___x_1711_, 1);
lean_inc(v_v_1810_);
lean_dec_ref(v___x_1711_);
v___x_1811_ = lean_unsigned_to_nat(3u);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_r_1559_);
lean_ctor_set(v___x_1709_, 3, v_r_1559_);
lean_ctor_set(v___x_1709_, 2, v_v_1810_);
lean_ctor_set(v___x_1709_, 1, v_k_1809_);
lean_ctor_set(v___x_1709_, 0, v___x_1565_);
v___x_1813_ = v___x_1709_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v___x_1565_);
lean_ctor_set(v_reuseFailAlloc_1817_, 1, v_k_1809_);
lean_ctor_set(v_reuseFailAlloc_1817_, 2, v_v_1810_);
lean_ctor_set(v_reuseFailAlloc_1817_, 3, v_r_1559_);
lean_ctor_set(v_reuseFailAlloc_1817_, 4, v_r_1559_);
v___x_1813_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1812_;
}
v_reusejp_1812_:
{
lean_object* v___x_1815_; 
if (v_isShared_1797_ == 0)
{
lean_ctor_set(v___x_1796_, 4, v___x_1813_);
lean_ctor_set(v___x_1796_, 0, v___x_1811_);
v___x_1815_ = v___x_1796_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v___x_1811_);
lean_ctor_set(v_reuseFailAlloc_1816_, 1, v_k_1556_);
lean_ctor_set(v_reuseFailAlloc_1816_, 2, v_v_1557_);
lean_ctor_set(v_reuseFailAlloc_1816_, 3, v_l_1558_);
lean_ctor_set(v_reuseFailAlloc_1816_, 4, v___x_1813_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_1559_) == 0)
{
lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1848_; 
lean_inc(v_l_1558_);
lean_inc(v_v_1557_);
lean_inc(v_k_1556_);
v_isSharedCheck_1848_ = !lean_is_exclusive(v_l_1375_);
if (v_isSharedCheck_1848_ == 0)
{
lean_object* v_unused_1849_; lean_object* v_unused_1850_; lean_object* v_unused_1851_; lean_object* v_unused_1852_; lean_object* v_unused_1853_; 
v_unused_1849_ = lean_ctor_get(v_l_1375_, 4);
lean_dec(v_unused_1849_);
v_unused_1850_ = lean_ctor_get(v_l_1375_, 3);
lean_dec(v_unused_1850_);
v_unused_1851_ = lean_ctor_get(v_l_1375_, 2);
lean_dec(v_unused_1851_);
v_unused_1852_ = lean_ctor_get(v_l_1375_, 1);
lean_dec(v_unused_1852_);
v_unused_1853_ = lean_ctor_get(v_l_1375_, 0);
lean_dec(v_unused_1853_);
v___x_1825_ = v_l_1375_;
v_isShared_1826_ = v_isSharedCheck_1848_;
goto v_resetjp_1824_;
}
else
{
lean_dec(v_l_1375_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1848_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v_k_1827_; lean_object* v_v_1828_; lean_object* v_k_1829_; lean_object* v_v_1830_; lean_object* v___x_1832_; uint8_t v_isShared_1833_; uint8_t v_isSharedCheck_1844_; 
v_k_1827_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_k_1827_);
v_v_1828_ = lean_ctor_get(v___x_1711_, 1);
lean_inc(v_v_1828_);
lean_dec_ref(v___x_1711_);
v_k_1829_ = lean_ctor_get(v_r_1559_, 1);
v_v_1830_ = lean_ctor_get(v_r_1559_, 2);
v_isSharedCheck_1844_ = !lean_is_exclusive(v_r_1559_);
if (v_isSharedCheck_1844_ == 0)
{
lean_object* v_unused_1845_; lean_object* v_unused_1846_; lean_object* v_unused_1847_; 
v_unused_1845_ = lean_ctor_get(v_r_1559_, 4);
lean_dec(v_unused_1845_);
v_unused_1846_ = lean_ctor_get(v_r_1559_, 3);
lean_dec(v_unused_1846_);
v_unused_1847_ = lean_ctor_get(v_r_1559_, 0);
lean_dec(v_unused_1847_);
v___x_1832_ = v_r_1559_;
v_isShared_1833_ = v_isSharedCheck_1844_;
goto v_resetjp_1831_;
}
else
{
lean_inc(v_v_1830_);
lean_inc(v_k_1829_);
lean_dec(v_r_1559_);
v___x_1832_ = lean_box(0);
v_isShared_1833_ = v_isSharedCheck_1844_;
goto v_resetjp_1831_;
}
v_resetjp_1831_:
{
lean_object* v___x_1834_; lean_object* v___x_1836_; 
v___x_1834_ = lean_unsigned_to_nat(3u);
if (v_isShared_1833_ == 0)
{
lean_ctor_set(v___x_1832_, 4, v_l_1558_);
lean_ctor_set(v___x_1832_, 3, v_l_1558_);
lean_ctor_set(v___x_1832_, 2, v_v_1557_);
lean_ctor_set(v___x_1832_, 1, v_k_1556_);
lean_ctor_set(v___x_1832_, 0, v___x_1565_);
v___x_1836_ = v___x_1832_;
goto v_reusejp_1835_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v___x_1565_);
lean_ctor_set(v_reuseFailAlloc_1843_, 1, v_k_1556_);
lean_ctor_set(v_reuseFailAlloc_1843_, 2, v_v_1557_);
lean_ctor_set(v_reuseFailAlloc_1843_, 3, v_l_1558_);
lean_ctor_set(v_reuseFailAlloc_1843_, 4, v_l_1558_);
v___x_1836_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1835_;
}
v_reusejp_1835_:
{
lean_object* v___x_1838_; 
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_l_1558_);
lean_ctor_set(v___x_1709_, 3, v_l_1558_);
lean_ctor_set(v___x_1709_, 2, v_v_1828_);
lean_ctor_set(v___x_1709_, 1, v_k_1827_);
lean_ctor_set(v___x_1709_, 0, v___x_1565_);
v___x_1838_ = v___x_1709_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v___x_1565_);
lean_ctor_set(v_reuseFailAlloc_1842_, 1, v_k_1827_);
lean_ctor_set(v_reuseFailAlloc_1842_, 2, v_v_1828_);
lean_ctor_set(v_reuseFailAlloc_1842_, 3, v_l_1558_);
lean_ctor_set(v_reuseFailAlloc_1842_, 4, v_l_1558_);
v___x_1838_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
lean_object* v___x_1840_; 
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 4, v___x_1838_);
lean_ctor_set(v___x_1825_, 3, v___x_1836_);
lean_ctor_set(v___x_1825_, 2, v_v_1830_);
lean_ctor_set(v___x_1825_, 1, v_k_1829_);
lean_ctor_set(v___x_1825_, 0, v___x_1834_);
v___x_1840_ = v___x_1825_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v___x_1834_);
lean_ctor_set(v_reuseFailAlloc_1841_, 1, v_k_1829_);
lean_ctor_set(v_reuseFailAlloc_1841_, 2, v_v_1830_);
lean_ctor_set(v_reuseFailAlloc_1841_, 3, v___x_1836_);
lean_ctor_set(v_reuseFailAlloc_1841_, 4, v___x_1838_);
v___x_1840_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
return v___x_1840_;
}
}
}
}
}
}
else
{
lean_object* v_k_1854_; lean_object* v_v_1855_; lean_object* v___x_1856_; lean_object* v___x_1858_; 
v_k_1854_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_k_1854_);
v_v_1855_ = lean_ctor_get(v___x_1711_, 1);
lean_inc(v_v_1855_);
lean_dec_ref(v___x_1711_);
v___x_1856_ = lean_unsigned_to_nat(2u);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 4, v_r_1559_);
lean_ctor_set(v___x_1709_, 3, v_l_1375_);
lean_ctor_set(v___x_1709_, 2, v_v_1855_);
lean_ctor_set(v___x_1709_, 1, v_k_1854_);
lean_ctor_set(v___x_1709_, 0, v___x_1856_);
v___x_1858_ = v___x_1709_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1859_; 
v_reuseFailAlloc_1859_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1859_, 0, v___x_1856_);
lean_ctor_set(v_reuseFailAlloc_1859_, 1, v_k_1854_);
lean_ctor_set(v_reuseFailAlloc_1859_, 2, v_v_1855_);
lean_ctor_set(v_reuseFailAlloc_1859_, 3, v_l_1375_);
lean_ctor_set(v_reuseFailAlloc_1859_, 4, v_r_1559_);
v___x_1858_ = v_reuseFailAlloc_1859_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
return v___x_1858_;
}
}
}
}
}
}
}
else
{
return v_l_1375_;
}
}
else
{
return v_r_1376_;
}
}
default: 
{
lean_object* v_impl_1866_; lean_object* v___x_1867_; 
v_impl_1866_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_1371_, v_r_1376_);
v___x_1867_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_1866_) == 0)
{
if (lean_obj_tag(v_l_1375_) == 0)
{
lean_object* v_size_1868_; lean_object* v_size_1869_; lean_object* v_k_1870_; lean_object* v_v_1871_; lean_object* v_l_1872_; lean_object* v_r_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; uint8_t v___x_1876_; 
v_size_1868_ = lean_ctor_get(v_impl_1866_, 0);
v_size_1869_ = lean_ctor_get(v_l_1375_, 0);
v_k_1870_ = lean_ctor_get(v_l_1375_, 1);
v_v_1871_ = lean_ctor_get(v_l_1375_, 2);
v_l_1872_ = lean_ctor_get(v_l_1375_, 3);
v_r_1873_ = lean_ctor_get(v_l_1375_, 4);
lean_inc(v_r_1873_);
v___x_1874_ = lean_unsigned_to_nat(3u);
v___x_1875_ = lean_nat_mul(v___x_1874_, v_size_1868_);
v___x_1876_ = lean_nat_dec_lt(v___x_1875_, v_size_1869_);
lean_dec(v___x_1875_);
if (v___x_1876_ == 0)
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1880_; 
lean_dec(v_r_1873_);
v___x_1877_ = lean_nat_add(v___x_1867_, v_size_1869_);
v___x_1878_ = lean_nat_add(v___x_1877_, v_size_1868_);
lean_dec(v___x_1877_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_impl_1866_);
lean_ctor_set(v___x_1378_, 0, v___x_1878_);
v___x_1880_ = v___x_1378_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v___x_1878_);
lean_ctor_set(v_reuseFailAlloc_1881_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1881_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1881_, 3, v_l_1375_);
lean_ctor_set(v_reuseFailAlloc_1881_, 4, v_impl_1866_);
v___x_1880_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
return v___x_1880_;
}
}
else
{
lean_object* v___x_1883_; uint8_t v_isShared_1884_; uint8_t v_isSharedCheck_1947_; 
lean_inc(v_l_1872_);
lean_inc(v_v_1871_);
lean_inc(v_k_1870_);
lean_inc(v_size_1869_);
v_isSharedCheck_1947_ = !lean_is_exclusive(v_l_1375_);
if (v_isSharedCheck_1947_ == 0)
{
lean_object* v_unused_1948_; lean_object* v_unused_1949_; lean_object* v_unused_1950_; lean_object* v_unused_1951_; lean_object* v_unused_1952_; 
v_unused_1948_ = lean_ctor_get(v_l_1375_, 4);
lean_dec(v_unused_1948_);
v_unused_1949_ = lean_ctor_get(v_l_1375_, 3);
lean_dec(v_unused_1949_);
v_unused_1950_ = lean_ctor_get(v_l_1375_, 2);
lean_dec(v_unused_1950_);
v_unused_1951_ = lean_ctor_get(v_l_1375_, 1);
lean_dec(v_unused_1951_);
v_unused_1952_ = lean_ctor_get(v_l_1375_, 0);
lean_dec(v_unused_1952_);
v___x_1883_ = v_l_1375_;
v_isShared_1884_ = v_isSharedCheck_1947_;
goto v_resetjp_1882_;
}
else
{
lean_dec(v_l_1375_);
v___x_1883_ = lean_box(0);
v_isShared_1884_ = v_isSharedCheck_1947_;
goto v_resetjp_1882_;
}
v_resetjp_1882_:
{
lean_object* v_size_1885_; lean_object* v_size_1886_; lean_object* v_k_1887_; lean_object* v_v_1888_; lean_object* v_l_1889_; lean_object* v_r_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; uint8_t v___x_1893_; 
v_size_1885_ = lean_ctor_get(v_l_1872_, 0);
v_size_1886_ = lean_ctor_get(v_r_1873_, 0);
v_k_1887_ = lean_ctor_get(v_r_1873_, 1);
v_v_1888_ = lean_ctor_get(v_r_1873_, 2);
v_l_1889_ = lean_ctor_get(v_r_1873_, 3);
v_r_1890_ = lean_ctor_get(v_r_1873_, 4);
v___x_1891_ = lean_unsigned_to_nat(2u);
v___x_1892_ = lean_nat_mul(v___x_1891_, v_size_1885_);
v___x_1893_ = lean_nat_dec_lt(v_size_1886_, v___x_1892_);
lean_dec(v___x_1892_);
if (v___x_1893_ == 0)
{
lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1922_; 
lean_inc(v_r_1890_);
lean_inc(v_l_1889_);
lean_inc(v_v_1888_);
lean_inc(v_k_1887_);
v_isSharedCheck_1922_ = !lean_is_exclusive(v_r_1873_);
if (v_isSharedCheck_1922_ == 0)
{
lean_object* v_unused_1923_; lean_object* v_unused_1924_; lean_object* v_unused_1925_; lean_object* v_unused_1926_; lean_object* v_unused_1927_; 
v_unused_1923_ = lean_ctor_get(v_r_1873_, 4);
lean_dec(v_unused_1923_);
v_unused_1924_ = lean_ctor_get(v_r_1873_, 3);
lean_dec(v_unused_1924_);
v_unused_1925_ = lean_ctor_get(v_r_1873_, 2);
lean_dec(v_unused_1925_);
v_unused_1926_ = lean_ctor_get(v_r_1873_, 1);
lean_dec(v_unused_1926_);
v_unused_1927_ = lean_ctor_get(v_r_1873_, 0);
lean_dec(v_unused_1927_);
v___x_1895_ = v_r_1873_;
v_isShared_1896_ = v_isSharedCheck_1922_;
goto v_resetjp_1894_;
}
else
{
lean_dec(v_r_1873_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1922_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___y_1900_; lean_object* v___y_1901_; lean_object* v___y_1902_; lean_object* v___x_1910_; lean_object* v___y_1912_; 
v___x_1897_ = lean_nat_add(v___x_1867_, v_size_1869_);
lean_dec(v_size_1869_);
v___x_1898_ = lean_nat_add(v___x_1897_, v_size_1868_);
lean_dec(v___x_1897_);
v___x_1910_ = lean_nat_add(v___x_1867_, v_size_1885_);
if (lean_obj_tag(v_l_1889_) == 0)
{
lean_object* v_size_1920_; 
v_size_1920_ = lean_ctor_get(v_l_1889_, 0);
lean_inc(v_size_1920_);
v___y_1912_ = v_size_1920_;
goto v___jp_1911_;
}
else
{
lean_object* v___x_1921_; 
v___x_1921_ = lean_unsigned_to_nat(0u);
v___y_1912_ = v___x_1921_;
goto v___jp_1911_;
}
v___jp_1899_:
{
lean_object* v___x_1903_; lean_object* v___x_1905_; 
v___x_1903_ = lean_nat_add(v___y_1901_, v___y_1902_);
lean_dec(v___y_1902_);
lean_dec(v___y_1901_);
if (v_isShared_1896_ == 0)
{
lean_ctor_set(v___x_1895_, 4, v_impl_1866_);
lean_ctor_set(v___x_1895_, 3, v_r_1890_);
lean_ctor_set(v___x_1895_, 2, v_v_1374_);
lean_ctor_set(v___x_1895_, 1, v_k_1373_);
lean_ctor_set(v___x_1895_, 0, v___x_1903_);
v___x_1905_ = v___x_1895_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v___x_1903_);
lean_ctor_set(v_reuseFailAlloc_1909_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1909_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1909_, 3, v_r_1890_);
lean_ctor_set(v_reuseFailAlloc_1909_, 4, v_impl_1866_);
v___x_1905_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
lean_object* v___x_1907_; 
if (v_isShared_1884_ == 0)
{
lean_ctor_set(v___x_1883_, 4, v___x_1905_);
lean_ctor_set(v___x_1883_, 3, v___y_1900_);
lean_ctor_set(v___x_1883_, 2, v_v_1888_);
lean_ctor_set(v___x_1883_, 1, v_k_1887_);
lean_ctor_set(v___x_1883_, 0, v___x_1898_);
v___x_1907_ = v___x_1883_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v___x_1898_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_k_1887_);
lean_ctor_set(v_reuseFailAlloc_1908_, 2, v_v_1888_);
lean_ctor_set(v_reuseFailAlloc_1908_, 3, v___y_1900_);
lean_ctor_set(v_reuseFailAlloc_1908_, 4, v___x_1905_);
v___x_1907_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
return v___x_1907_;
}
}
}
v___jp_1911_:
{
lean_object* v___x_1913_; lean_object* v___x_1915_; 
v___x_1913_ = lean_nat_add(v___x_1910_, v___y_1912_);
lean_dec(v___y_1912_);
lean_dec(v___x_1910_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_l_1889_);
lean_ctor_set(v___x_1378_, 3, v_l_1872_);
lean_ctor_set(v___x_1378_, 2, v_v_1871_);
lean_ctor_set(v___x_1378_, 1, v_k_1870_);
lean_ctor_set(v___x_1378_, 0, v___x_1913_);
v___x_1915_ = v___x_1378_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v___x_1913_);
lean_ctor_set(v_reuseFailAlloc_1919_, 1, v_k_1870_);
lean_ctor_set(v_reuseFailAlloc_1919_, 2, v_v_1871_);
lean_ctor_set(v_reuseFailAlloc_1919_, 3, v_l_1872_);
lean_ctor_set(v_reuseFailAlloc_1919_, 4, v_l_1889_);
v___x_1915_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
lean_object* v___x_1916_; 
v___x_1916_ = lean_nat_add(v___x_1867_, v_size_1868_);
if (lean_obj_tag(v_r_1890_) == 0)
{
lean_object* v_size_1917_; 
v_size_1917_ = lean_ctor_get(v_r_1890_, 0);
lean_inc(v_size_1917_);
v___y_1900_ = v___x_1915_;
v___y_1901_ = v___x_1916_;
v___y_1902_ = v_size_1917_;
goto v___jp_1899_;
}
else
{
lean_object* v___x_1918_; 
v___x_1918_ = lean_unsigned_to_nat(0u);
v___y_1900_ = v___x_1915_;
v___y_1901_ = v___x_1916_;
v___y_1902_ = v___x_1918_;
goto v___jp_1899_;
}
}
}
}
}
else
{
lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1933_; 
lean_del_object(v___x_1378_);
v___x_1928_ = lean_nat_add(v___x_1867_, v_size_1869_);
lean_dec(v_size_1869_);
v___x_1929_ = lean_nat_add(v___x_1928_, v_size_1868_);
lean_dec(v___x_1928_);
v___x_1930_ = lean_nat_add(v___x_1867_, v_size_1868_);
v___x_1931_ = lean_nat_add(v___x_1930_, v_size_1886_);
lean_dec(v___x_1930_);
lean_inc_ref(v_impl_1866_);
if (v_isShared_1884_ == 0)
{
lean_ctor_set(v___x_1883_, 4, v_impl_1866_);
lean_ctor_set(v___x_1883_, 3, v_r_1873_);
lean_ctor_set(v___x_1883_, 2, v_v_1374_);
lean_ctor_set(v___x_1883_, 1, v_k_1373_);
lean_ctor_set(v___x_1883_, 0, v___x_1931_);
v___x_1933_ = v___x_1883_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v___x_1931_);
lean_ctor_set(v_reuseFailAlloc_1946_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1946_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1946_, 3, v_r_1873_);
lean_ctor_set(v_reuseFailAlloc_1946_, 4, v_impl_1866_);
v___x_1933_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1940_; 
v_isSharedCheck_1940_ = !lean_is_exclusive(v_impl_1866_);
if (v_isSharedCheck_1940_ == 0)
{
lean_object* v_unused_1941_; lean_object* v_unused_1942_; lean_object* v_unused_1943_; lean_object* v_unused_1944_; lean_object* v_unused_1945_; 
v_unused_1941_ = lean_ctor_get(v_impl_1866_, 4);
lean_dec(v_unused_1941_);
v_unused_1942_ = lean_ctor_get(v_impl_1866_, 3);
lean_dec(v_unused_1942_);
v_unused_1943_ = lean_ctor_get(v_impl_1866_, 2);
lean_dec(v_unused_1943_);
v_unused_1944_ = lean_ctor_get(v_impl_1866_, 1);
lean_dec(v_unused_1944_);
v_unused_1945_ = lean_ctor_get(v_impl_1866_, 0);
lean_dec(v_unused_1945_);
v___x_1935_ = v_impl_1866_;
v_isShared_1936_ = v_isSharedCheck_1940_;
goto v_resetjp_1934_;
}
else
{
lean_dec(v_impl_1866_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1940_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
lean_object* v___x_1938_; 
if (v_isShared_1936_ == 0)
{
lean_ctor_set(v___x_1935_, 4, v___x_1933_);
lean_ctor_set(v___x_1935_, 3, v_l_1872_);
lean_ctor_set(v___x_1935_, 2, v_v_1871_);
lean_ctor_set(v___x_1935_, 1, v_k_1870_);
lean_ctor_set(v___x_1935_, 0, v___x_1929_);
v___x_1938_ = v___x_1935_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1939_, 1, v_k_1870_);
lean_ctor_set(v_reuseFailAlloc_1939_, 2, v_v_1871_);
lean_ctor_set(v_reuseFailAlloc_1939_, 3, v_l_1872_);
lean_ctor_set(v_reuseFailAlloc_1939_, 4, v___x_1933_);
v___x_1938_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
return v___x_1938_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1953_; lean_object* v___x_1954_; lean_object* v___x_1956_; 
v_size_1953_ = lean_ctor_get(v_impl_1866_, 0);
v___x_1954_ = lean_nat_add(v___x_1867_, v_size_1953_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_impl_1866_);
lean_ctor_set(v___x_1378_, 0, v___x_1954_);
v___x_1956_ = v___x_1378_;
goto v_reusejp_1955_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v___x_1954_);
lean_ctor_set(v_reuseFailAlloc_1957_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1957_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1957_, 3, v_l_1375_);
lean_ctor_set(v_reuseFailAlloc_1957_, 4, v_impl_1866_);
v___x_1956_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1955_;
}
v_reusejp_1955_:
{
return v___x_1956_;
}
}
}
else
{
if (lean_obj_tag(v_l_1375_) == 0)
{
lean_object* v_l_1958_; 
v_l_1958_ = lean_ctor_get(v_l_1375_, 3);
if (lean_obj_tag(v_l_1958_) == 0)
{
lean_object* v_r_1959_; 
lean_inc_ref(v_l_1958_);
v_r_1959_ = lean_ctor_get(v_l_1375_, 4);
lean_inc(v_r_1959_);
if (lean_obj_tag(v_r_1959_) == 0)
{
lean_object* v_size_1960_; lean_object* v_k_1961_; lean_object* v_v_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1975_; 
v_size_1960_ = lean_ctor_get(v_l_1375_, 0);
v_k_1961_ = lean_ctor_get(v_l_1375_, 1);
v_v_1962_ = lean_ctor_get(v_l_1375_, 2);
v_isSharedCheck_1975_ = !lean_is_exclusive(v_l_1375_);
if (v_isSharedCheck_1975_ == 0)
{
lean_object* v_unused_1976_; lean_object* v_unused_1977_; 
v_unused_1976_ = lean_ctor_get(v_l_1375_, 4);
lean_dec(v_unused_1976_);
v_unused_1977_ = lean_ctor_get(v_l_1375_, 3);
lean_dec(v_unused_1977_);
v___x_1964_ = v_l_1375_;
v_isShared_1965_ = v_isSharedCheck_1975_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_v_1962_);
lean_inc(v_k_1961_);
lean_inc(v_size_1960_);
lean_dec(v_l_1375_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1975_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
lean_object* v_size_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1970_; 
v_size_1966_ = lean_ctor_get(v_r_1959_, 0);
v___x_1967_ = lean_nat_add(v___x_1867_, v_size_1960_);
lean_dec(v_size_1960_);
v___x_1968_ = lean_nat_add(v___x_1867_, v_size_1966_);
if (v_isShared_1965_ == 0)
{
lean_ctor_set(v___x_1964_, 4, v_impl_1866_);
lean_ctor_set(v___x_1964_, 3, v_r_1959_);
lean_ctor_set(v___x_1964_, 2, v_v_1374_);
lean_ctor_set(v___x_1964_, 1, v_k_1373_);
lean_ctor_set(v___x_1964_, 0, v___x_1968_);
v___x_1970_ = v___x_1964_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v___x_1968_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1974_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1974_, 3, v_r_1959_);
lean_ctor_set(v_reuseFailAlloc_1974_, 4, v_impl_1866_);
v___x_1970_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
lean_object* v___x_1972_; 
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v___x_1970_);
lean_ctor_set(v___x_1378_, 3, v_l_1958_);
lean_ctor_set(v___x_1378_, 2, v_v_1962_);
lean_ctor_set(v___x_1378_, 1, v_k_1961_);
lean_ctor_set(v___x_1378_, 0, v___x_1967_);
v___x_1972_ = v___x_1378_;
goto v_reusejp_1971_;
}
else
{
lean_object* v_reuseFailAlloc_1973_; 
v_reuseFailAlloc_1973_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1973_, 0, v___x_1967_);
lean_ctor_set(v_reuseFailAlloc_1973_, 1, v_k_1961_);
lean_ctor_set(v_reuseFailAlloc_1973_, 2, v_v_1962_);
lean_ctor_set(v_reuseFailAlloc_1973_, 3, v_l_1958_);
lean_ctor_set(v_reuseFailAlloc_1973_, 4, v___x_1970_);
v___x_1972_ = v_reuseFailAlloc_1973_;
goto v_reusejp_1971_;
}
v_reusejp_1971_:
{
return v___x_1972_;
}
}
}
}
else
{
lean_object* v_k_1978_; lean_object* v_v_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_1990_; 
v_k_1978_ = lean_ctor_get(v_l_1375_, 1);
v_v_1979_ = lean_ctor_get(v_l_1375_, 2);
v_isSharedCheck_1990_ = !lean_is_exclusive(v_l_1375_);
if (v_isSharedCheck_1990_ == 0)
{
lean_object* v_unused_1991_; lean_object* v_unused_1992_; lean_object* v_unused_1993_; 
v_unused_1991_ = lean_ctor_get(v_l_1375_, 4);
lean_dec(v_unused_1991_);
v_unused_1992_ = lean_ctor_get(v_l_1375_, 3);
lean_dec(v_unused_1992_);
v_unused_1993_ = lean_ctor_get(v_l_1375_, 0);
lean_dec(v_unused_1993_);
v___x_1981_ = v_l_1375_;
v_isShared_1982_ = v_isSharedCheck_1990_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_v_1979_);
lean_inc(v_k_1978_);
lean_dec(v_l_1375_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_1990_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1983_; lean_object* v___x_1985_; 
v___x_1983_ = lean_unsigned_to_nat(3u);
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 3, v_r_1959_);
lean_ctor_set(v___x_1981_, 2, v_v_1374_);
lean_ctor_set(v___x_1981_, 1, v_k_1373_);
lean_ctor_set(v___x_1981_, 0, v___x_1867_);
v___x_1985_ = v___x_1981_;
goto v_reusejp_1984_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v___x_1867_);
lean_ctor_set(v_reuseFailAlloc_1989_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_1989_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_1989_, 3, v_r_1959_);
lean_ctor_set(v_reuseFailAlloc_1989_, 4, v_r_1959_);
v___x_1985_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1984_;
}
v_reusejp_1984_:
{
lean_object* v___x_1987_; 
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v___x_1985_);
lean_ctor_set(v___x_1378_, 3, v_l_1958_);
lean_ctor_set(v___x_1378_, 2, v_v_1979_);
lean_ctor_set(v___x_1378_, 1, v_k_1978_);
lean_ctor_set(v___x_1378_, 0, v___x_1983_);
v___x_1987_ = v___x_1378_;
goto v_reusejp_1986_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v___x_1983_);
lean_ctor_set(v_reuseFailAlloc_1988_, 1, v_k_1978_);
lean_ctor_set(v_reuseFailAlloc_1988_, 2, v_v_1979_);
lean_ctor_set(v_reuseFailAlloc_1988_, 3, v_l_1958_);
lean_ctor_set(v_reuseFailAlloc_1988_, 4, v___x_1985_);
v___x_1987_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1986_;
}
v_reusejp_1986_:
{
return v___x_1987_;
}
}
}
}
}
else
{
lean_object* v_r_1994_; 
v_r_1994_ = lean_ctor_get(v_l_1375_, 4);
lean_inc(v_r_1994_);
if (lean_obj_tag(v_r_1994_) == 0)
{
lean_object* v_k_1995_; lean_object* v_v_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2019_; 
lean_inc(v_l_1958_);
v_k_1995_ = lean_ctor_get(v_l_1375_, 1);
v_v_1996_ = lean_ctor_get(v_l_1375_, 2);
v_isSharedCheck_2019_ = !lean_is_exclusive(v_l_1375_);
if (v_isSharedCheck_2019_ == 0)
{
lean_object* v_unused_2020_; lean_object* v_unused_2021_; lean_object* v_unused_2022_; 
v_unused_2020_ = lean_ctor_get(v_l_1375_, 4);
lean_dec(v_unused_2020_);
v_unused_2021_ = lean_ctor_get(v_l_1375_, 3);
lean_dec(v_unused_2021_);
v_unused_2022_ = lean_ctor_get(v_l_1375_, 0);
lean_dec(v_unused_2022_);
v___x_1998_ = v_l_1375_;
v_isShared_1999_ = v_isSharedCheck_2019_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_v_1996_);
lean_inc(v_k_1995_);
lean_dec(v_l_1375_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2019_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v_k_2000_; lean_object* v_v_2001_; lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2015_; 
v_k_2000_ = lean_ctor_get(v_r_1994_, 1);
v_v_2001_ = lean_ctor_get(v_r_1994_, 2);
v_isSharedCheck_2015_ = !lean_is_exclusive(v_r_1994_);
if (v_isSharedCheck_2015_ == 0)
{
lean_object* v_unused_2016_; lean_object* v_unused_2017_; lean_object* v_unused_2018_; 
v_unused_2016_ = lean_ctor_get(v_r_1994_, 4);
lean_dec(v_unused_2016_);
v_unused_2017_ = lean_ctor_get(v_r_1994_, 3);
lean_dec(v_unused_2017_);
v_unused_2018_ = lean_ctor_get(v_r_1994_, 0);
lean_dec(v_unused_2018_);
v___x_2003_ = v_r_1994_;
v_isShared_2004_ = v_isSharedCheck_2015_;
goto v_resetjp_2002_;
}
else
{
lean_inc(v_v_2001_);
lean_inc(v_k_2000_);
lean_dec(v_r_1994_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2015_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
lean_object* v___x_2005_; lean_object* v___x_2007_; 
v___x_2005_ = lean_unsigned_to_nat(3u);
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 4, v_l_1958_);
lean_ctor_set(v___x_2003_, 3, v_l_1958_);
lean_ctor_set(v___x_2003_, 2, v_v_1996_);
lean_ctor_set(v___x_2003_, 1, v_k_1995_);
lean_ctor_set(v___x_2003_, 0, v___x_1867_);
v___x_2007_ = v___x_2003_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v___x_1867_);
lean_ctor_set(v_reuseFailAlloc_2014_, 1, v_k_1995_);
lean_ctor_set(v_reuseFailAlloc_2014_, 2, v_v_1996_);
lean_ctor_set(v_reuseFailAlloc_2014_, 3, v_l_1958_);
lean_ctor_set(v_reuseFailAlloc_2014_, 4, v_l_1958_);
v___x_2007_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
lean_object* v___x_2009_; 
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 4, v_l_1958_);
lean_ctor_set(v___x_1998_, 2, v_v_1374_);
lean_ctor_set(v___x_1998_, 1, v_k_1373_);
lean_ctor_set(v___x_1998_, 0, v___x_1867_);
v___x_2009_ = v___x_1998_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2013_; 
v_reuseFailAlloc_2013_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2013_, 0, v___x_1867_);
lean_ctor_set(v_reuseFailAlloc_2013_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_2013_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_2013_, 3, v_l_1958_);
lean_ctor_set(v_reuseFailAlloc_2013_, 4, v_l_1958_);
v___x_2009_ = v_reuseFailAlloc_2013_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
lean_object* v___x_2011_; 
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v___x_2009_);
lean_ctor_set(v___x_1378_, 3, v___x_2007_);
lean_ctor_set(v___x_1378_, 2, v_v_2001_);
lean_ctor_set(v___x_1378_, 1, v_k_2000_);
lean_ctor_set(v___x_1378_, 0, v___x_2005_);
v___x_2011_ = v___x_1378_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v___x_2005_);
lean_ctor_set(v_reuseFailAlloc_2012_, 1, v_k_2000_);
lean_ctor_set(v_reuseFailAlloc_2012_, 2, v_v_2001_);
lean_ctor_set(v_reuseFailAlloc_2012_, 3, v___x_2007_);
lean_ctor_set(v_reuseFailAlloc_2012_, 4, v___x_2009_);
v___x_2011_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
return v___x_2011_;
}
}
}
}
}
}
else
{
lean_object* v___x_2023_; lean_object* v___x_2025_; 
v___x_2023_ = lean_unsigned_to_nat(2u);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_r_1994_);
lean_ctor_set(v___x_1378_, 0, v___x_2023_);
v___x_2025_ = v___x_1378_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v___x_2023_);
lean_ctor_set(v_reuseFailAlloc_2026_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_2026_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_2026_, 3, v_l_1375_);
lean_ctor_set(v_reuseFailAlloc_2026_, 4, v_r_1994_);
v___x_2025_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
return v___x_2025_;
}
}
}
}
else
{
lean_object* v___x_2028_; 
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 4, v_l_1375_);
lean_ctor_set(v___x_1378_, 0, v___x_1867_);
v___x_2028_ = v___x_1378_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v___x_1867_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v_k_1373_);
lean_ctor_set(v_reuseFailAlloc_2029_, 2, v_v_1374_);
lean_ctor_set(v_reuseFailAlloc_2029_, 3, v_l_1375_);
lean_ctor_set(v_reuseFailAlloc_2029_, 4, v_l_1375_);
v___x_2028_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
return v___x_2028_;
}
}
}
}
}
}
}
else
{
return v_t_1372_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg___boxed(lean_object* v_k_2032_, lean_object* v_t_2033_){
_start:
{
lean_object* v_res_2034_; 
v_res_2034_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_2032_, v_t_2033_);
lean_dec(v_k_2032_);
return v_res_2034_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(lean_object* v_xs_2035_, lean_object* v_v_2036_, lean_object* v_i_2037_){
_start:
{
lean_object* v___x_2038_; uint8_t v___x_2039_; 
v___x_2038_ = lean_array_get_size(v_xs_2035_);
v___x_2039_ = lean_nat_dec_lt(v_i_2037_, v___x_2038_);
if (v___x_2039_ == 0)
{
lean_object* v___x_2040_; 
lean_dec(v_i_2037_);
v___x_2040_ = lean_box(0);
return v___x_2040_;
}
else
{
lean_object* v___x_2041_; uint8_t v___x_2042_; 
v___x_2041_ = lean_array_fget_borrowed(v_xs_2035_, v_i_2037_);
v___x_2042_ = l_Lean_instBEqFVarId_beq(v___x_2041_, v_v_2036_);
if (v___x_2042_ == 0)
{
lean_object* v___x_2043_; lean_object* v___x_2044_; 
v___x_2043_ = lean_unsigned_to_nat(1u);
v___x_2044_ = lean_nat_add(v_i_2037_, v___x_2043_);
lean_dec(v_i_2037_);
v_i_2037_ = v___x_2044_;
goto _start;
}
else
{
lean_object* v___x_2046_; 
v___x_2046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2046_, 0, v_i_2037_);
return v___x_2046_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_xs_2047_, lean_object* v_v_2048_, lean_object* v_i_2049_){
_start:
{
lean_object* v_res_2050_; 
v_res_2050_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(v_xs_2047_, v_v_2048_, v_i_2049_);
lean_dec(v_v_2048_);
lean_dec_ref(v_xs_2047_);
return v_res_2050_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(lean_object* v_xs_2051_, lean_object* v_v_2052_){
_start:
{
lean_object* v___x_2053_; lean_object* v___x_2054_; 
v___x_2053_ = lean_unsigned_to_nat(0u);
v___x_2054_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(v_xs_2051_, v_v_2052_, v___x_2053_);
return v___x_2054_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1___boxed(lean_object* v_xs_2055_, lean_object* v_v_2056_){
_start:
{
lean_object* v_res_2057_; 
v_res_2057_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(v_xs_2055_, v_v_2056_);
lean_dec(v_v_2056_);
lean_dec_ref(v_xs_2055_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(lean_object* v_x_2058_, size_t v_x_2059_, lean_object* v_x_2060_){
_start:
{
if (lean_obj_tag(v_x_2058_) == 0)
{
lean_object* v_es_2061_; lean_object* v___x_2062_; size_t v___x_2063_; size_t v___x_2064_; lean_object* v_j_2065_; lean_object* v_entry_2066_; 
v_es_2061_ = lean_ctor_get(v_x_2058_, 0);
v___x_2062_ = lean_box(2);
v___x_2063_ = ((size_t)31ULL);
v___x_2064_ = lean_usize_land(v_x_2059_, v___x_2063_);
v_j_2065_ = lean_usize_to_nat(v___x_2064_);
v_entry_2066_ = lean_array_get(v___x_2062_, v_es_2061_, v_j_2065_);
switch(lean_obj_tag(v_entry_2066_))
{
case 0:
{
lean_object* v_key_2067_; uint8_t v___x_2068_; 
v_key_2067_ = lean_ctor_get(v_entry_2066_, 0);
lean_inc(v_key_2067_);
lean_dec_ref_known(v_entry_2066_, 2);
v___x_2068_ = l_Lean_instBEqFVarId_beq(v_x_2060_, v_key_2067_);
lean_dec(v_key_2067_);
if (v___x_2068_ == 0)
{
lean_dec(v_j_2065_);
return v_x_2058_;
}
else
{
lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2076_; 
lean_inc_ref(v_es_2061_);
v_isSharedCheck_2076_ = !lean_is_exclusive(v_x_2058_);
if (v_isSharedCheck_2076_ == 0)
{
lean_object* v_unused_2077_; 
v_unused_2077_ = lean_ctor_get(v_x_2058_, 0);
lean_dec(v_unused_2077_);
v___x_2070_ = v_x_2058_;
v_isShared_2071_ = v_isSharedCheck_2076_;
goto v_resetjp_2069_;
}
else
{
lean_dec(v_x_2058_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2076_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___x_2072_; lean_object* v___x_2074_; 
v___x_2072_ = lean_array_set(v_es_2061_, v_j_2065_, v___x_2062_);
lean_dec(v_j_2065_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 0, v___x_2072_);
v___x_2074_ = v___x_2070_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v___x_2072_);
v___x_2074_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
return v___x_2074_;
}
}
}
}
case 1:
{
lean_object* v___x_2079_; uint8_t v_isShared_2080_; uint8_t v_isSharedCheck_2112_; 
lean_inc_ref(v_es_2061_);
v_isSharedCheck_2112_ = !lean_is_exclusive(v_x_2058_);
if (v_isSharedCheck_2112_ == 0)
{
lean_object* v_unused_2113_; 
v_unused_2113_ = lean_ctor_get(v_x_2058_, 0);
lean_dec(v_unused_2113_);
v___x_2079_ = v_x_2058_;
v_isShared_2080_ = v_isSharedCheck_2112_;
goto v_resetjp_2078_;
}
else
{
lean_dec(v_x_2058_);
v___x_2079_ = lean_box(0);
v_isShared_2080_ = v_isSharedCheck_2112_;
goto v_resetjp_2078_;
}
v_resetjp_2078_:
{
lean_object* v_node_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2111_; 
v_node_2081_ = lean_ctor_get(v_entry_2066_, 0);
v_isSharedCheck_2111_ = !lean_is_exclusive(v_entry_2066_);
if (v_isSharedCheck_2111_ == 0)
{
v___x_2083_ = v_entry_2066_;
v_isShared_2084_ = v_isSharedCheck_2111_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_node_2081_);
lean_dec(v_entry_2066_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2111_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
size_t v___x_2085_; lean_object* v_entries_2086_; size_t v___x_2087_; lean_object* v_newNode_2088_; lean_object* v___x_2089_; 
v___x_2085_ = ((size_t)5ULL);
v_entries_2086_ = lean_array_set(v_es_2061_, v_j_2065_, v___x_2062_);
v___x_2087_ = lean_usize_shift_right(v_x_2059_, v___x_2085_);
v_newNode_2088_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_node_2081_, v___x_2087_, v_x_2060_);
lean_inc_ref(v_newNode_2088_);
v___x_2089_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_2088_);
if (lean_obj_tag(v___x_2089_) == 0)
{
lean_object* v___x_2091_; 
if (v_isShared_2084_ == 0)
{
lean_ctor_set(v___x_2083_, 0, v_newNode_2088_);
v___x_2091_ = v___x_2083_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_newNode_2088_);
v___x_2091_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
lean_object* v___x_2092_; lean_object* v___x_2094_; 
v___x_2092_ = lean_array_set(v_entries_2086_, v_j_2065_, v___x_2091_);
lean_dec(v_j_2065_);
if (v_isShared_2080_ == 0)
{
lean_ctor_set(v___x_2079_, 0, v___x_2092_);
v___x_2094_ = v___x_2079_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v___x_2092_);
v___x_2094_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
return v___x_2094_;
}
}
}
else
{
lean_object* v_val_2097_; lean_object* v_fst_2098_; lean_object* v_snd_2099_; lean_object* v___x_2101_; uint8_t v_isShared_2102_; uint8_t v_isSharedCheck_2110_; 
lean_dec_ref(v_newNode_2088_);
lean_del_object(v___x_2083_);
v_val_2097_ = lean_ctor_get(v___x_2089_, 0);
lean_inc(v_val_2097_);
lean_dec_ref_known(v___x_2089_, 1);
v_fst_2098_ = lean_ctor_get(v_val_2097_, 0);
v_snd_2099_ = lean_ctor_get(v_val_2097_, 1);
v_isSharedCheck_2110_ = !lean_is_exclusive(v_val_2097_);
if (v_isSharedCheck_2110_ == 0)
{
v___x_2101_ = v_val_2097_;
v_isShared_2102_ = v_isSharedCheck_2110_;
goto v_resetjp_2100_;
}
else
{
lean_inc(v_snd_2099_);
lean_inc(v_fst_2098_);
lean_dec(v_val_2097_);
v___x_2101_ = lean_box(0);
v_isShared_2102_ = v_isSharedCheck_2110_;
goto v_resetjp_2100_;
}
v_resetjp_2100_:
{
lean_object* v___x_2104_; 
if (v_isShared_2102_ == 0)
{
v___x_2104_ = v___x_2101_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2109_; 
v_reuseFailAlloc_2109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2109_, 0, v_fst_2098_);
lean_ctor_set(v_reuseFailAlloc_2109_, 1, v_snd_2099_);
v___x_2104_ = v_reuseFailAlloc_2109_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
lean_object* v___x_2105_; lean_object* v___x_2107_; 
v___x_2105_ = lean_array_set(v_entries_2086_, v_j_2065_, v___x_2104_);
lean_dec(v_j_2065_);
if (v_isShared_2080_ == 0)
{
lean_ctor_set(v___x_2079_, 0, v___x_2105_);
v___x_2107_ = v___x_2079_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v___x_2105_);
v___x_2107_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
return v___x_2107_;
}
}
}
}
}
}
}
default: 
{
lean_dec(v_j_2065_);
return v_x_2058_;
}
}
}
else
{
lean_object* v_ks_2114_; lean_object* v_vs_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2129_; 
v_ks_2114_ = lean_ctor_get(v_x_2058_, 0);
v_vs_2115_ = lean_ctor_get(v_x_2058_, 1);
v_isSharedCheck_2129_ = !lean_is_exclusive(v_x_2058_);
if (v_isSharedCheck_2129_ == 0)
{
v___x_2117_ = v_x_2058_;
v_isShared_2118_ = v_isSharedCheck_2129_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_vs_2115_);
lean_inc(v_ks_2114_);
lean_dec(v_x_2058_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2129_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2119_; 
v___x_2119_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(v_ks_2114_, v_x_2060_);
if (lean_obj_tag(v___x_2119_) == 0)
{
lean_object* v___x_2121_; 
if (v_isShared_2118_ == 0)
{
v___x_2121_ = v___x_2117_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_ks_2114_);
lean_ctor_set(v_reuseFailAlloc_2122_, 1, v_vs_2115_);
v___x_2121_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
return v___x_2121_;
}
}
else
{
lean_object* v_val_2123_; lean_object* v_keys_x27_2124_; lean_object* v_vals_x27_2125_; lean_object* v___x_2127_; 
v_val_2123_ = lean_ctor_get(v___x_2119_, 0);
lean_inc_n(v_val_2123_, 2);
lean_dec_ref_known(v___x_2119_, 1);
v_keys_x27_2124_ = l_Array_eraseIdx___redArg(v_ks_2114_, v_val_2123_);
v_vals_x27_2125_ = l_Array_eraseIdx___redArg(v_vs_2115_, v_val_2123_);
if (v_isShared_2118_ == 0)
{
lean_ctor_set(v___x_2117_, 1, v_vals_x27_2125_);
lean_ctor_set(v___x_2117_, 0, v_keys_x27_2124_);
v___x_2127_ = v___x_2117_;
goto v_reusejp_2126_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_keys_x27_2124_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v_vals_x27_2125_);
v___x_2127_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2126_;
}
v_reusejp_2126_:
{
return v___x_2127_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg___boxed(lean_object* v_x_2130_, lean_object* v_x_2131_, lean_object* v_x_2132_){
_start:
{
size_t v_x_2640__boxed_2133_; lean_object* v_res_2134_; 
v_x_2640__boxed_2133_ = lean_unbox_usize(v_x_2131_);
lean_dec(v_x_2131_);
v_res_2134_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2130_, v_x_2640__boxed_2133_, v_x_2132_);
lean_dec(v_x_2132_);
return v_res_2134_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(lean_object* v_x_2135_, lean_object* v_x_2136_){
_start:
{
uint64_t v___x_2137_; size_t v_h_2138_; lean_object* v___x_2139_; 
v___x_2137_ = l_Lean_instHashableFVarId_hash(v_x_2136_);
v_h_2138_ = lean_uint64_to_usize(v___x_2137_);
v___x_2139_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2135_, v_h_2138_, v_x_2136_);
return v___x_2139_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg___boxed(lean_object* v_x_2140_, lean_object* v_x_2141_){
_start:
{
lean_object* v_res_2142_; 
v_res_2142_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_x_2140_, v_x_2141_);
lean_dec(v_x_2141_);
return v_res_2142_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase(lean_object* v_lctx_2143_, lean_object* v_fvarId_2144_){
_start:
{
lean_object* v_fvarIdToDecl_2145_; lean_object* v_decls_2146_; lean_object* v_auxDeclToFullName_2147_; lean_object* v___x_2148_; 
v_fvarIdToDecl_2145_ = lean_ctor_get(v_lctx_2143_, 0);
v_decls_2146_ = lean_ctor_get(v_lctx_2143_, 1);
v_auxDeclToFullName_2147_ = lean_ctor_get(v_lctx_2143_, 2);
v___x_2148_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_2145_, v_fvarId_2144_);
if (lean_obj_tag(v___x_2148_) == 0)
{
return v_lctx_2143_;
}
else
{
lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2168_; 
lean_inc(v_auxDeclToFullName_2147_);
lean_inc_ref(v_decls_2146_);
lean_inc_ref(v_fvarIdToDecl_2145_);
v_isSharedCheck_2168_ = !lean_is_exclusive(v_lctx_2143_);
if (v_isSharedCheck_2168_ == 0)
{
lean_object* v_unused_2169_; lean_object* v_unused_2170_; lean_object* v_unused_2171_; 
v_unused_2169_ = lean_ctor_get(v_lctx_2143_, 2);
lean_dec(v_unused_2169_);
v_unused_2170_ = lean_ctor_get(v_lctx_2143_, 1);
lean_dec(v_unused_2170_);
v_unused_2171_ = lean_ctor_get(v_lctx_2143_, 0);
lean_dec(v_unused_2171_);
v___x_2150_ = v_lctx_2143_;
v_isShared_2151_ = v_isSharedCheck_2168_;
goto v_resetjp_2149_;
}
else
{
lean_dec(v_lctx_2143_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2168_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
lean_object* v_val_2152_; lean_object* v___x_2153_; lean_object* v___y_2155_; lean_object* v_index_2167_; 
v_val_2152_ = lean_ctor_get(v___x_2148_, 0);
lean_inc(v_val_2152_);
lean_dec_ref_known(v___x_2148_, 1);
v___x_2153_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_fvarIdToDecl_2145_, v_fvarId_2144_);
v_index_2167_ = lean_ctor_get(v_val_2152_, 0);
lean_inc(v_index_2167_);
v___y_2155_ = v_index_2167_;
goto v___jp_2154_;
v___jp_2154_:
{
lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; uint8_t v___x_2159_; 
v___x_2156_ = lean_box(0);
v___x_2157_ = l_Lean_PersistentArray_set___redArg(v_decls_2146_, v___y_2155_, v___x_2156_);
lean_dec(v___y_2155_);
v___x_2158_ = l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(v___x_2157_);
v___x_2159_ = l_Lean_LocalDecl_isAuxDecl(v_val_2152_);
lean_dec(v_val_2152_);
if (v___x_2159_ == 0)
{
lean_object* v___x_2161_; 
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 1, v___x_2158_);
lean_ctor_set(v___x_2150_, 0, v___x_2153_);
v___x_2161_ = v___x_2150_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v___x_2153_);
lean_ctor_set(v_reuseFailAlloc_2162_, 1, v___x_2158_);
lean_ctor_set(v_reuseFailAlloc_2162_, 2, v_auxDeclToFullName_2147_);
v___x_2161_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
return v___x_2161_;
}
}
else
{
lean_object* v___x_2163_; lean_object* v___x_2165_; 
v___x_2163_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_fvarId_2144_, v_auxDeclToFullName_2147_);
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 2, v___x_2163_);
lean_ctor_set(v___x_2150_, 1, v___x_2158_);
lean_ctor_set(v___x_2150_, 0, v___x_2153_);
v___x_2165_ = v___x_2150_;
goto v_reusejp_2164_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v___x_2153_);
lean_ctor_set(v_reuseFailAlloc_2166_, 1, v___x_2158_);
lean_ctor_set(v_reuseFailAlloc_2166_, 2, v___x_2163_);
v___x_2165_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2164_;
}
v_reusejp_2164_:
{
return v___x_2165_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase___boxed(lean_object* v_lctx_2172_, lean_object* v_fvarId_2173_){
_start:
{
lean_object* v_res_2174_; 
v_res_2174_ = l_Lean_LocalContext_erase(v_lctx_2172_, v_fvarId_2173_);
lean_dec(v_fvarId_2173_);
return v_res_2174_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(lean_object* v_00_u03b2_2175_, lean_object* v_x_2176_, lean_object* v_x_2177_){
_start:
{
lean_object* v___x_2178_; 
v___x_2178_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_x_2176_, v_x_2177_);
return v___x_2178_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___boxed(lean_object* v_00_u03b2_2179_, lean_object* v_x_2180_, lean_object* v_x_2181_){
_start:
{
lean_object* v_res_2182_; 
v_res_2182_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(v_00_u03b2_2179_, v_x_2180_, v_x_2181_);
lean_dec(v_x_2181_);
return v_res_2182_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(lean_object* v_00_u03b2_2183_, lean_object* v_k_2184_, lean_object* v_t_2185_, lean_object* v_h_2186_){
_start:
{
lean_object* v___x_2187_; 
v___x_2187_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_2184_, v_t_2185_);
return v___x_2187_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___boxed(lean_object* v_00_u03b2_2188_, lean_object* v_k_2189_, lean_object* v_t_2190_, lean_object* v_h_2191_){
_start:
{
lean_object* v_res_2192_; 
v_res_2192_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(v_00_u03b2_2188_, v_k_2189_, v_t_2190_, v_h_2191_);
lean_dec(v_k_2189_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(lean_object* v_00_u03b2_2193_, lean_object* v_x_2194_, size_t v_x_2195_, lean_object* v_x_2196_){
_start:
{
lean_object* v___x_2197_; 
v___x_2197_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2194_, v_x_2195_, v_x_2196_);
return v___x_2197_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2198_, lean_object* v_x_2199_, lean_object* v_x_2200_, lean_object* v_x_2201_){
_start:
{
size_t v_x_2862__boxed_2202_; lean_object* v_res_2203_; 
v_x_2862__boxed_2202_ = lean_unbox_usize(v_x_2200_);
lean_dec(v_x_2200_);
v_res_2203_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(v_00_u03b2_2198_, v_x_2199_, v_x_2862__boxed_2202_, v_x_2201_);
lean_dec(v_x_2201_);
return v_res_2203_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_pop(lean_object* v_lctx_2204_){
_start:
{
lean_object* v_decls_2205_; lean_object* v_fvarIdToDecl_2206_; lean_object* v_auxDeclToFullName_2207_; lean_object* v_size_2208_; lean_object* v___x_2209_; uint8_t v___x_2210_; 
v_decls_2205_ = lean_ctor_get(v_lctx_2204_, 1);
v_fvarIdToDecl_2206_ = lean_ctor_get(v_lctx_2204_, 0);
v_auxDeclToFullName_2207_ = lean_ctor_get(v_lctx_2204_, 2);
v_size_2208_ = lean_ctor_get(v_decls_2205_, 2);
v___x_2209_ = lean_unsigned_to_nat(0u);
v___x_2210_ = lean_nat_dec_eq(v_size_2208_, v___x_2209_);
if (v___x_2210_ == 0)
{
lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
v___x_2211_ = lean_box(0);
v___x_2212_ = lean_unsigned_to_nat(1u);
v___x_2213_ = lean_nat_sub(v_size_2208_, v___x_2212_);
v___x_2214_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2211_, v_decls_2205_, v___x_2213_);
lean_dec(v___x_2213_);
if (lean_obj_tag(v___x_2214_) == 0)
{
return v_lctx_2204_;
}
else
{
lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2233_; 
lean_inc(v_auxDeclToFullName_2207_);
lean_inc_ref(v_fvarIdToDecl_2206_);
lean_inc_ref(v_decls_2205_);
v_isSharedCheck_2233_ = !lean_is_exclusive(v_lctx_2204_);
if (v_isSharedCheck_2233_ == 0)
{
lean_object* v_unused_2234_; lean_object* v_unused_2235_; lean_object* v_unused_2236_; 
v_unused_2234_ = lean_ctor_get(v_lctx_2204_, 2);
lean_dec(v_unused_2234_);
v_unused_2235_ = lean_ctor_get(v_lctx_2204_, 1);
lean_dec(v_unused_2235_);
v_unused_2236_ = lean_ctor_get(v_lctx_2204_, 0);
lean_dec(v_unused_2236_);
v___x_2216_ = v_lctx_2204_;
v_isShared_2217_ = v_isSharedCheck_2233_;
goto v_resetjp_2215_;
}
else
{
lean_dec(v_lctx_2204_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2233_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
lean_object* v_val_2218_; lean_object* v___y_2220_; lean_object* v_fvarId_2232_; 
v_val_2218_ = lean_ctor_get(v___x_2214_, 0);
lean_inc(v_val_2218_);
lean_dec_ref_known(v___x_2214_, 1);
v_fvarId_2232_ = lean_ctor_get(v_val_2218_, 1);
lean_inc(v_fvarId_2232_);
v___y_2220_ = v_fvarId_2232_;
goto v___jp_2219_;
v___jp_2219_:
{
lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; uint8_t v___x_2224_; 
v___x_2221_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_fvarIdToDecl_2206_, v___y_2220_);
v___x_2222_ = l_Lean_PersistentArray_pop___redArg(v_decls_2205_);
v___x_2223_ = l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(v___x_2222_);
v___x_2224_ = l_Lean_LocalDecl_isAuxDecl(v_val_2218_);
lean_dec(v_val_2218_);
if (v___x_2224_ == 0)
{
lean_object* v___x_2226_; 
lean_dec(v___y_2220_);
if (v_isShared_2217_ == 0)
{
lean_ctor_set(v___x_2216_, 1, v___x_2223_);
lean_ctor_set(v___x_2216_, 0, v___x_2221_);
v___x_2226_ = v___x_2216_;
goto v_reusejp_2225_;
}
else
{
lean_object* v_reuseFailAlloc_2227_; 
v_reuseFailAlloc_2227_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2227_, 0, v___x_2221_);
lean_ctor_set(v_reuseFailAlloc_2227_, 1, v___x_2223_);
lean_ctor_set(v_reuseFailAlloc_2227_, 2, v_auxDeclToFullName_2207_);
v___x_2226_ = v_reuseFailAlloc_2227_;
goto v_reusejp_2225_;
}
v_reusejp_2225_:
{
return v___x_2226_;
}
}
else
{
lean_object* v___x_2228_; lean_object* v___x_2230_; 
v___x_2228_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v___y_2220_, v_auxDeclToFullName_2207_);
lean_dec(v___y_2220_);
if (v_isShared_2217_ == 0)
{
lean_ctor_set(v___x_2216_, 2, v___x_2228_);
lean_ctor_set(v___x_2216_, 1, v___x_2223_);
lean_ctor_set(v___x_2216_, 0, v___x_2221_);
v___x_2230_ = v___x_2216_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2231_; 
v_reuseFailAlloc_2231_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2231_, 0, v___x_2221_);
lean_ctor_set(v_reuseFailAlloc_2231_, 1, v___x_2223_);
lean_ctor_set(v_reuseFailAlloc_2231_, 2, v___x_2228_);
v___x_2230_ = v_reuseFailAlloc_2231_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
return v___x_2230_;
}
}
}
}
}
}
else
{
return v_lctx_2204_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(lean_object* v_userName_2237_, lean_object* v_as_2238_, lean_object* v_i_2239_){
_start:
{
lean_object* v_zero_2240_; uint8_t v_isZero_2241_; 
v_zero_2240_ = lean_unsigned_to_nat(0u);
v_isZero_2241_ = lean_nat_dec_eq(v_i_2239_, v_zero_2240_);
if (v_isZero_2241_ == 1)
{
lean_object* v___x_2242_; 
lean_dec(v_i_2239_);
v___x_2242_ = lean_box(0);
return v___x_2242_;
}
else
{
lean_object* v_one_2243_; lean_object* v_n_2244_; lean_object* v___x_2245_; lean_object* v___y_2247_; 
v_one_2243_ = lean_unsigned_to_nat(1u);
v_n_2244_ = lean_nat_sub(v_i_2239_, v_one_2243_);
lean_dec(v_i_2239_);
v___x_2245_ = lean_array_fget_borrowed(v_as_2238_, v_n_2244_);
if (lean_obj_tag(v___x_2245_) == 0)
{
v_i_2239_ = v_n_2244_;
goto _start;
}
else
{
lean_object* v_val_2251_; lean_object* v_userName_2252_; 
v_val_2251_ = lean_ctor_get(v___x_2245_, 0);
v_userName_2252_ = lean_ctor_get(v_val_2251_, 2);
v___y_2247_ = v_userName_2252_;
goto v___jp_2246_;
}
v___jp_2246_:
{
uint8_t v___x_2248_; 
v___x_2248_ = lean_name_eq(v___y_2247_, v_userName_2237_);
if (v___x_2248_ == 0)
{
v_i_2239_ = v_n_2244_;
goto _start;
}
else
{
lean_dec(v_n_2244_);
lean_inc(v___x_2245_);
return v___x_2245_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_userName_2253_, lean_object* v_as_2254_, lean_object* v_i_2255_){
_start:
{
lean_object* v_res_2256_; 
v_res_2256_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2253_, v_as_2254_, v_i_2255_);
lean_dec_ref(v_as_2254_);
lean_dec(v_userName_2253_);
return v_res_2256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(lean_object* v_userName_2257_, lean_object* v_as_2258_, lean_object* v_i_2259_){
_start:
{
lean_object* v_zero_2260_; uint8_t v_isZero_2261_; 
v_zero_2260_ = lean_unsigned_to_nat(0u);
v_isZero_2261_ = lean_nat_dec_eq(v_i_2259_, v_zero_2260_);
if (v_isZero_2261_ == 1)
{
lean_object* v___x_2262_; 
lean_dec(v_i_2259_);
v___x_2262_ = lean_box(0);
return v___x_2262_;
}
else
{
lean_object* v_one_2263_; lean_object* v_n_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; 
v_one_2263_ = lean_unsigned_to_nat(1u);
v_n_2264_ = lean_nat_sub(v_i_2259_, v_one_2263_);
lean_dec(v_i_2259_);
v___x_2265_ = lean_array_fget_borrowed(v_as_2258_, v_n_2264_);
v___x_2266_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2257_, v___x_2265_);
if (lean_obj_tag(v___x_2266_) == 0)
{
v_i_2259_ = v_n_2264_;
goto _start;
}
else
{
lean_dec(v_n_2264_);
return v___x_2266_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(lean_object* v_userName_2268_, lean_object* v_x_2269_){
_start:
{
if (lean_obj_tag(v_x_2269_) == 0)
{
lean_object* v_cs_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; 
v_cs_2270_ = lean_ctor_get(v_x_2269_, 0);
v___x_2271_ = lean_array_get_size(v_cs_2270_);
v___x_2272_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2268_, v_cs_2270_, v___x_2271_);
return v___x_2272_;
}
else
{
lean_object* v_vs_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v_vs_2273_ = lean_ctor_get(v_x_2269_, 0);
v___x_2274_ = lean_array_get_size(v_vs_2273_);
v___x_2275_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2268_, v_vs_2273_, v___x_2274_);
return v___x_2275_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1___boxed(lean_object* v_userName_2276_, lean_object* v_x_2277_){
_start:
{
lean_object* v_res_2278_; 
v_res_2278_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2276_, v_x_2277_);
lean_dec_ref(v_x_2277_);
lean_dec(v_userName_2276_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_userName_2279_, lean_object* v_as_2280_, lean_object* v_i_2281_){
_start:
{
lean_object* v_res_2282_; 
v_res_2282_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2279_, v_as_2280_, v_i_2281_);
lean_dec_ref(v_as_2280_);
lean_dec(v_userName_2279_);
return v_res_2282_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(lean_object* v_userName_2283_, lean_object* v_t_2284_){
_start:
{
lean_object* v_root_2285_; lean_object* v_tail_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; 
v_root_2285_ = lean_ctor_get(v_t_2284_, 0);
v_tail_2286_ = lean_ctor_get(v_t_2284_, 1);
v___x_2287_ = lean_array_get_size(v_tail_2286_);
v___x_2288_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2283_, v_tail_2286_, v___x_2287_);
if (lean_obj_tag(v___x_2288_) == 0)
{
lean_object* v___x_2289_; 
v___x_2289_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2283_, v_root_2285_);
return v___x_2289_;
}
else
{
return v___x_2288_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0___boxed(lean_object* v_userName_2290_, lean_object* v_t_2291_){
_start:
{
lean_object* v_res_2292_; 
v_res_2292_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(v_userName_2290_, v_t_2291_);
lean_dec_ref(v_t_2291_);
lean_dec(v_userName_2290_);
return v_res_2292_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f(lean_object* v_lctx_2293_, lean_object* v_userName_2294_){
_start:
{
lean_object* v_decls_2295_; lean_object* v___x_2296_; 
v_decls_2295_ = lean_ctor_get(v_lctx_2293_, 1);
v___x_2296_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(v_userName_2294_, v_decls_2295_);
return v___x_2296_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f___boxed(lean_object* v_lctx_2297_, lean_object* v_userName_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2297_, v_userName_2298_);
lean_dec(v_userName_2298_);
lean_dec_ref(v_lctx_2297_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(lean_object* v_userName_2300_, lean_object* v_as_2301_, lean_object* v_i_2302_, lean_object* v_a_2303_){
_start:
{
lean_object* v___x_2304_; 
v___x_2304_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2300_, v_as_2301_, v_i_2302_);
return v___x_2304_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___boxed(lean_object* v_userName_2305_, lean_object* v_as_2306_, lean_object* v_i_2307_, lean_object* v_a_2308_){
_start:
{
lean_object* v_res_2309_; 
v_res_2309_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(v_userName_2305_, v_as_2306_, v_i_2307_, v_a_2308_);
lean_dec_ref(v_as_2306_);
lean_dec(v_userName_2305_);
return v_res_2309_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(lean_object* v_userName_2310_, lean_object* v_as_2311_, lean_object* v_i_2312_, lean_object* v_a_2313_){
_start:
{
lean_object* v___x_2314_; 
v___x_2314_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2310_, v_as_2311_, v_i_2312_);
return v___x_2314_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___boxed(lean_object* v_userName_2315_, lean_object* v_as_2316_, lean_object* v_i_2317_, lean_object* v_a_2318_){
_start:
{
lean_object* v_res_2319_; 
v_res_2319_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(v_userName_2315_, v_as_2316_, v_i_2317_, v_a_2318_);
lean_dec_ref(v_as_2316_);
lean_dec(v_userName_2315_);
return v_res_2319_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21(lean_object* v_lctx_2323_, lean_object* v_userName_2324_){
_start:
{
lean_object* v___x_2325_; 
v___x_2325_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2323_, v_userName_2324_);
if (lean_obj_tag(v___x_2325_) == 0)
{
lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; uint8_t v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2326_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_2327_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__0));
v___x_2328_ = lean_unsigned_to_nat(419u);
v___x_2329_ = lean_unsigned_to_nat(17u);
v___x_2330_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__1));
v___x_2331_ = 1;
v___x_2332_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_userName_2324_, v___x_2331_);
v___x_2333_ = lean_string_append(v___x_2330_, v___x_2332_);
lean_dec_ref(v___x_2332_);
v___x_2334_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__2));
v___x_2335_ = lean_string_append(v___x_2333_, v___x_2334_);
v___x_2336_ = l_mkPanicMessageWithDecl(v___x_2326_, v___x_2327_, v___x_2328_, v___x_2329_, v___x_2335_);
lean_dec_ref(v___x_2335_);
v___x_2337_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_2336_);
return v___x_2337_;
}
else
{
lean_object* v_val_2338_; 
lean_dec(v_userName_2324_);
v_val_2338_ = lean_ctor_get(v___x_2325_, 0);
lean_inc(v_val_2338_);
lean_dec_ref_known(v___x_2325_, 1);
return v_val_2338_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21___boxed(lean_object* v_lctx_2339_, lean_object* v_userName_2340_){
_start:
{
lean_object* v_res_2341_; 
v_res_2341_ = l_Lean_LocalContext_getFromUserName_x21(v_lctx_2339_, v_userName_2340_);
lean_dec_ref(v_lctx_2339_);
return v_res_2341_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_usesUserName(lean_object* v_lctx_2342_, lean_object* v_userName_2343_){
_start:
{
lean_object* v___x_2344_; 
v___x_2344_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2342_, v_userName_2343_);
if (lean_obj_tag(v___x_2344_) == 0)
{
uint8_t v___x_2345_; 
v___x_2345_ = 0;
return v___x_2345_;
}
else
{
uint8_t v___x_2346_; 
lean_dec_ref_known(v___x_2344_, 1);
v___x_2346_ = 1;
return v___x_2346_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_usesUserName___boxed(lean_object* v_lctx_2347_, lean_object* v_userName_2348_){
_start:
{
uint8_t v_res_2349_; lean_object* v_r_2350_; 
v_res_2349_ = l_Lean_LocalContext_usesUserName(v_lctx_2347_, v_userName_2348_);
lean_dec(v_userName_2348_);
lean_dec_ref(v_lctx_2347_);
v_r_2350_ = lean_box(v_res_2349_);
return v_r_2350_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(lean_object* v_lctx_2351_, lean_object* v_suggestion_2352_, lean_object* v_i_2353_){
_start:
{
lean_object* v_curr_2354_; uint8_t v___x_2355_; 
lean_inc(v_i_2353_);
lean_inc(v_suggestion_2352_);
v_curr_2354_ = lean_name_append_index_after(v_suggestion_2352_, v_i_2353_);
v___x_2355_ = l_Lean_LocalContext_usesUserName(v_lctx_2351_, v_curr_2354_);
if (v___x_2355_ == 0)
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; 
lean_dec(v_suggestion_2352_);
v___x_2356_ = lean_unsigned_to_nat(1u);
v___x_2357_ = lean_nat_add(v_i_2353_, v___x_2356_);
lean_dec(v_i_2353_);
v___x_2358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2358_, 0, v_curr_2354_);
lean_ctor_set(v___x_2358_, 1, v___x_2357_);
return v___x_2358_;
}
else
{
lean_object* v___x_2359_; lean_object* v___x_2360_; 
lean_dec(v_curr_2354_);
v___x_2359_ = lean_unsigned_to_nat(1u);
v___x_2360_ = lean_nat_add(v_i_2353_, v___x_2359_);
lean_dec(v_i_2353_);
v_i_2353_ = v___x_2360_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux___boxed(lean_object* v_lctx_2362_, lean_object* v_suggestion_2363_, lean_object* v_i_2364_){
_start:
{
lean_object* v_res_2365_; 
v_res_2365_ = l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(v_lctx_2362_, v_suggestion_2363_, v_i_2364_);
lean_dec_ref(v_lctx_2362_);
return v_res_2365_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName(lean_object* v_lctx_2366_, lean_object* v_suggestion_2367_){
_start:
{
lean_object* v_suggestion_2368_; uint8_t v___x_2369_; 
v_suggestion_2368_ = l_Lean_Name_eraseMacroScopes(v_suggestion_2367_);
v___x_2369_ = l_Lean_LocalContext_usesUserName(v_lctx_2366_, v_suggestion_2368_);
if (v___x_2369_ == 0)
{
return v_suggestion_2368_;
}
else
{
lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v_fst_2372_; 
v___x_2370_ = lean_unsigned_to_nat(1u);
v___x_2371_ = l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(v_lctx_2366_, v_suggestion_2368_, v___x_2370_);
v_fst_2372_ = lean_ctor_get(v___x_2371_, 0);
lean_inc(v_fst_2372_);
lean_dec_ref(v___x_2371_);
return v_fst_2372_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName___boxed(lean_object* v_lctx_2373_, lean_object* v_suggestion_2374_){
_start:
{
lean_object* v_res_2375_; 
v_res_2375_ = l_Lean_LocalContext_getUnusedName(v_lctx_2373_, v_suggestion_2374_);
lean_dec(v_suggestion_2374_);
lean_dec_ref(v_lctx_2373_);
return v_res_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl(lean_object* v_lctx_2376_){
_start:
{
lean_object* v_decls_2377_; lean_object* v_size_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; uint8_t v___x_2382_; 
v_decls_2377_ = lean_ctor_get(v_lctx_2376_, 1);
v_size_2378_ = lean_ctor_get(v_decls_2377_, 2);
v___x_2379_ = lean_box(0);
v___x_2380_ = lean_unsigned_to_nat(1u);
v___x_2381_ = lean_nat_sub(v_size_2378_, v___x_2380_);
v___x_2382_ = lean_nat_dec_lt(v___x_2381_, v_size_2378_);
if (v___x_2382_ == 0)
{
lean_object* v___x_2383_; 
lean_dec(v___x_2381_);
v___x_2383_ = l_outOfBounds___redArg(v___x_2379_);
return v___x_2383_;
}
else
{
lean_object* v___x_2384_; 
v___x_2384_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2379_, v_decls_2377_, v___x_2381_);
lean_dec(v___x_2381_);
return v___x_2384_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl___boxed(lean_object* v_lctx_2385_){
_start:
{
lean_object* v_res_2386_; 
v_res_2386_ = l_Lean_LocalContext_lastDecl(v_lctx_2385_);
lean_dec_ref(v_lctx_2385_);
return v_res_2386_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName(lean_object* v_lctx_2387_, lean_object* v_fvarId_2388_, lean_object* v_userName_2389_){
_start:
{
lean_object* v_fvarIdToDecl_2390_; lean_object* v_decls_2391_; lean_object* v_auxDeclToFullName_2392_; lean_object* v_decl_2393_; lean_object* v___x_2395_; uint8_t v_isShared_2396_; uint8_t v_isSharedCheck_2411_; 
v_fvarIdToDecl_2390_ = lean_ctor_get(v_lctx_2387_, 0);
lean_inc_ref(v_fvarIdToDecl_2390_);
v_decls_2391_ = lean_ctor_get(v_lctx_2387_, 1);
lean_inc_ref(v_decls_2391_);
v_auxDeclToFullName_2392_ = lean_ctor_get(v_lctx_2387_, 2);
lean_inc(v_auxDeclToFullName_2392_);
v_decl_2393_ = l_Lean_LocalContext_get_x21(v_lctx_2387_, v_fvarId_2388_);
v_isSharedCheck_2411_ = !lean_is_exclusive(v_lctx_2387_);
if (v_isSharedCheck_2411_ == 0)
{
lean_object* v_unused_2412_; lean_object* v_unused_2413_; lean_object* v_unused_2414_; 
v_unused_2412_ = lean_ctor_get(v_lctx_2387_, 2);
lean_dec(v_unused_2412_);
v_unused_2413_ = lean_ctor_get(v_lctx_2387_, 1);
lean_dec(v_unused_2413_);
v_unused_2414_ = lean_ctor_get(v_lctx_2387_, 0);
lean_dec(v_unused_2414_);
v___x_2395_ = v_lctx_2387_;
v_isShared_2396_ = v_isSharedCheck_2411_;
goto v_resetjp_2394_;
}
else
{
lean_dec(v_lctx_2387_);
v___x_2395_ = lean_box(0);
v_isShared_2396_ = v_isSharedCheck_2411_;
goto v_resetjp_2394_;
}
v_resetjp_2394_:
{
lean_object* v_decl_2397_; lean_object* v___y_2399_; lean_object* v___y_2400_; lean_object* v___y_2407_; lean_object* v_fvarId_2410_; 
v_decl_2397_ = l_Lean_LocalDecl_setUserName(v_decl_2393_, v_userName_2389_);
v_fvarId_2410_ = lean_ctor_get(v_decl_2397_, 1);
lean_inc(v_fvarId_2410_);
v___y_2407_ = v_fvarId_2410_;
goto v___jp_2406_;
v___jp_2398_:
{
lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2404_; 
v___x_2401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2401_, 0, v_decl_2397_);
v___x_2402_ = l_Lean_PersistentArray_set___redArg(v_decls_2391_, v___y_2400_, v___x_2401_);
lean_dec(v___y_2400_);
if (v_isShared_2396_ == 0)
{
lean_ctor_set(v___x_2395_, 1, v___x_2402_);
lean_ctor_set(v___x_2395_, 0, v___y_2399_);
v___x_2404_ = v___x_2395_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___y_2399_);
lean_ctor_set(v_reuseFailAlloc_2405_, 1, v___x_2402_);
lean_ctor_set(v_reuseFailAlloc_2405_, 2, v_auxDeclToFullName_2392_);
v___x_2404_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
return v___x_2404_;
}
}
v___jp_2406_:
{
lean_object* v___x_2408_; lean_object* v_index_2409_; 
lean_inc_ref(v_decl_2397_);
v___x_2408_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2390_, v___y_2407_, v_decl_2397_);
v_index_2409_ = lean_ctor_get(v_decl_2397_, 0);
lean_inc(v_index_2409_);
v___y_2399_ = v___x_2408_;
v___y_2400_ = v_index_2409_;
goto v___jp_2398_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName___boxed(lean_object* v_lctx_2415_, lean_object* v_fvarId_2416_, lean_object* v_userName_2417_){
_start:
{
lean_object* v_res_2418_; 
v_res_2418_ = l_Lean_LocalContext_setUserName(v_lctx_2415_, v_fvarId_2416_, v_userName_2417_);
lean_dec(v_fvarId_2416_);
return v_res_2418_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName(lean_object* v_lctx_2419_, lean_object* v_fromName_2420_, lean_object* v_toName_2421_){
_start:
{
lean_object* v_fvarIdToDecl_2422_; lean_object* v_decls_2423_; lean_object* v_auxDeclToFullName_2424_; lean_object* v___x_2425_; 
v_fvarIdToDecl_2422_ = lean_ctor_get(v_lctx_2419_, 0);
v_decls_2423_ = lean_ctor_get(v_lctx_2419_, 1);
v_auxDeclToFullName_2424_ = lean_ctor_get(v_lctx_2419_, 2);
v___x_2425_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2419_, v_fromName_2420_);
if (lean_obj_tag(v___x_2425_) == 0)
{
lean_dec(v_toName_2421_);
return v_lctx_2419_;
}
else
{
lean_object* v___x_2427_; uint8_t v_isShared_2428_; uint8_t v_isSharedCheck_2450_; 
lean_inc(v_auxDeclToFullName_2424_);
lean_inc_ref(v_decls_2423_);
lean_inc_ref(v_fvarIdToDecl_2422_);
v_isSharedCheck_2450_ = !lean_is_exclusive(v_lctx_2419_);
if (v_isSharedCheck_2450_ == 0)
{
lean_object* v_unused_2451_; lean_object* v_unused_2452_; lean_object* v_unused_2453_; 
v_unused_2451_ = lean_ctor_get(v_lctx_2419_, 2);
lean_dec(v_unused_2451_);
v_unused_2452_ = lean_ctor_get(v_lctx_2419_, 1);
lean_dec(v_unused_2452_);
v_unused_2453_ = lean_ctor_get(v_lctx_2419_, 0);
lean_dec(v_unused_2453_);
v___x_2427_ = v_lctx_2419_;
v_isShared_2428_ = v_isSharedCheck_2450_;
goto v_resetjp_2426_;
}
else
{
lean_dec(v_lctx_2419_);
v___x_2427_ = lean_box(0);
v_isShared_2428_ = v_isSharedCheck_2450_;
goto v_resetjp_2426_;
}
v_resetjp_2426_:
{
lean_object* v_val_2429_; lean_object* v___x_2431_; uint8_t v_isShared_2432_; uint8_t v_isSharedCheck_2449_; 
v_val_2429_ = lean_ctor_get(v___x_2425_, 0);
v_isSharedCheck_2449_ = !lean_is_exclusive(v___x_2425_);
if (v_isSharedCheck_2449_ == 0)
{
v___x_2431_ = v___x_2425_;
v_isShared_2432_ = v_isSharedCheck_2449_;
goto v_resetjp_2430_;
}
else
{
lean_inc(v_val_2429_);
lean_dec(v___x_2425_);
v___x_2431_ = lean_box(0);
v_isShared_2432_ = v_isSharedCheck_2449_;
goto v_resetjp_2430_;
}
v_resetjp_2430_:
{
lean_object* v_decl_2433_; lean_object* v___y_2435_; lean_object* v___y_2436_; lean_object* v___y_2445_; lean_object* v_fvarId_2448_; 
v_decl_2433_ = l_Lean_LocalDecl_setUserName(v_val_2429_, v_toName_2421_);
v_fvarId_2448_ = lean_ctor_get(v_decl_2433_, 1);
lean_inc(v_fvarId_2448_);
v___y_2445_ = v_fvarId_2448_;
goto v___jp_2444_;
v___jp_2434_:
{
lean_object* v___x_2438_; 
if (v_isShared_2432_ == 0)
{
lean_ctor_set(v___x_2431_, 0, v_decl_2433_);
v___x_2438_ = v___x_2431_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v_decl_2433_);
v___x_2438_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
lean_object* v___x_2439_; lean_object* v___x_2441_; 
v___x_2439_ = l_Lean_PersistentArray_set___redArg(v_decls_2423_, v___y_2436_, v___x_2438_);
lean_dec(v___y_2436_);
if (v_isShared_2428_ == 0)
{
lean_ctor_set(v___x_2427_, 1, v___x_2439_);
lean_ctor_set(v___x_2427_, 0, v___y_2435_);
v___x_2441_ = v___x_2427_;
goto v_reusejp_2440_;
}
else
{
lean_object* v_reuseFailAlloc_2442_; 
v_reuseFailAlloc_2442_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2442_, 0, v___y_2435_);
lean_ctor_set(v_reuseFailAlloc_2442_, 1, v___x_2439_);
lean_ctor_set(v_reuseFailAlloc_2442_, 2, v_auxDeclToFullName_2424_);
v___x_2441_ = v_reuseFailAlloc_2442_;
goto v_reusejp_2440_;
}
v_reusejp_2440_:
{
return v___x_2441_;
}
}
}
v___jp_2444_:
{
lean_object* v___x_2446_; lean_object* v_index_2447_; 
lean_inc_ref(v_decl_2433_);
v___x_2446_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2422_, v___y_2445_, v_decl_2433_);
v_index_2447_ = lean_ctor_get(v_decl_2433_, 0);
lean_inc(v_index_2447_);
v___y_2435_ = v___x_2446_;
v___y_2436_ = v_index_2447_;
goto v___jp_2434_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName___boxed(lean_object* v_lctx_2454_, lean_object* v_fromName_2455_, lean_object* v_toName_2456_){
_start:
{
lean_object* v_res_2457_; 
v_res_2457_ = l_Lean_LocalContext_renameUserName(v_lctx_2454_, v_fromName_2455_, v_toName_2456_);
lean_dec(v_fromName_2455_);
return v_res_2457_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl(lean_object* v_lctx_2460_, lean_object* v_fvarId_2461_, lean_object* v_f_2462_){
_start:
{
lean_object* v_fvarIdToDecl_2463_; lean_object* v_decls_2464_; lean_object* v_auxDeclToFullName_2465_; lean_object* v___x_2466_; 
v_fvarIdToDecl_2463_ = lean_ctor_get(v_lctx_2460_, 0);
v_decls_2464_ = lean_ctor_get(v_lctx_2460_, 1);
v_auxDeclToFullName_2465_ = lean_ctor_get(v_lctx_2460_, 2);
v___x_2466_ = lean_local_ctx_find(v_lctx_2460_, v_fvarId_2461_);
if (lean_obj_tag(v___x_2466_) == 0)
{
lean_dec_ref(v_f_2462_);
return v_lctx_2460_;
}
else
{
lean_object* v___x_2468_; uint8_t v_isShared_2469_; uint8_t v_isSharedCheck_2493_; 
lean_inc(v_auxDeclToFullName_2465_);
lean_inc_ref(v_decls_2464_);
lean_inc_ref(v_fvarIdToDecl_2463_);
v_isSharedCheck_2493_ = !lean_is_exclusive(v_lctx_2460_);
if (v_isSharedCheck_2493_ == 0)
{
lean_object* v_unused_2494_; lean_object* v_unused_2495_; lean_object* v_unused_2496_; 
v_unused_2494_ = lean_ctor_get(v_lctx_2460_, 2);
lean_dec(v_unused_2494_);
v_unused_2495_ = lean_ctor_get(v_lctx_2460_, 1);
lean_dec(v_unused_2495_);
v_unused_2496_ = lean_ctor_get(v_lctx_2460_, 0);
lean_dec(v_unused_2496_);
v___x_2468_ = v_lctx_2460_;
v_isShared_2469_ = v_isSharedCheck_2493_;
goto v_resetjp_2467_;
}
else
{
lean_dec(v_lctx_2460_);
v___x_2468_ = lean_box(0);
v_isShared_2469_ = v_isSharedCheck_2493_;
goto v_resetjp_2467_;
}
v_resetjp_2467_:
{
lean_object* v_val_2470_; lean_object* v___x_2472_; uint8_t v_isShared_2473_; uint8_t v_isSharedCheck_2492_; 
v_val_2470_ = lean_ctor_get(v___x_2466_, 0);
v_isSharedCheck_2492_ = !lean_is_exclusive(v___x_2466_);
if (v_isSharedCheck_2492_ == 0)
{
v___x_2472_ = v___x_2466_;
v_isShared_2473_ = v_isSharedCheck_2492_;
goto v_resetjp_2471_;
}
else
{
lean_inc(v_val_2470_);
lean_dec(v___x_2466_);
v___x_2472_ = lean_box(0);
v_isShared_2473_ = v_isSharedCheck_2492_;
goto v_resetjp_2471_;
}
v_resetjp_2471_:
{
lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v_decl_2476_; lean_object* v___y_2478_; lean_object* v___y_2479_; lean_object* v___y_2488_; lean_object* v_fvarId_2491_; 
v___x_2474_ = ((lean_object*)(l_Lean_LocalContext_modifyLocalDecl___closed__0));
v___x_2475_ = ((lean_object*)(l_Lean_LocalContext_modifyLocalDecl___closed__1));
v_decl_2476_ = lean_apply_1(v_f_2462_, v_val_2470_);
v_fvarId_2491_ = lean_ctor_get(v_decl_2476_, 1);
lean_inc(v_fvarId_2491_);
v___y_2488_ = v_fvarId_2491_;
goto v___jp_2487_;
v___jp_2477_:
{
lean_object* v___x_2481_; 
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 0, v_decl_2476_);
v___x_2481_ = v___x_2472_;
goto v_reusejp_2480_;
}
else
{
lean_object* v_reuseFailAlloc_2486_; 
v_reuseFailAlloc_2486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2486_, 0, v_decl_2476_);
v___x_2481_ = v_reuseFailAlloc_2486_;
goto v_reusejp_2480_;
}
v_reusejp_2480_:
{
lean_object* v___x_2482_; lean_object* v___x_2484_; 
v___x_2482_ = l_Lean_PersistentArray_set___redArg(v_decls_2464_, v___y_2479_, v___x_2481_);
lean_dec(v___y_2479_);
if (v_isShared_2469_ == 0)
{
lean_ctor_set(v___x_2468_, 1, v___x_2482_);
lean_ctor_set(v___x_2468_, 0, v___y_2478_);
v___x_2484_ = v___x_2468_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2485_; 
v_reuseFailAlloc_2485_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2485_, 0, v___y_2478_);
lean_ctor_set(v_reuseFailAlloc_2485_, 1, v___x_2482_);
lean_ctor_set(v_reuseFailAlloc_2485_, 2, v_auxDeclToFullName_2465_);
v___x_2484_ = v_reuseFailAlloc_2485_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
return v___x_2484_;
}
}
}
v___jp_2487_:
{
lean_object* v___x_2489_; lean_object* v_index_2490_; 
lean_inc_ref(v_decl_2476_);
v___x_2489_ = l_Lean_PersistentHashMap_insert___redArg(v___x_2474_, v___x_2475_, v_fvarIdToDecl_2463_, v___y_2488_, v_decl_2476_);
v_index_2490_ = lean_ctor_get(v_decl_2476_, 0);
lean_inc(v_index_2490_);
v___y_2478_ = v___x_2489_;
v___y_2479_ = v_index_2490_;
goto v___jp_2477_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl___boxed(lean_object* v_lctx_2497_, lean_object* v_fvarId_2498_, lean_object* v_f_2499_){
_start:
{
lean_object* v_res_2500_; 
v_res_2500_ = l_Lean_LocalContext_modifyLocalDecl(v_lctx_2497_, v_fvarId_2498_, v_f_2499_);
lean_dec(v_fvarId_2498_);
return v_res_2500_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(lean_object* v_f_2501_, lean_object* v_as_2502_, size_t v_i_2503_, size_t v_stop_2504_, lean_object* v_b_2505_){
_start:
{
lean_object* v___y_2507_; uint8_t v___x_2511_; 
v___x_2511_ = lean_usize_dec_eq(v_i_2503_, v_stop_2504_);
if (v___x_2511_ == 0)
{
lean_object* v___x_2512_; 
v___x_2512_ = lean_array_uget(v_as_2502_, v_i_2503_);
if (lean_obj_tag(v___x_2512_) == 0)
{
v___y_2507_ = v_b_2505_;
goto v___jp_2506_;
}
else
{
lean_object* v_val_2513_; lean_object* v___x_2515_; uint8_t v_isShared_2516_; uint8_t v_isSharedCheck_2540_; 
v_val_2513_ = lean_ctor_get(v___x_2512_, 0);
v_isSharedCheck_2540_ = !lean_is_exclusive(v___x_2512_);
if (v_isSharedCheck_2540_ == 0)
{
v___x_2515_ = v___x_2512_;
v_isShared_2516_ = v_isSharedCheck_2540_;
goto v_resetjp_2514_;
}
else
{
lean_inc(v_val_2513_);
lean_dec(v___x_2512_);
v___x_2515_ = lean_box(0);
v_isShared_2516_ = v_isSharedCheck_2540_;
goto v_resetjp_2514_;
}
v_resetjp_2514_:
{
lean_object* v_fvarIdToDecl_2517_; lean_object* v_decls_2518_; lean_object* v_auxDeclToFullName_2519_; lean_object* v___x_2521_; uint8_t v_isShared_2522_; uint8_t v_isSharedCheck_2539_; 
v_fvarIdToDecl_2517_ = lean_ctor_get(v_b_2505_, 0);
v_decls_2518_ = lean_ctor_get(v_b_2505_, 1);
v_auxDeclToFullName_2519_ = lean_ctor_get(v_b_2505_, 2);
v_isSharedCheck_2539_ = !lean_is_exclusive(v_b_2505_);
if (v_isSharedCheck_2539_ == 0)
{
v___x_2521_ = v_b_2505_;
v_isShared_2522_ = v_isSharedCheck_2539_;
goto v_resetjp_2520_;
}
else
{
lean_inc(v_auxDeclToFullName_2519_);
lean_inc(v_decls_2518_);
lean_inc(v_fvarIdToDecl_2517_);
lean_dec(v_b_2505_);
v___x_2521_ = lean_box(0);
v_isShared_2522_ = v_isSharedCheck_2539_;
goto v_resetjp_2520_;
}
v_resetjp_2520_:
{
lean_object* v_decl_2523_; lean_object* v___y_2525_; lean_object* v___y_2526_; lean_object* v___y_2535_; lean_object* v_fvarId_2538_; 
lean_inc_ref(v_f_2501_);
v_decl_2523_ = lean_apply_1(v_f_2501_, v_val_2513_);
v_fvarId_2538_ = lean_ctor_get(v_decl_2523_, 1);
lean_inc(v_fvarId_2538_);
v___y_2535_ = v_fvarId_2538_;
goto v___jp_2534_;
v___jp_2524_:
{
lean_object* v___x_2528_; 
if (v_isShared_2516_ == 0)
{
lean_ctor_set(v___x_2515_, 0, v_decl_2523_);
v___x_2528_ = v___x_2515_;
goto v_reusejp_2527_;
}
else
{
lean_object* v_reuseFailAlloc_2533_; 
v_reuseFailAlloc_2533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2533_, 0, v_decl_2523_);
v___x_2528_ = v_reuseFailAlloc_2533_;
goto v_reusejp_2527_;
}
v_reusejp_2527_:
{
lean_object* v___x_2529_; lean_object* v___x_2531_; 
v___x_2529_ = l_Lean_PersistentArray_set___redArg(v_decls_2518_, v___y_2526_, v___x_2528_);
lean_dec(v___y_2526_);
if (v_isShared_2522_ == 0)
{
lean_ctor_set(v___x_2521_, 1, v___x_2529_);
lean_ctor_set(v___x_2521_, 0, v___y_2525_);
v___x_2531_ = v___x_2521_;
goto v_reusejp_2530_;
}
else
{
lean_object* v_reuseFailAlloc_2532_; 
v_reuseFailAlloc_2532_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2532_, 0, v___y_2525_);
lean_ctor_set(v_reuseFailAlloc_2532_, 1, v___x_2529_);
lean_ctor_set(v_reuseFailAlloc_2532_, 2, v_auxDeclToFullName_2519_);
v___x_2531_ = v_reuseFailAlloc_2532_;
goto v_reusejp_2530_;
}
v_reusejp_2530_:
{
v___y_2507_ = v___x_2531_;
goto v___jp_2506_;
}
}
}
v___jp_2534_:
{
lean_object* v___x_2536_; lean_object* v_index_2537_; 
lean_inc_ref(v_decl_2523_);
v___x_2536_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2517_, v___y_2535_, v_decl_2523_);
v_index_2537_ = lean_ctor_get(v_decl_2523_, 0);
lean_inc(v_index_2537_);
v___y_2525_ = v___x_2536_;
v___y_2526_ = v_index_2537_;
goto v___jp_2524_;
}
}
}
}
}
else
{
lean_dec_ref(v_f_2501_);
return v_b_2505_;
}
v___jp_2506_:
{
size_t v___x_2508_; size_t v___x_2509_; 
v___x_2508_ = ((size_t)1ULL);
v___x_2509_ = lean_usize_add(v_i_2503_, v___x_2508_);
v_i_2503_ = v___x_2509_;
v_b_2505_ = v___y_2507_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1___boxed(lean_object* v_f_2541_, lean_object* v_as_2542_, lean_object* v_i_2543_, lean_object* v_stop_2544_, lean_object* v_b_2545_){
_start:
{
size_t v_i_boxed_2546_; size_t v_stop_boxed_2547_; lean_object* v_res_2548_; 
v_i_boxed_2546_ = lean_unbox_usize(v_i_2543_);
lean_dec(v_i_2543_);
v_stop_boxed_2547_ = lean_unbox_usize(v_stop_2544_);
lean_dec(v_stop_2544_);
v_res_2548_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2541_, v_as_2542_, v_i_boxed_2546_, v_stop_boxed_2547_, v_b_2545_);
lean_dec_ref(v_as_2542_);
return v_res_2548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(lean_object* v_f_2549_, lean_object* v_x_2550_, lean_object* v_x_2551_){
_start:
{
if (lean_obj_tag(v_x_2550_) == 0)
{
lean_object* v_cs_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; uint8_t v___x_2555_; 
v_cs_2552_ = lean_ctor_get(v_x_2550_, 0);
v___x_2553_ = lean_unsigned_to_nat(0u);
v___x_2554_ = lean_array_get_size(v_cs_2552_);
v___x_2555_ = lean_nat_dec_lt(v___x_2553_, v___x_2554_);
if (v___x_2555_ == 0)
{
lean_dec_ref(v_f_2549_);
return v_x_2551_;
}
else
{
size_t v___x_2556_; size_t v___x_2557_; lean_object* v___x_2558_; 
v___x_2556_ = ((size_t)0ULL);
v___x_2557_ = lean_usize_of_nat(v___x_2554_);
v___x_2558_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2549_, v_cs_2552_, v___x_2556_, v___x_2557_, v_x_2551_);
return v___x_2558_;
}
}
else
{
lean_object* v_vs_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; uint8_t v___x_2562_; 
v_vs_2559_ = lean_ctor_get(v_x_2550_, 0);
v___x_2560_ = lean_unsigned_to_nat(0u);
v___x_2561_ = lean_array_get_size(v_vs_2559_);
v___x_2562_ = lean_nat_dec_lt(v___x_2560_, v___x_2561_);
if (v___x_2562_ == 0)
{
lean_dec_ref(v_f_2549_);
return v_x_2551_;
}
else
{
size_t v___x_2563_; size_t v___x_2564_; lean_object* v___x_2565_; 
v___x_2563_ = ((size_t)0ULL);
v___x_2564_ = lean_usize_of_nat(v___x_2561_);
v___x_2565_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2549_, v_vs_2559_, v___x_2563_, v___x_2564_, v_x_2551_);
return v___x_2565_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(lean_object* v_f_2566_, lean_object* v_as_2567_, size_t v_i_2568_, size_t v_stop_2569_, lean_object* v_b_2570_){
_start:
{
uint8_t v___x_2571_; 
v___x_2571_ = lean_usize_dec_eq(v_i_2568_, v_stop_2569_);
if (v___x_2571_ == 0)
{
lean_object* v___x_2572_; lean_object* v___x_2573_; size_t v___x_2574_; size_t v___x_2575_; 
v___x_2572_ = lean_array_uget_borrowed(v_as_2567_, v_i_2568_);
lean_inc_ref(v_f_2566_);
v___x_2573_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2566_, v___x_2572_, v_b_2570_);
v___x_2574_ = ((size_t)1ULL);
v___x_2575_ = lean_usize_add(v_i_2568_, v___x_2574_);
v_i_2568_ = v___x_2575_;
v_b_2570_ = v___x_2573_;
goto _start;
}
else
{
lean_dec_ref(v_f_2566_);
return v_b_2570_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1___boxed(lean_object* v_f_2577_, lean_object* v_as_2578_, lean_object* v_i_2579_, lean_object* v_stop_2580_, lean_object* v_b_2581_){
_start:
{
size_t v_i_boxed_2582_; size_t v_stop_boxed_2583_; lean_object* v_res_2584_; 
v_i_boxed_2582_ = lean_unbox_usize(v_i_2579_);
lean_dec(v_i_2579_);
v_stop_boxed_2583_ = lean_unbox_usize(v_stop_2580_);
lean_dec(v_stop_2580_);
v_res_2584_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2577_, v_as_2578_, v_i_boxed_2582_, v_stop_boxed_2583_, v_b_2581_);
lean_dec_ref(v_as_2578_);
return v_res_2584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2___boxed(lean_object* v_f_2585_, lean_object* v_x_2586_, lean_object* v_x_2587_){
_start:
{
lean_object* v_res_2588_; 
v_res_2588_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2585_, v_x_2586_, v_x_2587_);
lean_dec_ref(v_x_2586_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(lean_object* v_f_2589_, lean_object* v_x_2590_, size_t v_x_2591_, size_t v_x_2592_, lean_object* v_x_2593_){
_start:
{
if (lean_obj_tag(v_x_2590_) == 0)
{
lean_object* v_cs_2594_; lean_object* v___x_2595_; size_t v___x_2596_; lean_object* v_j_2597_; lean_object* v___x_2598_; size_t v___x_2599_; size_t v___x_2600_; size_t v___x_2601_; size_t v___x_2602_; size_t v___x_2603_; size_t v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; uint8_t v___x_2609_; 
v_cs_2594_ = lean_ctor_get(v_x_2590_, 0);
v___x_2595_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_2596_ = lean_usize_shift_right(v_x_2591_, v_x_2592_);
v_j_2597_ = lean_usize_to_nat(v___x_2596_);
v___x_2598_ = lean_array_get_borrowed(v___x_2595_, v_cs_2594_, v_j_2597_);
v___x_2599_ = ((size_t)1ULL);
v___x_2600_ = lean_usize_shift_left(v___x_2599_, v_x_2592_);
v___x_2601_ = lean_usize_sub(v___x_2600_, v___x_2599_);
v___x_2602_ = lean_usize_land(v_x_2591_, v___x_2601_);
v___x_2603_ = ((size_t)5ULL);
v___x_2604_ = lean_usize_sub(v_x_2592_, v___x_2603_);
lean_inc_ref(v_f_2589_);
v___x_2605_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2589_, v___x_2598_, v___x_2602_, v___x_2604_, v_x_2593_);
v___x_2606_ = lean_unsigned_to_nat(1u);
v___x_2607_ = lean_nat_add(v_j_2597_, v___x_2606_);
lean_dec(v_j_2597_);
v___x_2608_ = lean_array_get_size(v_cs_2594_);
v___x_2609_ = lean_nat_dec_lt(v___x_2607_, v___x_2608_);
if (v___x_2609_ == 0)
{
lean_dec(v___x_2607_);
lean_dec_ref(v_f_2589_);
return v___x_2605_;
}
else
{
size_t v___x_2610_; size_t v___x_2611_; lean_object* v___x_2612_; 
v___x_2610_ = lean_usize_of_nat(v___x_2607_);
lean_dec(v___x_2607_);
v___x_2611_ = lean_usize_of_nat(v___x_2608_);
v___x_2612_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2589_, v_cs_2594_, v___x_2610_, v___x_2611_, v___x_2605_);
return v___x_2612_;
}
}
else
{
lean_object* v_vs_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; uint8_t v___x_2616_; 
v_vs_2613_ = lean_ctor_get(v_x_2590_, 0);
v___x_2614_ = lean_usize_to_nat(v_x_2591_);
v___x_2615_ = lean_array_get_size(v_vs_2613_);
v___x_2616_ = lean_nat_dec_lt(v___x_2614_, v___x_2615_);
if (v___x_2616_ == 0)
{
lean_dec(v___x_2614_);
lean_dec_ref(v_f_2589_);
return v_x_2593_;
}
else
{
size_t v___x_2617_; size_t v___x_2618_; lean_object* v___x_2619_; 
v___x_2617_ = lean_usize_of_nat(v___x_2614_);
lean_dec(v___x_2614_);
v___x_2618_ = lean_usize_of_nat(v___x_2615_);
v___x_2619_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2589_, v_vs_2613_, v___x_2617_, v___x_2618_, v_x_2593_);
return v___x_2619_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0___boxed(lean_object* v_f_2620_, lean_object* v_x_2621_, lean_object* v_x_2622_, lean_object* v_x_2623_, lean_object* v_x_2624_){
_start:
{
size_t v_x_1489__boxed_2625_; size_t v_x_1490__boxed_2626_; lean_object* v_res_2627_; 
v_x_1489__boxed_2625_ = lean_unbox_usize(v_x_2622_);
lean_dec(v_x_2622_);
v_x_1490__boxed_2626_ = lean_unbox_usize(v_x_2623_);
lean_dec(v_x_2623_);
v_res_2627_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2620_, v_x_2621_, v_x_1489__boxed_2625_, v_x_1490__boxed_2626_, v_x_2624_);
lean_dec_ref(v_x_2621_);
return v_res_2627_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(lean_object* v_f_2628_, lean_object* v_t_2629_, lean_object* v_init_2630_, lean_object* v_start_2631_){
_start:
{
lean_object* v___x_2632_; uint8_t v___x_2633_; 
v___x_2632_ = lean_unsigned_to_nat(0u);
v___x_2633_ = lean_nat_dec_eq(v_start_2631_, v___x_2632_);
if (v___x_2633_ == 0)
{
lean_object* v_root_2634_; lean_object* v_tail_2635_; size_t v_shift_2636_; lean_object* v_tailOff_2637_; uint8_t v___x_2638_; 
v_root_2634_ = lean_ctor_get(v_t_2629_, 0);
v_tail_2635_ = lean_ctor_get(v_t_2629_, 1);
v_shift_2636_ = lean_ctor_get_usize(v_t_2629_, 4);
v_tailOff_2637_ = lean_ctor_get(v_t_2629_, 3);
v___x_2638_ = lean_nat_dec_le(v_tailOff_2637_, v_start_2631_);
if (v___x_2638_ == 0)
{
size_t v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; uint8_t v___x_2642_; 
v___x_2639_ = lean_usize_of_nat(v_start_2631_);
lean_inc_ref(v_f_2628_);
v___x_2640_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2628_, v_root_2634_, v___x_2639_, v_shift_2636_, v_init_2630_);
v___x_2641_ = lean_array_get_size(v_tail_2635_);
v___x_2642_ = lean_nat_dec_lt(v___x_2632_, v___x_2641_);
if (v___x_2642_ == 0)
{
lean_dec_ref(v_f_2628_);
return v___x_2640_;
}
else
{
size_t v___x_2643_; size_t v___x_2644_; lean_object* v___x_2645_; 
v___x_2643_ = ((size_t)0ULL);
v___x_2644_ = lean_usize_of_nat(v___x_2641_);
v___x_2645_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2628_, v_tail_2635_, v___x_2643_, v___x_2644_, v___x_2640_);
return v___x_2645_;
}
}
else
{
lean_object* v___x_2646_; lean_object* v___x_2647_; uint8_t v___x_2648_; 
v___x_2646_ = lean_nat_sub(v_start_2631_, v_tailOff_2637_);
v___x_2647_ = lean_array_get_size(v_tail_2635_);
v___x_2648_ = lean_nat_dec_lt(v___x_2646_, v___x_2647_);
if (v___x_2648_ == 0)
{
lean_dec(v___x_2646_);
lean_dec_ref(v_f_2628_);
return v_init_2630_;
}
else
{
size_t v___x_2649_; size_t v___x_2650_; lean_object* v___x_2651_; 
v___x_2649_ = lean_usize_of_nat(v___x_2646_);
lean_dec(v___x_2646_);
v___x_2650_ = lean_usize_of_nat(v___x_2647_);
v___x_2651_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2628_, v_tail_2635_, v___x_2649_, v___x_2650_, v_init_2630_);
return v___x_2651_;
}
}
}
else
{
lean_object* v_root_2652_; lean_object* v_tail_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; 
v_root_2652_ = lean_ctor_get(v_t_2629_, 0);
v_tail_2653_ = lean_ctor_get(v_t_2629_, 1);
lean_inc_ref(v_f_2628_);
v___x_2654_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2628_, v_root_2652_, v_init_2630_);
v___x_2655_ = lean_array_get_size(v_tail_2653_);
v___x_2656_ = lean_nat_dec_lt(v___x_2632_, v___x_2655_);
if (v___x_2656_ == 0)
{
lean_dec_ref(v_f_2628_);
return v___x_2654_;
}
else
{
size_t v___x_2657_; size_t v___x_2658_; lean_object* v___x_2659_; 
v___x_2657_ = ((size_t)0ULL);
v___x_2658_ = lean_usize_of_nat(v___x_2655_);
v___x_2659_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2628_, v_tail_2653_, v___x_2657_, v___x_2658_, v___x_2654_);
return v___x_2659_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0___boxed(lean_object* v_f_2660_, lean_object* v_t_2661_, lean_object* v_init_2662_, lean_object* v_start_2663_){
_start:
{
lean_object* v_res_2664_; 
v_res_2664_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(v_f_2660_, v_t_2661_, v_init_2662_, v_start_2663_);
lean_dec(v_start_2663_);
lean_dec_ref(v_t_2661_);
return v_res_2664_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecls(lean_object* v_lctx_2665_, lean_object* v_f_2666_){
_start:
{
lean_object* v_decls_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; 
v_decls_2667_ = lean_ctor_get(v_lctx_2665_, 1);
lean_inc_ref(v_decls_2667_);
v___x_2668_ = lean_unsigned_to_nat(0u);
v___x_2669_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(v_f_2666_, v_decls_2667_, v_lctx_2665_, v___x_2668_);
lean_dec_ref(v_decls_2667_);
return v___x_2669_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind(lean_object* v_lctx_2670_, lean_object* v_fvarId_2671_, uint8_t v_kind_2672_){
_start:
{
lean_object* v_fvarIdToDecl_2673_; lean_object* v_decls_2674_; lean_object* v_auxDeclToFullName_2675_; lean_object* v___x_2676_; 
v_fvarIdToDecl_2673_ = lean_ctor_get(v_lctx_2670_, 0);
v_decls_2674_ = lean_ctor_get(v_lctx_2670_, 1);
v_auxDeclToFullName_2675_ = lean_ctor_get(v_lctx_2670_, 2);
v___x_2676_ = lean_local_ctx_find(v_lctx_2670_, v_fvarId_2671_);
if (lean_obj_tag(v___x_2676_) == 0)
{
return v_lctx_2670_;
}
else
{
lean_object* v___x_2678_; uint8_t v_isShared_2679_; uint8_t v_isSharedCheck_2701_; 
lean_inc(v_auxDeclToFullName_2675_);
lean_inc_ref(v_decls_2674_);
lean_inc_ref(v_fvarIdToDecl_2673_);
v_isSharedCheck_2701_ = !lean_is_exclusive(v_lctx_2670_);
if (v_isSharedCheck_2701_ == 0)
{
lean_object* v_unused_2702_; lean_object* v_unused_2703_; lean_object* v_unused_2704_; 
v_unused_2702_ = lean_ctor_get(v_lctx_2670_, 2);
lean_dec(v_unused_2702_);
v_unused_2703_ = lean_ctor_get(v_lctx_2670_, 1);
lean_dec(v_unused_2703_);
v_unused_2704_ = lean_ctor_get(v_lctx_2670_, 0);
lean_dec(v_unused_2704_);
v___x_2678_ = v_lctx_2670_;
v_isShared_2679_ = v_isSharedCheck_2701_;
goto v_resetjp_2677_;
}
else
{
lean_dec(v_lctx_2670_);
v___x_2678_ = lean_box(0);
v_isShared_2679_ = v_isSharedCheck_2701_;
goto v_resetjp_2677_;
}
v_resetjp_2677_:
{
lean_object* v_val_2680_; lean_object* v___x_2682_; uint8_t v_isShared_2683_; uint8_t v_isSharedCheck_2700_; 
v_val_2680_ = lean_ctor_get(v___x_2676_, 0);
v_isSharedCheck_2700_ = !lean_is_exclusive(v___x_2676_);
if (v_isSharedCheck_2700_ == 0)
{
v___x_2682_ = v___x_2676_;
v_isShared_2683_ = v_isSharedCheck_2700_;
goto v_resetjp_2681_;
}
else
{
lean_inc(v_val_2680_);
lean_dec(v___x_2676_);
v___x_2682_ = lean_box(0);
v_isShared_2683_ = v_isSharedCheck_2700_;
goto v_resetjp_2681_;
}
v_resetjp_2681_:
{
lean_object* v_decl_2684_; lean_object* v___y_2686_; lean_object* v___y_2687_; lean_object* v___y_2696_; lean_object* v_fvarId_2699_; 
v_decl_2684_ = l_Lean_LocalDecl_setKind(v_val_2680_, v_kind_2672_);
v_fvarId_2699_ = lean_ctor_get(v_decl_2684_, 1);
lean_inc(v_fvarId_2699_);
v___y_2696_ = v_fvarId_2699_;
goto v___jp_2695_;
v___jp_2685_:
{
lean_object* v___x_2689_; 
if (v_isShared_2683_ == 0)
{
lean_ctor_set(v___x_2682_, 0, v_decl_2684_);
v___x_2689_ = v___x_2682_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2694_; 
v_reuseFailAlloc_2694_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2694_, 0, v_decl_2684_);
v___x_2689_ = v_reuseFailAlloc_2694_;
goto v_reusejp_2688_;
}
v_reusejp_2688_:
{
lean_object* v___x_2690_; lean_object* v___x_2692_; 
v___x_2690_ = l_Lean_PersistentArray_set___redArg(v_decls_2674_, v___y_2687_, v___x_2689_);
lean_dec(v___y_2687_);
if (v_isShared_2679_ == 0)
{
lean_ctor_set(v___x_2678_, 1, v___x_2690_);
lean_ctor_set(v___x_2678_, 0, v___y_2686_);
v___x_2692_ = v___x_2678_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2693_; 
v_reuseFailAlloc_2693_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2693_, 0, v___y_2686_);
lean_ctor_set(v_reuseFailAlloc_2693_, 1, v___x_2690_);
lean_ctor_set(v_reuseFailAlloc_2693_, 2, v_auxDeclToFullName_2675_);
v___x_2692_ = v_reuseFailAlloc_2693_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
return v___x_2692_;
}
}
}
v___jp_2695_:
{
lean_object* v___x_2697_; lean_object* v_index_2698_; 
lean_inc_ref(v_decl_2684_);
v___x_2697_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2673_, v___y_2696_, v_decl_2684_);
v_index_2698_ = lean_ctor_get(v_decl_2684_, 0);
lean_inc(v_index_2698_);
v___y_2686_ = v___x_2697_;
v___y_2687_ = v_index_2698_;
goto v___jp_2685_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind___boxed(lean_object* v_lctx_2705_, lean_object* v_fvarId_2706_, lean_object* v_kind_2707_){
_start:
{
uint8_t v_kind_boxed_2708_; lean_object* v_res_2709_; 
v_kind_boxed_2708_ = lean_unbox(v_kind_2707_);
v_res_2709_ = l_Lean_LocalContext_setKind(v_lctx_2705_, v_fvarId_2706_, v_kind_boxed_2708_);
lean_dec(v_fvarId_2706_);
return v_res_2709_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo(lean_object* v_lctx_2710_, lean_object* v_fvarId_2711_, uint8_t v_bi_2712_){
_start:
{
lean_object* v_fvarIdToDecl_2713_; lean_object* v_decls_2714_; lean_object* v_auxDeclToFullName_2715_; lean_object* v___x_2716_; 
v_fvarIdToDecl_2713_ = lean_ctor_get(v_lctx_2710_, 0);
v_decls_2714_ = lean_ctor_get(v_lctx_2710_, 1);
v_auxDeclToFullName_2715_ = lean_ctor_get(v_lctx_2710_, 2);
v___x_2716_ = lean_local_ctx_find(v_lctx_2710_, v_fvarId_2711_);
if (lean_obj_tag(v___x_2716_) == 0)
{
return v_lctx_2710_;
}
else
{
lean_object* v___x_2718_; uint8_t v_isShared_2719_; uint8_t v_isSharedCheck_2741_; 
lean_inc(v_auxDeclToFullName_2715_);
lean_inc_ref(v_decls_2714_);
lean_inc_ref(v_fvarIdToDecl_2713_);
v_isSharedCheck_2741_ = !lean_is_exclusive(v_lctx_2710_);
if (v_isSharedCheck_2741_ == 0)
{
lean_object* v_unused_2742_; lean_object* v_unused_2743_; lean_object* v_unused_2744_; 
v_unused_2742_ = lean_ctor_get(v_lctx_2710_, 2);
lean_dec(v_unused_2742_);
v_unused_2743_ = lean_ctor_get(v_lctx_2710_, 1);
lean_dec(v_unused_2743_);
v_unused_2744_ = lean_ctor_get(v_lctx_2710_, 0);
lean_dec(v_unused_2744_);
v___x_2718_ = v_lctx_2710_;
v_isShared_2719_ = v_isSharedCheck_2741_;
goto v_resetjp_2717_;
}
else
{
lean_dec(v_lctx_2710_);
v___x_2718_ = lean_box(0);
v_isShared_2719_ = v_isSharedCheck_2741_;
goto v_resetjp_2717_;
}
v_resetjp_2717_:
{
lean_object* v_val_2720_; lean_object* v___x_2722_; uint8_t v_isShared_2723_; uint8_t v_isSharedCheck_2740_; 
v_val_2720_ = lean_ctor_get(v___x_2716_, 0);
v_isSharedCheck_2740_ = !lean_is_exclusive(v___x_2716_);
if (v_isSharedCheck_2740_ == 0)
{
v___x_2722_ = v___x_2716_;
v_isShared_2723_ = v_isSharedCheck_2740_;
goto v_resetjp_2721_;
}
else
{
lean_inc(v_val_2720_);
lean_dec(v___x_2716_);
v___x_2722_ = lean_box(0);
v_isShared_2723_ = v_isSharedCheck_2740_;
goto v_resetjp_2721_;
}
v_resetjp_2721_:
{
lean_object* v_decl_2724_; lean_object* v___y_2726_; lean_object* v___y_2727_; lean_object* v___y_2736_; lean_object* v_fvarId_2739_; 
v_decl_2724_ = l_Lean_LocalDecl_setBinderInfo(v_val_2720_, v_bi_2712_);
v_fvarId_2739_ = lean_ctor_get(v_decl_2724_, 1);
lean_inc(v_fvarId_2739_);
v___y_2736_ = v_fvarId_2739_;
goto v___jp_2735_;
v___jp_2725_:
{
lean_object* v___x_2729_; 
if (v_isShared_2723_ == 0)
{
lean_ctor_set(v___x_2722_, 0, v_decl_2724_);
v___x_2729_ = v___x_2722_;
goto v_reusejp_2728_;
}
else
{
lean_object* v_reuseFailAlloc_2734_; 
v_reuseFailAlloc_2734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2734_, 0, v_decl_2724_);
v___x_2729_ = v_reuseFailAlloc_2734_;
goto v_reusejp_2728_;
}
v_reusejp_2728_:
{
lean_object* v___x_2730_; lean_object* v___x_2732_; 
v___x_2730_ = l_Lean_PersistentArray_set___redArg(v_decls_2714_, v___y_2727_, v___x_2729_);
lean_dec(v___y_2727_);
if (v_isShared_2719_ == 0)
{
lean_ctor_set(v___x_2718_, 1, v___x_2730_);
lean_ctor_set(v___x_2718_, 0, v___y_2726_);
v___x_2732_ = v___x_2718_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2733_; 
v_reuseFailAlloc_2733_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2733_, 0, v___y_2726_);
lean_ctor_set(v_reuseFailAlloc_2733_, 1, v___x_2730_);
lean_ctor_set(v_reuseFailAlloc_2733_, 2, v_auxDeclToFullName_2715_);
v___x_2732_ = v_reuseFailAlloc_2733_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
return v___x_2732_;
}
}
}
v___jp_2735_:
{
lean_object* v___x_2737_; lean_object* v_index_2738_; 
lean_inc_ref(v_decl_2724_);
v___x_2737_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2713_, v___y_2736_, v_decl_2724_);
v_index_2738_ = lean_ctor_get(v_decl_2724_, 0);
lean_inc(v_index_2738_);
v___y_2726_ = v___x_2737_;
v___y_2727_ = v_index_2738_;
goto v___jp_2725_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo___boxed(lean_object* v_lctx_2745_, lean_object* v_fvarId_2746_, lean_object* v_bi_2747_){
_start:
{
uint8_t v_bi_boxed_2748_; lean_object* v_res_2749_; 
v_bi_boxed_2748_ = lean_unbox(v_bi_2747_);
v_res_2749_ = l_Lean_LocalContext_setBinderInfo(v_lctx_2745_, v_fvarId_2746_, v_bi_boxed_2748_);
lean_dec(v_fvarId_2746_);
return v_res_2749_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType(lean_object* v_lctx_2750_, lean_object* v_fvarId_2751_, lean_object* v_type_2752_){
_start:
{
lean_object* v_fvarIdToDecl_2753_; lean_object* v_decls_2754_; lean_object* v_auxDeclToFullName_2755_; lean_object* v___x_2756_; 
v_fvarIdToDecl_2753_ = lean_ctor_get(v_lctx_2750_, 0);
v_decls_2754_ = lean_ctor_get(v_lctx_2750_, 1);
v_auxDeclToFullName_2755_ = lean_ctor_get(v_lctx_2750_, 2);
v___x_2756_ = lean_local_ctx_find(v_lctx_2750_, v_fvarId_2751_);
if (lean_obj_tag(v___x_2756_) == 0)
{
lean_dec_ref(v_type_2752_);
return v_lctx_2750_;
}
else
{
lean_object* v___x_2758_; uint8_t v_isShared_2759_; uint8_t v_isSharedCheck_2781_; 
lean_inc(v_auxDeclToFullName_2755_);
lean_inc_ref(v_decls_2754_);
lean_inc_ref(v_fvarIdToDecl_2753_);
v_isSharedCheck_2781_ = !lean_is_exclusive(v_lctx_2750_);
if (v_isSharedCheck_2781_ == 0)
{
lean_object* v_unused_2782_; lean_object* v_unused_2783_; lean_object* v_unused_2784_; 
v_unused_2782_ = lean_ctor_get(v_lctx_2750_, 2);
lean_dec(v_unused_2782_);
v_unused_2783_ = lean_ctor_get(v_lctx_2750_, 1);
lean_dec(v_unused_2783_);
v_unused_2784_ = lean_ctor_get(v_lctx_2750_, 0);
lean_dec(v_unused_2784_);
v___x_2758_ = v_lctx_2750_;
v_isShared_2759_ = v_isSharedCheck_2781_;
goto v_resetjp_2757_;
}
else
{
lean_dec(v_lctx_2750_);
v___x_2758_ = lean_box(0);
v_isShared_2759_ = v_isSharedCheck_2781_;
goto v_resetjp_2757_;
}
v_resetjp_2757_:
{
lean_object* v_val_2760_; lean_object* v___x_2762_; uint8_t v_isShared_2763_; uint8_t v_isSharedCheck_2780_; 
v_val_2760_ = lean_ctor_get(v___x_2756_, 0);
v_isSharedCheck_2780_ = !lean_is_exclusive(v___x_2756_);
if (v_isSharedCheck_2780_ == 0)
{
v___x_2762_ = v___x_2756_;
v_isShared_2763_ = v_isSharedCheck_2780_;
goto v_resetjp_2761_;
}
else
{
lean_inc(v_val_2760_);
lean_dec(v___x_2756_);
v___x_2762_ = lean_box(0);
v_isShared_2763_ = v_isSharedCheck_2780_;
goto v_resetjp_2761_;
}
v_resetjp_2761_:
{
lean_object* v_decl_2764_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2776_; lean_object* v_fvarId_2779_; 
v_decl_2764_ = l_Lean_LocalDecl_setType(v_val_2760_, v_type_2752_);
v_fvarId_2779_ = lean_ctor_get(v_decl_2764_, 1);
lean_inc(v_fvarId_2779_);
v___y_2776_ = v_fvarId_2779_;
goto v___jp_2775_;
v___jp_2765_:
{
lean_object* v___x_2769_; 
if (v_isShared_2763_ == 0)
{
lean_ctor_set(v___x_2762_, 0, v_decl_2764_);
v___x_2769_ = v___x_2762_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2774_; 
v_reuseFailAlloc_2774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2774_, 0, v_decl_2764_);
v___x_2769_ = v_reuseFailAlloc_2774_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
lean_object* v___x_2770_; lean_object* v___x_2772_; 
v___x_2770_ = l_Lean_PersistentArray_set___redArg(v_decls_2754_, v___y_2767_, v___x_2769_);
lean_dec(v___y_2767_);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 1, v___x_2770_);
lean_ctor_set(v___x_2758_, 0, v___y_2766_);
v___x_2772_ = v___x_2758_;
goto v_reusejp_2771_;
}
else
{
lean_object* v_reuseFailAlloc_2773_; 
v_reuseFailAlloc_2773_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2773_, 0, v___y_2766_);
lean_ctor_set(v_reuseFailAlloc_2773_, 1, v___x_2770_);
lean_ctor_set(v_reuseFailAlloc_2773_, 2, v_auxDeclToFullName_2755_);
v___x_2772_ = v_reuseFailAlloc_2773_;
goto v_reusejp_2771_;
}
v_reusejp_2771_:
{
return v___x_2772_;
}
}
}
v___jp_2775_:
{
lean_object* v___x_2777_; lean_object* v_index_2778_; 
lean_inc_ref(v_decl_2764_);
v___x_2777_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2753_, v___y_2776_, v_decl_2764_);
v_index_2778_ = lean_ctor_get(v_decl_2764_, 0);
lean_inc(v_index_2778_);
v___y_2766_ = v___x_2777_;
v___y_2767_ = v_index_2778_;
goto v___jp_2765_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType___boxed(lean_object* v_lctx_2785_, lean_object* v_fvarId_2786_, lean_object* v_type_2787_){
_start:
{
lean_object* v_res_2788_; 
v_res_2788_ = l_Lean_LocalContext_setType(v_lctx_2785_, v_fvarId_2786_, v_type_2787_);
lean_dec(v_fvarId_2786_);
return v_res_2788_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_num_indices(lean_object* v_lctx_2789_){
_start:
{
lean_object* v_decls_2790_; lean_object* v_size_2791_; 
v_decls_2790_ = lean_ctor_get(v_lctx_2789_, 1);
v_size_2791_ = lean_ctor_get(v_decls_2790_, 2);
lean_inc(v_size_2791_);
return v_size_2791_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_numIndices___boxed(lean_object* v_lctx_2792_){
_start:
{
lean_object* v_res_2793_; 
v_res_2793_ = lean_local_ctx_num_indices(v_lctx_2792_);
lean_dec_ref(v_lctx_2792_);
return v_res_2793_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f(lean_object* v_lctx_2794_, lean_object* v_i_2795_){
_start:
{
lean_object* v_decls_2796_; lean_object* v_size_2797_; lean_object* v___x_2798_; uint8_t v___x_2799_; 
v_decls_2796_ = lean_ctor_get(v_lctx_2794_, 1);
v_size_2797_ = lean_ctor_get(v_decls_2796_, 2);
v___x_2798_ = lean_box(0);
v___x_2799_ = lean_nat_dec_lt(v_i_2795_, v_size_2797_);
if (v___x_2799_ == 0)
{
lean_object* v___x_2800_; 
v___x_2800_ = l_outOfBounds___redArg(v___x_2798_);
return v___x_2800_;
}
else
{
lean_object* v___x_2801_; 
v___x_2801_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2798_, v_decls_2796_, v_i_2795_);
return v___x_2801_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f___boxed(lean_object* v_lctx_2802_, lean_object* v_i_2803_){
_start:
{
lean_object* v_res_2804_; 
v_res_2804_ = l_Lean_LocalContext_getAt_x3f(v_lctx_2802_, v_i_2803_);
lean_dec(v_i_2803_);
lean_dec_ref(v_lctx_2802_);
return v_res_2804_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___lam__0(lean_object* v_toPure_2805_, lean_object* v_f_2806_, lean_object* v_b_2807_, lean_object* v_decl_2808_){
_start:
{
if (lean_obj_tag(v_decl_2808_) == 0)
{
lean_object* v___x_2809_; 
lean_dec(v_f_2806_);
v___x_2809_ = lean_apply_2(v_toPure_2805_, lean_box(0), v_b_2807_);
return v___x_2809_;
}
else
{
lean_object* v_val_2810_; lean_object* v___x_2811_; 
lean_dec(v_toPure_2805_);
v_val_2810_ = lean_ctor_get(v_decl_2808_, 0);
lean_inc(v_val_2810_);
lean_dec_ref_known(v_decl_2808_, 1);
v___x_2811_ = lean_apply_2(v_f_2806_, v_b_2807_, v_val_2810_);
return v___x_2811_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg(lean_object* v_inst_2812_, lean_object* v_lctx_2813_, lean_object* v_f_2814_, lean_object* v_init_2815_, lean_object* v_start_2816_){
_start:
{
lean_object* v_toApplicative_2817_; lean_object* v_decls_2818_; lean_object* v_toPure_2819_; lean_object* v___f_2820_; lean_object* v___x_2821_; 
v_toApplicative_2817_ = lean_ctor_get(v_inst_2812_, 0);
v_decls_2818_ = lean_ctor_get(v_lctx_2813_, 1);
lean_inc_ref(v_decls_2818_);
lean_dec_ref(v_lctx_2813_);
v_toPure_2819_ = lean_ctor_get(v_toApplicative_2817_, 1);
lean_inc(v_toPure_2819_);
v___f_2820_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2820_, 0, v_toPure_2819_);
lean_closure_set(v___f_2820_, 1, v_f_2814_);
v___x_2821_ = l_Lean_PersistentArray_foldlM___redArg(v_inst_2812_, v_decls_2818_, v___f_2820_, v_init_2815_, v_start_2816_);
return v___x_2821_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___boxed(lean_object* v_inst_2822_, lean_object* v_lctx_2823_, lean_object* v_f_2824_, lean_object* v_init_2825_, lean_object* v_start_2826_){
_start:
{
lean_object* v_res_2827_; 
v_res_2827_ = l_Lean_LocalContext_foldlM___redArg(v_inst_2822_, v_lctx_2823_, v_f_2824_, v_init_2825_, v_start_2826_);
lean_dec(v_start_2826_);
return v_res_2827_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM(lean_object* v_m_2828_, lean_object* v_00_u03b2_2829_, lean_object* v_inst_2830_, lean_object* v_lctx_2831_, lean_object* v_f_2832_, lean_object* v_init_2833_, lean_object* v_start_2834_){
_start:
{
lean_object* v___x_2835_; 
v___x_2835_ = l_Lean_LocalContext_foldlM___redArg(v_inst_2830_, v_lctx_2831_, v_f_2832_, v_init_2833_, v_start_2834_);
return v___x_2835_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___boxed(lean_object* v_m_2836_, lean_object* v_00_u03b2_2837_, lean_object* v_inst_2838_, lean_object* v_lctx_2839_, lean_object* v_f_2840_, lean_object* v_init_2841_, lean_object* v_start_2842_){
_start:
{
lean_object* v_res_2843_; 
v_res_2843_ = l_Lean_LocalContext_foldlM(v_m_2836_, v_00_u03b2_2837_, v_inst_2838_, v_lctx_2839_, v_f_2840_, v_init_2841_, v_start_2842_);
lean_dec(v_start_2842_);
return v_res_2843_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg___lam__0(lean_object* v_toPure_2844_, lean_object* v_f_2845_, lean_object* v_decl_2846_, lean_object* v_b_2847_){
_start:
{
if (lean_obj_tag(v_decl_2846_) == 0)
{
lean_object* v___x_2848_; 
lean_dec(v_f_2845_);
v___x_2848_ = lean_apply_2(v_toPure_2844_, lean_box(0), v_b_2847_);
return v___x_2848_;
}
else
{
lean_object* v_val_2849_; lean_object* v___x_2850_; 
lean_dec(v_toPure_2844_);
v_val_2849_ = lean_ctor_get(v_decl_2846_, 0);
lean_inc(v_val_2849_);
lean_dec_ref_known(v_decl_2846_, 1);
v___x_2850_ = lean_apply_2(v_f_2845_, v_val_2849_, v_b_2847_);
return v___x_2850_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg(lean_object* v_inst_2851_, lean_object* v_lctx_2852_, lean_object* v_f_2853_, lean_object* v_init_2854_){
_start:
{
lean_object* v_toApplicative_2855_; lean_object* v_decls_2856_; lean_object* v_toPure_2857_; lean_object* v___f_2858_; lean_object* v___x_2859_; 
v_toApplicative_2855_ = lean_ctor_get(v_inst_2851_, 0);
v_decls_2856_ = lean_ctor_get(v_lctx_2852_, 1);
lean_inc_ref(v_decls_2856_);
lean_dec_ref(v_lctx_2852_);
v_toPure_2857_ = lean_ctor_get(v_toApplicative_2855_, 1);
lean_inc(v_toPure_2857_);
v___f_2858_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldrM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2858_, 0, v_toPure_2857_);
lean_closure_set(v___f_2858_, 1, v_f_2853_);
v___x_2859_ = l_Lean_PersistentArray_foldrM___redArg(v_inst_2851_, v_decls_2856_, v___f_2858_, v_init_2854_);
return v___x_2859_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM(lean_object* v_m_2860_, lean_object* v_00_u03b2_2861_, lean_object* v_inst_2862_, lean_object* v_lctx_2863_, lean_object* v_f_2864_, lean_object* v_init_2865_){
_start:
{
lean_object* v___x_2866_; 
v___x_2866_ = l_Lean_LocalContext_foldrM___redArg(v_inst_2862_, v_lctx_2863_, v_f_2864_, v_init_2865_);
return v___x_2866_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___lam__0(lean_object* v_toPure_2867_, lean_object* v_f_2868_, lean_object* v_decl_2869_){
_start:
{
if (lean_obj_tag(v_decl_2869_) == 0)
{
lean_object* v___x_2870_; lean_object* v___x_2871_; 
lean_dec(v_f_2868_);
v___x_2870_ = lean_box(0);
v___x_2871_ = lean_apply_2(v_toPure_2867_, lean_box(0), v___x_2870_);
return v___x_2871_;
}
else
{
lean_object* v_val_2872_; lean_object* v___x_2873_; 
lean_dec(v_toPure_2867_);
v_val_2872_ = lean_ctor_get(v_decl_2869_, 0);
lean_inc(v_val_2872_);
lean_dec_ref_known(v_decl_2869_, 1);
v___x_2873_ = lean_apply_1(v_f_2868_, v_val_2872_);
return v___x_2873_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg(lean_object* v_inst_2874_, lean_object* v_lctx_2875_, lean_object* v_f_2876_, lean_object* v_start_2877_){
_start:
{
lean_object* v_toApplicative_2878_; lean_object* v_decls_2879_; lean_object* v_toPure_2880_; lean_object* v___f_2881_; lean_object* v___x_2882_; 
v_toApplicative_2878_ = lean_ctor_get(v_inst_2874_, 0);
v_decls_2879_ = lean_ctor_get(v_lctx_2875_, 1);
lean_inc_ref(v_decls_2879_);
lean_dec_ref(v_lctx_2875_);
v_toPure_2880_ = lean_ctor_get(v_toApplicative_2878_, 1);
lean_inc(v_toPure_2880_);
v___f_2881_ = lean_alloc_closure((void*)(l_Lean_LocalContext_forM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2881_, 0, v_toPure_2880_);
lean_closure_set(v___f_2881_, 1, v_f_2876_);
v___x_2882_ = l_Lean_PersistentArray_forM___redArg(v_inst_2874_, v_decls_2879_, v___f_2881_, v_start_2877_);
return v___x_2882_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___boxed(lean_object* v_inst_2883_, lean_object* v_lctx_2884_, lean_object* v_f_2885_, lean_object* v_start_2886_){
_start:
{
lean_object* v_res_2887_; 
v_res_2887_ = l_Lean_LocalContext_forM___redArg(v_inst_2883_, v_lctx_2884_, v_f_2885_, v_start_2886_);
lean_dec(v_start_2886_);
return v_res_2887_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM(lean_object* v_m_2888_, lean_object* v_inst_2889_, lean_object* v_lctx_2890_, lean_object* v_f_2891_, lean_object* v_start_2892_){
_start:
{
lean_object* v___x_2893_; 
v___x_2893_ = l_Lean_LocalContext_forM___redArg(v_inst_2889_, v_lctx_2890_, v_f_2891_, v_start_2892_);
return v___x_2893_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___boxed(lean_object* v_m_2894_, lean_object* v_inst_2895_, lean_object* v_lctx_2896_, lean_object* v_f_2897_, lean_object* v_start_2898_){
_start:
{
lean_object* v_res_2899_; 
v_res_2899_ = l_Lean_LocalContext_forM(v_m_2894_, v_inst_2895_, v_lctx_2896_, v_f_2897_, v_start_2898_);
lean_dec(v_start_2898_);
return v_res_2899_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0(lean_object* v_toPure_2900_, lean_object* v_f_2901_, lean_object* v_decl_2902_){
_start:
{
if (lean_obj_tag(v_decl_2902_) == 0)
{
lean_object* v___x_2903_; lean_object* v___x_2904_; 
lean_dec(v_f_2901_);
v___x_2903_ = lean_box(0);
v___x_2904_ = lean_apply_2(v_toPure_2900_, lean_box(0), v___x_2903_);
return v___x_2904_;
}
else
{
lean_object* v_val_2905_; lean_object* v___x_2906_; 
lean_dec(v_toPure_2900_);
v_val_2905_ = lean_ctor_get(v_decl_2902_, 0);
lean_inc(v_val_2905_);
lean_dec_ref_known(v_decl_2902_, 1);
v___x_2906_ = lean_apply_1(v_f_2901_, v_val_2905_);
return v___x_2906_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg(lean_object* v_inst_2907_, lean_object* v_lctx_2908_, lean_object* v_f_2909_){
_start:
{
lean_object* v_toApplicative_2910_; lean_object* v_decls_2911_; lean_object* v_toPure_2912_; lean_object* v___f_2913_; lean_object* v___x_2914_; 
v_toApplicative_2910_ = lean_ctor_get(v_inst_2907_, 0);
v_decls_2911_ = lean_ctor_get(v_lctx_2908_, 1);
lean_inc_ref(v_decls_2911_);
lean_dec_ref(v_lctx_2908_);
v_toPure_2912_ = lean_ctor_get(v_toApplicative_2910_, 1);
lean_inc(v_toPure_2912_);
v___f_2913_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2913_, 0, v_toPure_2912_);
lean_closure_set(v___f_2913_, 1, v_f_2909_);
v___x_2914_ = l_Lean_PersistentArray_findSomeM_x3f___redArg(v_inst_2907_, v_decls_2911_, v___f_2913_);
return v___x_2914_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f(lean_object* v_m_2915_, lean_object* v_00_u03b2_2916_, lean_object* v_inst_2917_, lean_object* v_lctx_2918_, lean_object* v_f_2919_){
_start:
{
lean_object* v___x_2920_; 
v___x_2920_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v_inst_2917_, v_lctx_2918_, v_f_2919_);
return v___x_2920_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f___redArg(lean_object* v_inst_2921_, lean_object* v_lctx_2922_, lean_object* v_f_2923_){
_start:
{
lean_object* v_toApplicative_2924_; lean_object* v_decls_2925_; lean_object* v_toPure_2926_; lean_object* v___f_2927_; lean_object* v___x_2928_; 
v_toApplicative_2924_ = lean_ctor_get(v_inst_2921_, 0);
v_decls_2925_ = lean_ctor_get(v_lctx_2922_, 1);
lean_inc_ref(v_decls_2925_);
lean_dec_ref(v_lctx_2922_);
v_toPure_2926_ = lean_ctor_get(v_toApplicative_2924_, 1);
lean_inc(v_toPure_2926_);
v___f_2927_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2927_, 0, v_toPure_2926_);
lean_closure_set(v___f_2927_, 1, v_f_2923_);
v___x_2928_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v_inst_2921_, v_decls_2925_, v___f_2927_);
return v___x_2928_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f(lean_object* v_m_2929_, lean_object* v_00_u03b2_2930_, lean_object* v_inst_2931_, lean_object* v_lctx_2932_, lean_object* v_f_2933_){
_start:
{
lean_object* v___x_2934_; 
v___x_2934_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v_inst_2931_, v_lctx_2932_, v_f_2933_);
return v___x_2934_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0(lean_object* v_toPure_2935_, lean_object* v_f_2936_, lean_object* v_d_x3f_2937_, lean_object* v_b_2938_){
_start:
{
if (lean_obj_tag(v_d_x3f_2937_) == 0)
{
lean_object* v___x_2939_; lean_object* v___x_2940_; 
lean_dec(v_f_2936_);
v___x_2939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2939_, 0, v_b_2938_);
v___x_2940_ = lean_apply_2(v_toPure_2935_, lean_box(0), v___x_2939_);
return v___x_2940_;
}
else
{
lean_object* v_val_2941_; lean_object* v___x_2942_; 
lean_dec(v_toPure_2935_);
v_val_2941_ = lean_ctor_get(v_d_x3f_2937_, 0);
lean_inc(v_val_2941_);
lean_dec_ref_known(v_d_x3f_2937_, 1);
v___x_2942_ = lean_apply_2(v_f_2936_, v_val_2941_, v_b_2938_);
return v___x_2942_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(lean_object* v_toPure_2943_, lean_object* v_inst_2944_, lean_object* v_00_u03b2_2945_, lean_object* v_lctx_2946_, lean_object* v_init_2947_, lean_object* v_f_2948_){
_start:
{
lean_object* v_decls_2949_; lean_object* v___f_2950_; lean_object* v___x_2951_; 
v_decls_2949_ = lean_ctor_get(v_lctx_2946_, 1);
v___f_2950_ = lean_alloc_closure((void*)(l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2950_, 0, v_toPure_2943_);
lean_closure_set(v___f_2950_, 1, v_f_2948_);
v___x_2951_ = l_Lean_PersistentArray_forIn___redArg(v_inst_2944_, v_decls_2949_, v_init_2947_, v___f_2950_);
return v___x_2951_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed(lean_object* v_toPure_2952_, lean_object* v_inst_2953_, lean_object* v_00_u03b2_2954_, lean_object* v_lctx_2955_, lean_object* v_init_2956_, lean_object* v_f_2957_){
_start:
{
lean_object* v_res_2958_; 
v_res_2958_ = l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(v_toPure_2952_, v_inst_2953_, v_00_u03b2_2954_, v_lctx_2955_, v_init_2956_, v_f_2957_);
lean_dec_ref(v_lctx_2955_);
return v_res_2958_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(lean_object* v_inst_2959_){
_start:
{
lean_object* v_toApplicative_2960_; lean_object* v_toPure_2961_; lean_object* v___f_2962_; 
v_toApplicative_2960_ = lean_ctor_get(v_inst_2959_, 0);
v_toPure_2961_ = lean_ctor_get(v_toApplicative_2960_, 1);
lean_inc(v_toPure_2961_);
v___f_2962_ = lean_alloc_closure((void*)(l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed), 6, 2);
lean_closure_set(v___f_2962_, 0, v_toPure_2961_);
lean_closure_set(v___f_2962_, 1, v_inst_2959_);
return v___f_2962_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad(lean_object* v_m_2963_, lean_object* v_inst_2964_){
_start:
{
lean_object* v___x_2965_; 
v___x_2965_ = l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(v_inst_2964_);
return v___x_2965_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___lam__0(lean_object* v_f_2966_, lean_object* v_x1_2967_, lean_object* v_x2_2968_){
_start:
{
lean_object* v___x_2969_; 
v___x_2969_ = lean_apply_2(v_f_2966_, v_x1_2967_, v_x2_2968_);
return v___x_2969_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg(lean_object* v_lctx_2989_, lean_object* v_f_2990_, lean_object* v_init_2991_, lean_object* v_start_2992_){
_start:
{
lean_object* v___f_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; 
v___f_2993_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2993_, 0, v_f_2990_);
v___x_2994_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_2995_ = l_Lean_LocalContext_foldlM___redArg(v___x_2994_, v_lctx_2989_, v___f_2993_, v_init_2991_, v_start_2992_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___boxed(lean_object* v_lctx_2996_, lean_object* v_f_2997_, lean_object* v_init_2998_, lean_object* v_start_2999_){
_start:
{
lean_object* v_res_3000_; 
v_res_3000_ = l_Lean_LocalContext_foldl___redArg(v_lctx_2996_, v_f_2997_, v_init_2998_, v_start_2999_);
lean_dec(v_start_2999_);
return v_res_3000_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl(lean_object* v_00_u03b2_3001_, lean_object* v_lctx_3002_, lean_object* v_f_3003_, lean_object* v_init_3004_, lean_object* v_start_3005_){
_start:
{
lean_object* v___f_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; 
v___f_3006_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3006_, 0, v_f_3003_);
v___x_3007_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3008_ = l_Lean_LocalContext_foldlM___redArg(v___x_3007_, v_lctx_3002_, v___f_3006_, v_init_3004_, v_start_3005_);
return v___x_3008_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___boxed(lean_object* v_00_u03b2_3009_, lean_object* v_lctx_3010_, lean_object* v_f_3011_, lean_object* v_init_3012_, lean_object* v_start_3013_){
_start:
{
lean_object* v_res_3014_; 
v_res_3014_ = l_Lean_LocalContext_foldl(v_00_u03b2_3009_, v_lctx_3010_, v_f_3011_, v_init_3012_, v_start_3013_);
lean_dec(v_start_3013_);
return v_res_3014_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg___lam__0(lean_object* v_f_3015_, lean_object* v_x1_3016_, lean_object* v_x2_3017_){
_start:
{
lean_object* v___x_3018_; 
v___x_3018_ = lean_apply_2(v_f_3015_, v_x1_3016_, v_x2_3017_);
return v___x_3018_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg(lean_object* v_lctx_3019_, lean_object* v_f_3020_, lean_object* v_init_3021_){
_start:
{
lean_object* v___f_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; 
v___f_3022_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3022_, 0, v_f_3020_);
v___x_3023_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3024_ = l_Lean_LocalContext_foldrM___redArg(v___x_3023_, v_lctx_3019_, v___f_3022_, v_init_3021_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr(lean_object* v_00_u03b2_3025_, lean_object* v_lctx_3026_, lean_object* v_f_3027_, lean_object* v_init_3028_){
_start:
{
lean_object* v___f_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; 
v___f_3029_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3029_, 0, v_f_3027_);
v___x_3030_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3031_ = l_Lean_LocalContext_foldrM___redArg(v___x_3030_, v_lctx_3026_, v___f_3029_, v_init_3028_);
return v___x_3031_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(lean_object* v_as_3032_, size_t v_i_3033_, size_t v_stop_3034_, lean_object* v_b_3035_){
_start:
{
lean_object* v___y_3037_; uint8_t v___x_3041_; 
v___x_3041_ = lean_usize_dec_eq(v_i_3033_, v_stop_3034_);
if (v___x_3041_ == 0)
{
lean_object* v___x_3042_; 
v___x_3042_ = lean_array_uget_borrowed(v_as_3032_, v_i_3033_);
if (lean_obj_tag(v___x_3042_) == 0)
{
v___y_3037_ = v_b_3035_;
goto v___jp_3036_;
}
else
{
lean_object* v___x_3043_; lean_object* v___x_3044_; 
v___x_3043_ = lean_unsigned_to_nat(1u);
v___x_3044_ = lean_nat_add(v_b_3035_, v___x_3043_);
lean_dec(v_b_3035_);
v___y_3037_ = v___x_3044_;
goto v___jp_3036_;
}
}
else
{
return v_b_3035_;
}
v___jp_3036_:
{
size_t v___x_3038_; size_t v___x_3039_; 
v___x_3038_ = ((size_t)1ULL);
v___x_3039_ = lean_usize_add(v_i_3033_, v___x_3038_);
v_i_3033_ = v___x_3039_;
v_b_3035_ = v___y_3037_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2___boxed(lean_object* v_as_3045_, lean_object* v_i_3046_, lean_object* v_stop_3047_, lean_object* v_b_3048_){
_start:
{
size_t v_i_boxed_3049_; size_t v_stop_boxed_3050_; lean_object* v_res_3051_; 
v_i_boxed_3049_ = lean_unbox_usize(v_i_3046_);
lean_dec(v_i_3046_);
v_stop_boxed_3050_ = lean_unbox_usize(v_stop_3047_);
lean_dec(v_stop_3047_);
v_res_3051_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_as_3045_, v_i_boxed_3049_, v_stop_boxed_3050_, v_b_3048_);
lean_dec_ref(v_as_3045_);
return v_res_3051_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(lean_object* v_x_3052_, lean_object* v_x_3053_){
_start:
{
if (lean_obj_tag(v_x_3052_) == 0)
{
lean_object* v_cs_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; uint8_t v___x_3057_; 
v_cs_3054_ = lean_ctor_get(v_x_3052_, 0);
v___x_3055_ = lean_unsigned_to_nat(0u);
v___x_3056_ = lean_array_get_size(v_cs_3054_);
v___x_3057_ = lean_nat_dec_lt(v___x_3055_, v___x_3056_);
if (v___x_3057_ == 0)
{
return v_x_3053_;
}
else
{
size_t v___x_3058_; size_t v___x_3059_; lean_object* v___x_3060_; 
v___x_3058_ = ((size_t)0ULL);
v___x_3059_ = lean_usize_of_nat(v___x_3056_);
v___x_3060_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_cs_3054_, v___x_3058_, v___x_3059_, v_x_3053_);
return v___x_3060_;
}
}
else
{
lean_object* v_vs_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; uint8_t v___x_3064_; 
v_vs_3061_ = lean_ctor_get(v_x_3052_, 0);
v___x_3062_ = lean_unsigned_to_nat(0u);
v___x_3063_ = lean_array_get_size(v_vs_3061_);
v___x_3064_ = lean_nat_dec_lt(v___x_3062_, v___x_3063_);
if (v___x_3064_ == 0)
{
return v_x_3053_;
}
else
{
size_t v___x_3065_; size_t v___x_3066_; lean_object* v___x_3067_; 
v___x_3065_ = ((size_t)0ULL);
v___x_3066_ = lean_usize_of_nat(v___x_3063_);
v___x_3067_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_vs_3061_, v___x_3065_, v___x_3066_, v_x_3053_);
return v___x_3067_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_as_3068_, size_t v_i_3069_, size_t v_stop_3070_, lean_object* v_b_3071_){
_start:
{
uint8_t v___x_3072_; 
v___x_3072_ = lean_usize_dec_eq(v_i_3069_, v_stop_3070_);
if (v___x_3072_ == 0)
{
lean_object* v___x_3073_; lean_object* v___x_3074_; size_t v___x_3075_; size_t v___x_3076_; 
v___x_3073_ = lean_array_uget_borrowed(v_as_3068_, v_i_3069_);
v___x_3074_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v___x_3073_, v_b_3071_);
v___x_3075_ = ((size_t)1ULL);
v___x_3076_ = lean_usize_add(v_i_3069_, v___x_3075_);
v_i_3069_ = v___x_3076_;
v_b_3071_ = v___x_3074_;
goto _start;
}
else
{
return v_b_3071_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_as_3078_, lean_object* v_i_3079_, lean_object* v_stop_3080_, lean_object* v_b_3081_){
_start:
{
size_t v_i_boxed_3082_; size_t v_stop_boxed_3083_; lean_object* v_res_3084_; 
v_i_boxed_3082_ = lean_unbox_usize(v_i_3079_);
lean_dec(v_i_3079_);
v_stop_boxed_3083_ = lean_unbox_usize(v_stop_3080_);
lean_dec(v_stop_3080_);
v_res_3084_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_as_3078_, v_i_boxed_3082_, v_stop_boxed_3083_, v_b_3081_);
lean_dec_ref(v_as_3078_);
return v_res_3084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3___boxed(lean_object* v_x_3085_, lean_object* v_x_3086_){
_start:
{
lean_object* v_res_3087_; 
v_res_3087_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v_x_3085_, v_x_3086_);
lean_dec_ref(v_x_3085_);
return v_res_3087_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(lean_object* v_x_3088_, size_t v_x_3089_, size_t v_x_3090_, lean_object* v_x_3091_){
_start:
{
if (lean_obj_tag(v_x_3088_) == 0)
{
lean_object* v_cs_3092_; lean_object* v___x_3093_; size_t v___x_3094_; lean_object* v_j_3095_; lean_object* v___x_3096_; size_t v___x_3097_; size_t v___x_3098_; size_t v___x_3099_; size_t v___x_3100_; size_t v___x_3101_; size_t v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; uint8_t v___x_3107_; 
v_cs_3092_ = lean_ctor_get(v_x_3088_, 0);
v___x_3093_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_3094_ = lean_usize_shift_right(v_x_3089_, v_x_3090_);
v_j_3095_ = lean_usize_to_nat(v___x_3094_);
v___x_3096_ = lean_array_get_borrowed(v___x_3093_, v_cs_3092_, v_j_3095_);
v___x_3097_ = ((size_t)1ULL);
v___x_3098_ = lean_usize_shift_left(v___x_3097_, v_x_3090_);
v___x_3099_ = lean_usize_sub(v___x_3098_, v___x_3097_);
v___x_3100_ = lean_usize_land(v_x_3089_, v___x_3099_);
v___x_3101_ = ((size_t)5ULL);
v___x_3102_ = lean_usize_sub(v_x_3090_, v___x_3101_);
v___x_3103_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v___x_3096_, v___x_3100_, v___x_3102_, v_x_3091_);
v___x_3104_ = lean_unsigned_to_nat(1u);
v___x_3105_ = lean_nat_add(v_j_3095_, v___x_3104_);
lean_dec(v_j_3095_);
v___x_3106_ = lean_array_get_size(v_cs_3092_);
v___x_3107_ = lean_nat_dec_lt(v___x_3105_, v___x_3106_);
if (v___x_3107_ == 0)
{
lean_dec(v___x_3105_);
return v___x_3103_;
}
else
{
size_t v___x_3108_; size_t v___x_3109_; lean_object* v___x_3110_; 
v___x_3108_ = lean_usize_of_nat(v___x_3105_);
lean_dec(v___x_3105_);
v___x_3109_ = lean_usize_of_nat(v___x_3106_);
v___x_3110_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_cs_3092_, v___x_3108_, v___x_3109_, v___x_3103_);
return v___x_3110_;
}
}
else
{
lean_object* v_vs_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; uint8_t v___x_3114_; 
v_vs_3111_ = lean_ctor_get(v_x_3088_, 0);
v___x_3112_ = lean_usize_to_nat(v_x_3089_);
v___x_3113_ = lean_array_get_size(v_vs_3111_);
v___x_3114_ = lean_nat_dec_lt(v___x_3112_, v___x_3113_);
if (v___x_3114_ == 0)
{
lean_dec(v___x_3112_);
return v_x_3091_;
}
else
{
size_t v___x_3115_; size_t v___x_3116_; lean_object* v___x_3117_; 
v___x_3115_ = lean_usize_of_nat(v___x_3112_);
lean_dec(v___x_3112_);
v___x_3116_ = lean_usize_of_nat(v___x_3113_);
v___x_3117_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_vs_3111_, v___x_3115_, v___x_3116_, v_x_3091_);
return v___x_3117_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3118_, lean_object* v_x_3119_, lean_object* v_x_3120_, lean_object* v_x_3121_){
_start:
{
size_t v_x_1185__boxed_3122_; size_t v_x_1186__boxed_3123_; lean_object* v_res_3124_; 
v_x_1185__boxed_3122_ = lean_unbox_usize(v_x_3119_);
lean_dec(v_x_3119_);
v_x_1186__boxed_3123_ = lean_unbox_usize(v_x_3120_);
lean_dec(v_x_3120_);
v_res_3124_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v_x_3118_, v_x_1185__boxed_3122_, v_x_1186__boxed_3123_, v_x_3121_);
lean_dec_ref(v_x_3118_);
return v_res_3124_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(lean_object* v_t_3125_, lean_object* v_init_3126_, lean_object* v_start_3127_){
_start:
{
lean_object* v___x_3128_; uint8_t v___x_3129_; 
v___x_3128_ = lean_unsigned_to_nat(0u);
v___x_3129_ = lean_nat_dec_eq(v_start_3127_, v___x_3128_);
if (v___x_3129_ == 0)
{
lean_object* v_root_3130_; lean_object* v_tail_3131_; size_t v_shift_3132_; lean_object* v_tailOff_3133_; uint8_t v___x_3134_; 
v_root_3130_ = lean_ctor_get(v_t_3125_, 0);
v_tail_3131_ = lean_ctor_get(v_t_3125_, 1);
v_shift_3132_ = lean_ctor_get_usize(v_t_3125_, 4);
v_tailOff_3133_ = lean_ctor_get(v_t_3125_, 3);
v___x_3134_ = lean_nat_dec_le(v_tailOff_3133_, v_start_3127_);
if (v___x_3134_ == 0)
{
size_t v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; uint8_t v___x_3138_; 
v___x_3135_ = lean_usize_of_nat(v_start_3127_);
v___x_3136_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v_root_3130_, v___x_3135_, v_shift_3132_, v_init_3126_);
v___x_3137_ = lean_array_get_size(v_tail_3131_);
v___x_3138_ = lean_nat_dec_lt(v___x_3128_, v___x_3137_);
if (v___x_3138_ == 0)
{
return v___x_3136_;
}
else
{
size_t v___x_3139_; size_t v___x_3140_; lean_object* v___x_3141_; 
v___x_3139_ = ((size_t)0ULL);
v___x_3140_ = lean_usize_of_nat(v___x_3137_);
v___x_3141_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3131_, v___x_3139_, v___x_3140_, v___x_3136_);
return v___x_3141_;
}
}
else
{
lean_object* v___x_3142_; lean_object* v___x_3143_; uint8_t v___x_3144_; 
v___x_3142_ = lean_nat_sub(v_start_3127_, v_tailOff_3133_);
v___x_3143_ = lean_array_get_size(v_tail_3131_);
v___x_3144_ = lean_nat_dec_lt(v___x_3142_, v___x_3143_);
if (v___x_3144_ == 0)
{
lean_dec(v___x_3142_);
return v_init_3126_;
}
else
{
size_t v___x_3145_; size_t v___x_3146_; lean_object* v___x_3147_; 
v___x_3145_ = lean_usize_of_nat(v___x_3142_);
lean_dec(v___x_3142_);
v___x_3146_ = lean_usize_of_nat(v___x_3143_);
v___x_3147_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3131_, v___x_3145_, v___x_3146_, v_init_3126_);
return v___x_3147_;
}
}
}
else
{
lean_object* v_root_3148_; lean_object* v_tail_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; uint8_t v___x_3152_; 
v_root_3148_ = lean_ctor_get(v_t_3125_, 0);
v_tail_3149_ = lean_ctor_get(v_t_3125_, 1);
v___x_3150_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v_root_3148_, v_init_3126_);
v___x_3151_ = lean_array_get_size(v_tail_3149_);
v___x_3152_ = lean_nat_dec_lt(v___x_3128_, v___x_3151_);
if (v___x_3152_ == 0)
{
return v___x_3150_;
}
else
{
size_t v___x_3153_; size_t v___x_3154_; lean_object* v___x_3155_; 
v___x_3153_ = ((size_t)0ULL);
v___x_3154_ = lean_usize_of_nat(v___x_3151_);
v___x_3155_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3149_, v___x_3153_, v___x_3154_, v___x_3150_);
return v___x_3155_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0___boxed(lean_object* v_t_3156_, lean_object* v_init_3157_, lean_object* v_start_3158_){
_start:
{
lean_object* v_res_3159_; 
v_res_3159_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(v_t_3156_, v_init_3157_, v_start_3158_);
lean_dec(v_start_3158_);
lean_dec_ref(v_t_3156_);
return v_res_3159_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(lean_object* v_lctx_3160_, lean_object* v_init_3161_, lean_object* v_start_3162_){
_start:
{
lean_object* v_decls_3163_; lean_object* v___x_3164_; 
v_decls_3163_ = lean_ctor_get(v_lctx_3160_, 1);
v___x_3164_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(v_decls_3163_, v_init_3161_, v_start_3162_);
return v___x_3164_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0___boxed(lean_object* v_lctx_3165_, lean_object* v_init_3166_, lean_object* v_start_3167_){
_start:
{
lean_object* v_res_3168_; 
v_res_3168_ = l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(v_lctx_3165_, v_init_3166_, v_start_3167_);
lean_dec(v_start_3167_);
lean_dec_ref(v_lctx_3165_);
return v_res_3168_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_size(lean_object* v_lctx_3169_){
_start:
{
lean_object* v___x_3170_; lean_object* v___x_3171_; 
v___x_3170_ = lean_unsigned_to_nat(0u);
v___x_3171_ = l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(v_lctx_3169_, v___x_3170_, v___x_3170_);
return v___x_3171_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_size___boxed(lean_object* v_lctx_3172_){
_start:
{
lean_object* v_res_3173_; 
v_res_3173_ = l_Lean_LocalContext_size(v_lctx_3172_);
lean_dec_ref(v_lctx_3172_);
return v_res_3173_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg___lam__0(lean_object* v_f_3174_, lean_object* v_x_3175_){
_start:
{
lean_object* v___x_3176_; 
v___x_3176_ = lean_apply_1(v_f_3174_, v_x_3175_);
return v___x_3176_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg(lean_object* v_lctx_3177_, lean_object* v_f_3178_){
_start:
{
lean_object* v___f_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___f_3179_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3179_, 0, v_f_3178_);
v___x_3180_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3181_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v___x_3180_, v_lctx_3177_, v___f_3179_);
return v___x_3181_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f(lean_object* v_00_u03b2_3182_, lean_object* v_lctx_3183_, lean_object* v_f_3184_){
_start:
{
lean_object* v___f_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; 
v___f_3185_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3185_, 0, v_f_3184_);
v___x_3186_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3187_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v___x_3186_, v_lctx_3183_, v___f_3185_);
return v___x_3187_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f___redArg(lean_object* v_lctx_3188_, lean_object* v_f_3189_){
_start:
{
lean_object* v___f_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; 
v___f_3190_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3190_, 0, v_f_3189_);
v___x_3191_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3192_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v___x_3191_, v_lctx_3188_, v___f_3190_);
return v___x_3192_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f(lean_object* v_00_u03b2_3193_, lean_object* v_lctx_3194_, lean_object* v_f_3195_){
_start:
{
lean_object* v___f_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; 
v___f_3196_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3196_, 0, v_f_3195_);
v___x_3197_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3198_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v___x_3197_, v_lctx_3194_, v___f_3196_);
return v___x_3198_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(lean_object* v_val_3199_, lean_object* v_as_3200_, size_t v_i_3201_, size_t v_stop_3202_){
_start:
{
uint8_t v___x_3203_; 
v___x_3203_ = lean_usize_dec_eq(v_i_3201_, v_stop_3202_);
if (v___x_3203_ == 0)
{
uint8_t v___x_3204_; uint8_t v___y_3206_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v_fvarId_3212_; uint8_t v___x_3213_; 
v___x_3204_ = 1;
v___x_3210_ = lean_array_uget_borrowed(v_as_3200_, v_i_3201_);
v___x_3211_ = l_Lean_Expr_fvarId_x21(v___x_3210_);
v_fvarId_3212_ = lean_ctor_get(v_val_3199_, 1);
v___x_3213_ = l_Lean_instBEqFVarId_beq(v___x_3211_, v_fvarId_3212_);
lean_dec(v___x_3211_);
v___y_3206_ = v___x_3213_;
goto v___jp_3205_;
v___jp_3205_:
{
if (v___y_3206_ == 0)
{
size_t v___x_3207_; size_t v___x_3208_; 
v___x_3207_ = ((size_t)1ULL);
v___x_3208_ = lean_usize_add(v_i_3201_, v___x_3207_);
v_i_3201_ = v___x_3208_;
goto _start;
}
else
{
return v___x_3204_;
}
}
}
else
{
uint8_t v___x_3214_; 
v___x_3214_ = 0;
return v___x_3214_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0___boxed(lean_object* v_val_3215_, lean_object* v_as_3216_, lean_object* v_i_3217_, lean_object* v_stop_3218_){
_start:
{
size_t v_i_boxed_3219_; size_t v_stop_boxed_3220_; uint8_t v_res_3221_; lean_object* v_r_3222_; 
v_i_boxed_3219_ = lean_unbox_usize(v_i_3217_);
lean_dec(v_i_3217_);
v_stop_boxed_3220_ = lean_unbox_usize(v_stop_3218_);
lean_dec(v_stop_3218_);
v_res_3221_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(v_val_3215_, v_as_3216_, v_i_boxed_3219_, v_stop_boxed_3220_);
lean_dec_ref(v_as_3216_);
lean_dec_ref(v_val_3215_);
v_r_3222_ = lean_box(v_res_3221_);
return v_r_3222_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOfAux(lean_object* v_a_u2081_3223_, lean_object* v_a_u2082_3224_, lean_object* v_exceptFVars_3225_, lean_object* v_i_3226_, lean_object* v_j_3227_){
_start:
{
lean_object* v___y_3229_; lean_object* v___y_3230_; lean_object* v___y_3240_; lean_object* v___y_3241_; lean_object* v_size_3243_; uint8_t v___x_3244_; 
v_size_3243_ = lean_ctor_get(v_a_u2081_3223_, 2);
v___x_3244_ = lean_nat_dec_lt(v_i_3226_, v_size_3243_);
if (v___x_3244_ == 0)
{
uint8_t v___x_3245_; 
lean_dec(v_j_3227_);
lean_dec(v_i_3226_);
v___x_3245_ = 1;
return v___x_3245_;
}
else
{
lean_object* v___x_3246_; lean_object* v___x_3247_; 
v___x_3246_ = lean_box(0);
v___x_3247_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3246_, v_a_u2081_3223_, v_i_3226_);
if (lean_obj_tag(v___x_3247_) == 0)
{
lean_object* v___x_3248_; lean_object* v___x_3249_; 
v___x_3248_ = lean_unsigned_to_nat(1u);
v___x_3249_ = lean_nat_add(v_i_3226_, v___x_3248_);
lean_dec(v_i_3226_);
v_i_3226_ = v___x_3249_;
goto _start;
}
else
{
lean_object* v_val_3251_; lean_object* v___x_3261_; lean_object* v___x_3262_; uint8_t v___x_3263_; 
v_val_3251_ = lean_ctor_get(v___x_3247_, 0);
lean_inc(v_val_3251_);
lean_dec_ref_known(v___x_3247_, 1);
v___x_3261_ = lean_unsigned_to_nat(0u);
v___x_3262_ = lean_array_get_size(v_exceptFVars_3225_);
v___x_3263_ = lean_nat_dec_lt(v___x_3261_, v___x_3262_);
if (v___x_3263_ == 0)
{
goto v___jp_3252_;
}
else
{
if (v___x_3263_ == 0)
{
goto v___jp_3252_;
}
else
{
size_t v___x_3264_; size_t v___x_3265_; uint8_t v___x_3266_; 
v___x_3264_ = ((size_t)0ULL);
v___x_3265_ = lean_usize_of_nat(v___x_3262_);
v___x_3266_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(v_val_3251_, v_exceptFVars_3225_, v___x_3264_, v___x_3265_);
if (v___x_3266_ == 0)
{
goto v___jp_3252_;
}
else
{
lean_object* v___x_3267_; lean_object* v___x_3268_; 
lean_dec(v_val_3251_);
v___x_3267_ = lean_unsigned_to_nat(1u);
v___x_3268_ = lean_nat_add(v_i_3226_, v___x_3267_);
lean_dec(v_i_3226_);
v_i_3226_ = v___x_3268_;
goto _start;
}
}
}
v___jp_3252_:
{
lean_object* v_size_3253_; uint8_t v___x_3254_; 
v_size_3253_ = lean_ctor_get(v_a_u2082_3224_, 2);
v___x_3254_ = lean_nat_dec_lt(v_j_3227_, v_size_3253_);
if (v___x_3254_ == 0)
{
lean_dec(v_val_3251_);
lean_dec(v_j_3227_);
lean_dec(v_i_3226_);
return v___x_3254_;
}
else
{
lean_object* v___x_3255_; 
v___x_3255_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3246_, v_a_u2082_3224_, v_j_3227_);
if (lean_obj_tag(v___x_3255_) == 0)
{
lean_object* v___x_3256_; lean_object* v___x_3257_; 
lean_dec(v_val_3251_);
v___x_3256_ = lean_unsigned_to_nat(1u);
v___x_3257_ = lean_nat_add(v_j_3227_, v___x_3256_);
lean_dec(v_j_3227_);
v_j_3227_ = v___x_3257_;
goto _start;
}
else
{
lean_object* v_val_3259_; lean_object* v_fvarId_3260_; 
v_val_3259_ = lean_ctor_get(v___x_3255_, 0);
lean_inc(v_val_3259_);
lean_dec_ref_known(v___x_3255_, 1);
v_fvarId_3260_ = lean_ctor_get(v_val_3251_, 1);
lean_inc(v_fvarId_3260_);
lean_dec(v_val_3251_);
v___y_3240_ = v_val_3259_;
v___y_3241_ = v_fvarId_3260_;
goto v___jp_3239_;
}
}
}
}
}
v___jp_3228_:
{
uint8_t v___x_3231_; 
v___x_3231_ = l_Lean_instBEqFVarId_beq(v___y_3229_, v___y_3230_);
lean_dec(v___y_3230_);
lean_dec(v___y_3229_);
if (v___x_3231_ == 0)
{
lean_object* v___x_3232_; lean_object* v___x_3233_; 
v___x_3232_ = lean_unsigned_to_nat(1u);
v___x_3233_ = lean_nat_add(v_j_3227_, v___x_3232_);
lean_dec(v_j_3227_);
v_j_3227_ = v___x_3233_;
goto _start;
}
else
{
lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; 
v___x_3235_ = lean_unsigned_to_nat(1u);
v___x_3236_ = lean_nat_add(v_i_3226_, v___x_3235_);
lean_dec(v_i_3226_);
v___x_3237_ = lean_nat_add(v_j_3227_, v___x_3235_);
lean_dec(v_j_3227_);
v_i_3226_ = v___x_3236_;
v_j_3227_ = v___x_3237_;
goto _start;
}
}
v___jp_3239_:
{
lean_object* v_fvarId_3242_; 
v_fvarId_3242_ = lean_ctor_get(v___y_3240_, 1);
lean_inc(v_fvarId_3242_);
lean_dec_ref(v___y_3240_);
v___y_3229_ = v___y_3241_;
v___y_3230_ = v_fvarId_3242_;
goto v___jp_3228_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOfAux___boxed(lean_object* v_a_u2081_3270_, lean_object* v_a_u2082_3271_, lean_object* v_exceptFVars_3272_, lean_object* v_i_3273_, lean_object* v_j_3274_){
_start:
{
uint8_t v_res_3275_; lean_object* v_r_3276_; 
v_res_3275_ = l_Lean_LocalContext_isSubPrefixOfAux(v_a_u2081_3270_, v_a_u2082_3271_, v_exceptFVars_3272_, v_i_3273_, v_j_3274_);
lean_dec_ref(v_exceptFVars_3272_);
lean_dec_ref(v_a_u2082_3271_);
lean_dec_ref(v_a_u2081_3270_);
v_r_3276_ = lean_box(v_res_3275_);
return v_r_3276_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOf(lean_object* v_lctx_u2081_3277_, lean_object* v_lctx_u2082_3278_, lean_object* v_exceptFVars_3279_){
_start:
{
lean_object* v_decls_3280_; lean_object* v_decls_3281_; lean_object* v___x_3282_; uint8_t v___x_3283_; 
v_decls_3280_ = lean_ctor_get(v_lctx_u2081_3277_, 1);
v_decls_3281_ = lean_ctor_get(v_lctx_u2082_3278_, 1);
v___x_3282_ = lean_unsigned_to_nat(0u);
v___x_3283_ = l_Lean_LocalContext_isSubPrefixOfAux(v_decls_3280_, v_decls_3281_, v_exceptFVars_3279_, v___x_3282_, v___x_3282_);
return v___x_3283_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOf___boxed(lean_object* v_lctx_u2081_3284_, lean_object* v_lctx_u2082_3285_, lean_object* v_exceptFVars_3286_){
_start:
{
uint8_t v_res_3287_; lean_object* v_r_3288_; 
v_res_3287_ = l_Lean_LocalContext_isSubPrefixOf(v_lctx_u2081_3284_, v_lctx_u2082_3285_, v_exceptFVars_3286_);
lean_dec_ref(v_exceptFVars_3286_);
lean_dec_ref(v_lctx_u2082_3285_);
lean_dec_ref(v_lctx_u2081_3284_);
v_r_3288_ = lean_box(v_res_3287_);
return v_r_3288_;
}
}
static lean_object* _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; 
v___x_3290_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__1));
v___x_3291_ = lean_unsigned_to_nat(14u);
v___x_3292_ = lean_unsigned_to_nat(593u);
v___x_3293_ = ((lean_object*)(l_Lean_LocalContext_mkBinding___lam__0___closed__0));
v___x_3294_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_3295_ = l_mkPanicMessageWithDecl(v___x_3294_, v___x_3293_, v___x_3292_, v___x_3291_, v___x_3290_);
return v___x_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0(lean_object* v_xs_3296_, lean_object* v_lctx_3297_, lean_object* v___x_3298_, uint8_t v_isLambda_3299_, uint8_t v_usedLetOnly_3300_, uint8_t v_generalizeNondepLet_3301_, lean_object* v_i_3302_, lean_object* v_x_3303_, lean_object* v_b_3304_){
_start:
{
lean_object* v_n_3306_; lean_object* v_ty_3307_; uint8_t v_bi_3308_; lean_object* v_x_3312_; lean_object* v___x_3313_; 
v_x_3312_ = lean_array_fget_borrowed(v_xs_3296_, v_i_3302_);
v___x_3313_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3297_, v_x_3312_);
if (lean_obj_tag(v___x_3313_) == 0)
{
lean_object* v___x_3314_; lean_object* v___x_3315_; 
lean_dec_ref(v_b_3304_);
v___x_3314_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3315_ = l_panic___redArg(v___x_3298_, v___x_3314_);
return v___x_3315_;
}
else
{
lean_object* v_val_3316_; 
v_val_3316_ = lean_ctor_get(v___x_3313_, 0);
lean_inc(v_val_3316_);
lean_dec_ref_known(v___x_3313_, 1);
if (lean_obj_tag(v_val_3316_) == 0)
{
lean_object* v_userName_3317_; lean_object* v_type_3318_; uint8_t v_bi_3319_; 
v_userName_3317_ = lean_ctor_get(v_val_3316_, 2);
lean_inc(v_userName_3317_);
v_type_3318_ = lean_ctor_get(v_val_3316_, 3);
lean_inc_ref(v_type_3318_);
v_bi_3319_ = lean_ctor_get_uint8(v_val_3316_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3316_, 4);
v_n_3306_ = v_userName_3317_;
v_ty_3307_ = v_type_3318_;
v_bi_3308_ = v_bi_3319_;
goto v___jp_3305_;
}
else
{
lean_object* v_userName_3320_; lean_object* v_type_3321_; lean_object* v_value_3322_; uint8_t v_nondep_3323_; uint8_t v___y_3329_; 
v_userName_3320_ = lean_ctor_get(v_val_3316_, 2);
lean_inc(v_userName_3320_);
v_type_3321_ = lean_ctor_get(v_val_3316_, 3);
lean_inc_ref(v_type_3321_);
v_value_3322_ = lean_ctor_get(v_val_3316_, 4);
lean_inc_ref(v_value_3322_);
v_nondep_3323_ = lean_ctor_get_uint8(v_val_3316_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3316_, 5);
if (v_nondep_3323_ == 0)
{
v___y_3329_ = v_nondep_3323_;
goto v___jp_3328_;
}
else
{
if (v_generalizeNondepLet_3301_ == 0)
{
v___y_3329_ = v_generalizeNondepLet_3301_;
goto v___jp_3328_;
}
else
{
uint8_t v___x_3334_; 
lean_dec_ref(v_value_3322_);
v___x_3334_ = 0;
v_n_3306_ = v_userName_3320_;
v_ty_3307_ = v_type_3321_;
v_bi_3308_ = v___x_3334_;
goto v___jp_3305_;
}
}
v___jp_3324_:
{
lean_object* v_ty_3325_; lean_object* v_val_3326_; lean_object* v___x_3327_; 
v_ty_3325_ = lean_expr_abstract_range(v_type_3321_, v_i_3302_, v_xs_3296_);
lean_dec_ref(v_type_3321_);
v_val_3326_ = lean_expr_abstract_range(v_value_3322_, v_i_3302_, v_xs_3296_);
lean_dec_ref(v_value_3322_);
v___x_3327_ = l_Lean_Expr_letE___override(v_userName_3320_, v_ty_3325_, v_val_3326_, v_b_3304_, v_nondep_3323_);
return v___x_3327_;
}
v___jp_3328_:
{
if (v_usedLetOnly_3300_ == 0)
{
goto v___jp_3324_;
}
else
{
if (v___y_3329_ == 0)
{
lean_object* v___x_3330_; uint8_t v___x_3331_; 
v___x_3330_ = lean_unsigned_to_nat(0u);
v___x_3331_ = lean_expr_has_loose_bvar(v_b_3304_, v___x_3330_);
if (v___x_3331_ == 0)
{
lean_object* v___x_3332_; lean_object* v___x_3333_; 
lean_dec_ref(v_value_3322_);
lean_dec_ref(v_type_3321_);
lean_dec(v_userName_3320_);
v___x_3332_ = lean_unsigned_to_nat(1u);
v___x_3333_ = lean_expr_lower_loose_bvars(v_b_3304_, v___x_3332_, v___x_3332_);
lean_dec_ref(v_b_3304_);
return v___x_3333_;
}
else
{
goto v___jp_3324_;
}
}
else
{
goto v___jp_3324_;
}
}
}
}
}
v___jp_3305_:
{
lean_object* v_ty_3309_; 
v_ty_3309_ = lean_expr_abstract_range(v_ty_3307_, v_i_3302_, v_xs_3296_);
lean_dec_ref(v_ty_3307_);
if (v_isLambda_3299_ == 0)
{
lean_object* v___x_3310_; 
v___x_3310_ = l_Lean_mkForall(v_n_3306_, v_bi_3308_, v_ty_3309_, v_b_3304_);
return v___x_3310_;
}
else
{
lean_object* v___x_3311_; 
v___x_3311_ = l_Lean_mkLambda(v_n_3306_, v_bi_3308_, v_ty_3309_, v_b_3304_);
return v___x_3311_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0___boxed(lean_object* v_xs_3335_, lean_object* v_lctx_3336_, lean_object* v___x_3337_, lean_object* v_isLambda_3338_, lean_object* v_usedLetOnly_3339_, lean_object* v_generalizeNondepLet_3340_, lean_object* v_i_3341_, lean_object* v_x_3342_, lean_object* v_b_3343_){
_start:
{
uint8_t v_isLambda_boxed_3344_; uint8_t v_usedLetOnly_boxed_3345_; uint8_t v_generalizeNondepLet_boxed_3346_; lean_object* v_res_3347_; 
v_isLambda_boxed_3344_ = lean_unbox(v_isLambda_3338_);
v_usedLetOnly_boxed_3345_ = lean_unbox(v_usedLetOnly_3339_);
v_generalizeNondepLet_boxed_3346_ = lean_unbox(v_generalizeNondepLet_3340_);
v_res_3347_ = l_Lean_LocalContext_mkBinding___lam__0(v_xs_3335_, v_lctx_3336_, v___x_3337_, v_isLambda_boxed_3344_, v_usedLetOnly_boxed_3345_, v_generalizeNondepLet_boxed_3346_, v_i_3341_, v_x_3342_, v_b_3343_);
lean_dec(v_i_3341_);
lean_dec_ref(v___x_3337_);
lean_dec_ref(v_lctx_3336_);
lean_dec_ref(v_xs_3335_);
return v_res_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding(uint8_t v_isLambda_3348_, lean_object* v_lctx_3349_, lean_object* v_xs_3350_, lean_object* v_b_3351_, uint8_t v_usedLetOnly_3352_, uint8_t v_generalizeNondepLet_3353_){
_start:
{
lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___f_3358_; lean_object* v_b_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; 
v___x_3354_ = l_Lean_instInhabitedExpr;
v___x_3355_ = lean_box(v_isLambda_3348_);
v___x_3356_ = lean_box(v_usedLetOnly_3352_);
v___x_3357_ = lean_box(v_generalizeNondepLet_3353_);
lean_inc_ref(v_xs_3350_);
v___f_3358_ = lean_alloc_closure((void*)(l_Lean_LocalContext_mkBinding___lam__0___boxed), 9, 6);
lean_closure_set(v___f_3358_, 0, v_xs_3350_);
lean_closure_set(v___f_3358_, 1, v_lctx_3349_);
lean_closure_set(v___f_3358_, 2, v___x_3354_);
lean_closure_set(v___f_3358_, 3, v___x_3355_);
lean_closure_set(v___f_3358_, 4, v___x_3356_);
lean_closure_set(v___f_3358_, 5, v___x_3357_);
v_b_3359_ = lean_expr_abstract(v_b_3351_, v_xs_3350_);
v___x_3360_ = lean_array_get_size(v_xs_3350_);
lean_dec_ref(v_xs_3350_);
v___x_3361_ = l_Nat_foldRev___redArg(v___x_3360_, v___f_3358_, v_b_3359_);
return v___x_3361_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___boxed(lean_object* v_isLambda_3362_, lean_object* v_lctx_3363_, lean_object* v_xs_3364_, lean_object* v_b_3365_, lean_object* v_usedLetOnly_3366_, lean_object* v_generalizeNondepLet_3367_){
_start:
{
uint8_t v_isLambda_boxed_3368_; uint8_t v_usedLetOnly_boxed_3369_; uint8_t v_generalizeNondepLet_boxed_3370_; lean_object* v_res_3371_; 
v_isLambda_boxed_3368_ = lean_unbox(v_isLambda_3362_);
v_usedLetOnly_boxed_3369_ = lean_unbox(v_usedLetOnly_3366_);
v_generalizeNondepLet_boxed_3370_ = lean_unbox(v_generalizeNondepLet_3367_);
v_res_3371_ = l_Lean_LocalContext_mkBinding(v_isLambda_boxed_3368_, v_lctx_3363_, v_xs_3364_, v_b_3365_, v_usedLetOnly_boxed_3369_, v_generalizeNondepLet_boxed_3370_);
lean_dec_ref(v_b_3365_);
return v_res_3371_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(lean_object* v_xs_3372_, lean_object* v_lctx_3373_, uint8_t v_usedLetOnly_3374_, uint8_t v_generalizeNondepLet_3375_, lean_object* v_x_3376_, lean_object* v_x_3377_){
_start:
{
lean_object* v_zero_3378_; uint8_t v_isZero_3379_; 
v_zero_3378_ = lean_unsigned_to_nat(0u);
v_isZero_3379_ = lean_nat_dec_eq(v_x_3376_, v_zero_3378_);
if (v_isZero_3379_ == 1)
{
lean_dec(v_x_3376_);
return v_x_3377_;
}
else
{
lean_object* v_one_3380_; lean_object* v_n_3381_; lean_object* v_n_3383_; lean_object* v_ty_3384_; uint8_t v_bi_3385_; lean_object* v_x_3389_; lean_object* v___x_3390_; 
v_one_3380_ = lean_unsigned_to_nat(1u);
v_n_3381_ = lean_nat_sub(v_x_3376_, v_one_3380_);
lean_dec(v_x_3376_);
v_x_3389_ = lean_array_fget_borrowed(v_xs_3372_, v_n_3381_);
v___x_3390_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3373_, v_x_3389_);
if (lean_obj_tag(v___x_3390_) == 0)
{
lean_object* v___x_3391_; lean_object* v___x_3392_; 
lean_dec_ref(v_x_3377_);
v___x_3391_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3392_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3391_);
v_x_3376_ = v_n_3381_;
v_x_3377_ = v___x_3392_;
goto _start;
}
else
{
lean_object* v_val_3394_; 
v_val_3394_ = lean_ctor_get(v___x_3390_, 0);
lean_inc(v_val_3394_);
lean_dec_ref_known(v___x_3390_, 1);
if (lean_obj_tag(v_val_3394_) == 0)
{
lean_object* v_userName_3395_; lean_object* v_type_3396_; uint8_t v_bi_3397_; 
v_userName_3395_ = lean_ctor_get(v_val_3394_, 2);
lean_inc(v_userName_3395_);
v_type_3396_ = lean_ctor_get(v_val_3394_, 3);
lean_inc_ref(v_type_3396_);
v_bi_3397_ = lean_ctor_get_uint8(v_val_3394_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3394_, 4);
v_n_3383_ = v_userName_3395_;
v_ty_3384_ = v_type_3396_;
v_bi_3385_ = v_bi_3397_;
goto v___jp_3382_;
}
else
{
lean_object* v_userName_3398_; lean_object* v_type_3399_; lean_object* v_value_3400_; uint8_t v_nondep_3401_; uint8_t v___y_3408_; 
v_userName_3398_ = lean_ctor_get(v_val_3394_, 2);
lean_inc(v_userName_3398_);
v_type_3399_ = lean_ctor_get(v_val_3394_, 3);
lean_inc_ref(v_type_3399_);
v_value_3400_ = lean_ctor_get(v_val_3394_, 4);
lean_inc_ref(v_value_3400_);
v_nondep_3401_ = lean_ctor_get_uint8(v_val_3394_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3394_, 5);
if (v_nondep_3401_ == 0)
{
v___y_3408_ = v_nondep_3401_;
goto v___jp_3407_;
}
else
{
if (v_generalizeNondepLet_3375_ == 0)
{
v___y_3408_ = v_generalizeNondepLet_3375_;
goto v___jp_3407_;
}
else
{
uint8_t v___x_3412_; 
lean_dec_ref(v_value_3400_);
v___x_3412_ = 0;
v_n_3383_ = v_userName_3398_;
v_ty_3384_ = v_type_3399_;
v_bi_3385_ = v___x_3412_;
goto v___jp_3382_;
}
}
v___jp_3402_:
{
lean_object* v_ty_3403_; lean_object* v_val_3404_; lean_object* v___x_3405_; 
v_ty_3403_ = lean_expr_abstract_range(v_type_3399_, v_n_3381_, v_xs_3372_);
lean_dec_ref(v_type_3399_);
v_val_3404_ = lean_expr_abstract_range(v_value_3400_, v_n_3381_, v_xs_3372_);
lean_dec_ref(v_value_3400_);
v___x_3405_ = l_Lean_Expr_letE___override(v_userName_3398_, v_ty_3403_, v_val_3404_, v_x_3377_, v_nondep_3401_);
v_x_3376_ = v_n_3381_;
v_x_3377_ = v___x_3405_;
goto _start;
}
v___jp_3407_:
{
if (v_usedLetOnly_3374_ == 0)
{
goto v___jp_3402_;
}
else
{
if (v___y_3408_ == 0)
{
uint8_t v___x_3409_; 
v___x_3409_ = lean_expr_has_loose_bvar(v_x_3377_, v_zero_3378_);
if (v___x_3409_ == 0)
{
lean_object* v___x_3410_; 
lean_dec_ref(v_value_3400_);
lean_dec_ref(v_type_3399_);
lean_dec(v_userName_3398_);
v___x_3410_ = lean_expr_lower_loose_bvars(v_x_3377_, v_one_3380_, v_one_3380_);
lean_dec_ref(v_x_3377_);
v_x_3376_ = v_n_3381_;
v_x_3377_ = v___x_3410_;
goto _start;
}
else
{
goto v___jp_3402_;
}
}
else
{
goto v___jp_3402_;
}
}
}
}
}
v___jp_3382_:
{
lean_object* v_ty_3386_; lean_object* v___x_3387_; 
v_ty_3386_ = lean_expr_abstract_range(v_ty_3384_, v_n_3381_, v_xs_3372_);
lean_dec_ref(v_ty_3384_);
v___x_3387_ = l_Lean_mkLambda(v_n_3383_, v_bi_3385_, v_ty_3386_, v_x_3377_);
v_x_3376_ = v_n_3381_;
v_x_3377_ = v___x_3387_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0___boxed(lean_object* v_xs_3413_, lean_object* v_lctx_3414_, lean_object* v_usedLetOnly_3415_, lean_object* v_generalizeNondepLet_3416_, lean_object* v_x_3417_, lean_object* v_x_3418_){
_start:
{
uint8_t v_usedLetOnly_boxed_3419_; uint8_t v_generalizeNondepLet_boxed_3420_; lean_object* v_res_3421_; 
v_usedLetOnly_boxed_3419_ = lean_unbox(v_usedLetOnly_3415_);
v_generalizeNondepLet_boxed_3420_ = lean_unbox(v_generalizeNondepLet_3416_);
v_res_3421_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3413_, v_lctx_3414_, v_usedLetOnly_boxed_3419_, v_generalizeNondepLet_boxed_3420_, v_x_3417_, v_x_3418_);
lean_dec_ref(v_lctx_3414_);
lean_dec_ref(v_xs_3413_);
return v_res_3421_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(lean_object* v_xs_3422_, lean_object* v_lctx_3423_, uint8_t v_usedLetOnly_3424_, uint8_t v_generalizeNondepLet_3425_, lean_object* v_x_3426_, lean_object* v_x_3427_){
_start:
{
lean_object* v_zero_3428_; uint8_t v_isZero_3429_; 
v_zero_3428_ = lean_unsigned_to_nat(0u);
v_isZero_3429_ = lean_nat_dec_eq(v_x_3426_, v_zero_3428_);
if (v_isZero_3429_ == 1)
{
return v_x_3427_;
}
else
{
lean_object* v_one_3430_; lean_object* v_n_3431_; lean_object* v_n_3433_; lean_object* v_ty_3434_; uint8_t v_bi_3435_; lean_object* v_x_3439_; lean_object* v___x_3440_; 
v_one_3430_ = lean_unsigned_to_nat(1u);
v_n_3431_ = lean_nat_sub(v_x_3426_, v_one_3430_);
v_x_3439_ = lean_array_fget_borrowed(v_xs_3422_, v_n_3431_);
v___x_3440_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3423_, v_x_3439_);
if (lean_obj_tag(v___x_3440_) == 0)
{
lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; 
lean_dec_ref(v_x_3427_);
v___x_3441_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3442_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3441_);
v___x_3443_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3422_, v_lctx_3423_, v_usedLetOnly_3424_, v_generalizeNondepLet_3425_, v_n_3431_, v___x_3442_);
return v___x_3443_;
}
else
{
lean_object* v_val_3444_; 
v_val_3444_ = lean_ctor_get(v___x_3440_, 0);
lean_inc(v_val_3444_);
lean_dec_ref_known(v___x_3440_, 1);
if (lean_obj_tag(v_val_3444_) == 0)
{
lean_object* v_userName_3445_; lean_object* v_type_3446_; uint8_t v_bi_3447_; 
v_userName_3445_ = lean_ctor_get(v_val_3444_, 2);
lean_inc(v_userName_3445_);
v_type_3446_ = lean_ctor_get(v_val_3444_, 3);
lean_inc_ref(v_type_3446_);
v_bi_3447_ = lean_ctor_get_uint8(v_val_3444_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3444_, 4);
v_n_3433_ = v_userName_3445_;
v_ty_3434_ = v_type_3446_;
v_bi_3435_ = v_bi_3447_;
goto v___jp_3432_;
}
else
{
lean_object* v_userName_3448_; lean_object* v_type_3449_; lean_object* v_value_3450_; uint8_t v_nondep_3451_; uint8_t v___y_3458_; 
v_userName_3448_ = lean_ctor_get(v_val_3444_, 2);
lean_inc(v_userName_3448_);
v_type_3449_ = lean_ctor_get(v_val_3444_, 3);
lean_inc_ref(v_type_3449_);
v_value_3450_ = lean_ctor_get(v_val_3444_, 4);
lean_inc_ref(v_value_3450_);
v_nondep_3451_ = lean_ctor_get_uint8(v_val_3444_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3444_, 5);
if (v_nondep_3451_ == 0)
{
v___y_3458_ = v_nondep_3451_;
goto v___jp_3457_;
}
else
{
if (v_generalizeNondepLet_3425_ == 0)
{
v___y_3458_ = v_generalizeNondepLet_3425_;
goto v___jp_3457_;
}
else
{
uint8_t v___x_3462_; 
lean_dec_ref(v_value_3450_);
v___x_3462_ = 0;
v_n_3433_ = v_userName_3448_;
v_ty_3434_ = v_type_3449_;
v_bi_3435_ = v___x_3462_;
goto v___jp_3432_;
}
}
v___jp_3452_:
{
lean_object* v_ty_3453_; lean_object* v_val_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; 
v_ty_3453_ = lean_expr_abstract_range(v_type_3449_, v_n_3431_, v_xs_3422_);
lean_dec_ref(v_type_3449_);
v_val_3454_ = lean_expr_abstract_range(v_value_3450_, v_n_3431_, v_xs_3422_);
lean_dec_ref(v_value_3450_);
v___x_3455_ = l_Lean_Expr_letE___override(v_userName_3448_, v_ty_3453_, v_val_3454_, v_x_3427_, v_nondep_3451_);
v___x_3456_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3422_, v_lctx_3423_, v_usedLetOnly_3424_, v_generalizeNondepLet_3425_, v_n_3431_, v___x_3455_);
return v___x_3456_;
}
v___jp_3457_:
{
if (v_usedLetOnly_3424_ == 0)
{
goto v___jp_3452_;
}
else
{
if (v___y_3458_ == 0)
{
uint8_t v___x_3459_; 
v___x_3459_ = lean_expr_has_loose_bvar(v_x_3427_, v_zero_3428_);
if (v___x_3459_ == 0)
{
lean_object* v___x_3460_; lean_object* v___x_3461_; 
lean_dec_ref(v_value_3450_);
lean_dec_ref(v_type_3449_);
lean_dec(v_userName_3448_);
v___x_3460_ = lean_expr_lower_loose_bvars(v_x_3427_, v_one_3430_, v_one_3430_);
lean_dec_ref(v_x_3427_);
v___x_3461_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3422_, v_lctx_3423_, v_usedLetOnly_3424_, v_generalizeNondepLet_3425_, v_n_3431_, v___x_3460_);
return v___x_3461_;
}
else
{
goto v___jp_3452_;
}
}
else
{
goto v___jp_3452_;
}
}
}
}
}
v___jp_3432_:
{
lean_object* v_ty_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; 
v_ty_3436_ = lean_expr_abstract_range(v_ty_3434_, v_n_3431_, v_xs_3422_);
lean_dec_ref(v_ty_3434_);
v___x_3437_ = l_Lean_mkLambda(v_n_3433_, v_bi_3435_, v_ty_3436_, v_x_3427_);
v___x_3438_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3422_, v_lctx_3423_, v_usedLetOnly_3424_, v_generalizeNondepLet_3425_, v_n_3431_, v___x_3437_);
return v___x_3438_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0___boxed(lean_object* v_xs_3463_, lean_object* v_lctx_3464_, lean_object* v_usedLetOnly_3465_, lean_object* v_generalizeNondepLet_3466_, lean_object* v_x_3467_, lean_object* v_x_3468_){
_start:
{
uint8_t v_usedLetOnly_boxed_3469_; uint8_t v_generalizeNondepLet_boxed_3470_; lean_object* v_res_3471_; 
v_usedLetOnly_boxed_3469_ = lean_unbox(v_usedLetOnly_3465_);
v_generalizeNondepLet_boxed_3470_ = lean_unbox(v_generalizeNondepLet_3466_);
v_res_3471_ = l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(v_xs_3463_, v_lctx_3464_, v_usedLetOnly_boxed_3469_, v_generalizeNondepLet_boxed_3470_, v_x_3467_, v_x_3468_);
lean_dec(v_x_3467_);
lean_dec_ref(v_lctx_3464_);
lean_dec_ref(v_xs_3463_);
return v_res_3471_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda(lean_object* v_lctx_3472_, lean_object* v_xs_3473_, lean_object* v_b_3474_, uint8_t v_usedLetOnly_3475_, uint8_t v_generalizeNondepLet_3476_){
_start:
{
lean_object* v_b_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; 
v_b_3477_ = lean_expr_abstract(v_b_3474_, v_xs_3473_);
v___x_3478_ = lean_array_get_size(v_xs_3473_);
v___x_3479_ = l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(v_xs_3473_, v_lctx_3472_, v_usedLetOnly_3475_, v_generalizeNondepLet_3476_, v___x_3478_, v_b_3477_);
return v___x_3479_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda___boxed(lean_object* v_lctx_3480_, lean_object* v_xs_3481_, lean_object* v_b_3482_, lean_object* v_usedLetOnly_3483_, lean_object* v_generalizeNondepLet_3484_){
_start:
{
uint8_t v_usedLetOnly_boxed_3485_; uint8_t v_generalizeNondepLet_boxed_3486_; lean_object* v_res_3487_; 
v_usedLetOnly_boxed_3485_ = lean_unbox(v_usedLetOnly_3483_);
v_generalizeNondepLet_boxed_3486_ = lean_unbox(v_generalizeNondepLet_3484_);
v_res_3487_ = l_Lean_LocalContext_mkLambda(v_lctx_3480_, v_xs_3481_, v_b_3482_, v_usedLetOnly_boxed_3485_, v_generalizeNondepLet_boxed_3486_);
lean_dec_ref(v_b_3482_);
lean_dec_ref(v_xs_3481_);
lean_dec_ref(v_lctx_3480_);
return v_res_3487_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(lean_object* v_xs_3488_, lean_object* v_lctx_3489_, uint8_t v_usedLetOnly_3490_, uint8_t v_generalizeNondepLet_3491_, lean_object* v_x_3492_, lean_object* v_x_3493_){
_start:
{
lean_object* v_zero_3494_; uint8_t v_isZero_3495_; 
v_zero_3494_ = lean_unsigned_to_nat(0u);
v_isZero_3495_ = lean_nat_dec_eq(v_x_3492_, v_zero_3494_);
if (v_isZero_3495_ == 1)
{
lean_dec(v_x_3492_);
return v_x_3493_;
}
else
{
lean_object* v_one_3496_; lean_object* v_n_3497_; lean_object* v_n_3499_; lean_object* v_ty_3500_; uint8_t v_bi_3501_; lean_object* v_x_3505_; lean_object* v___x_3506_; 
v_one_3496_ = lean_unsigned_to_nat(1u);
v_n_3497_ = lean_nat_sub(v_x_3492_, v_one_3496_);
lean_dec(v_x_3492_);
v_x_3505_ = lean_array_fget_borrowed(v_xs_3488_, v_n_3497_);
v___x_3506_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3489_, v_x_3505_);
if (lean_obj_tag(v___x_3506_) == 0)
{
lean_object* v___x_3507_; lean_object* v___x_3508_; 
lean_dec_ref(v_x_3493_);
v___x_3507_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3508_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3507_);
v_x_3492_ = v_n_3497_;
v_x_3493_ = v___x_3508_;
goto _start;
}
else
{
lean_object* v_val_3510_; 
v_val_3510_ = lean_ctor_get(v___x_3506_, 0);
lean_inc(v_val_3510_);
lean_dec_ref_known(v___x_3506_, 1);
if (lean_obj_tag(v_val_3510_) == 0)
{
lean_object* v_userName_3511_; lean_object* v_type_3512_; uint8_t v_bi_3513_; 
v_userName_3511_ = lean_ctor_get(v_val_3510_, 2);
lean_inc(v_userName_3511_);
v_type_3512_ = lean_ctor_get(v_val_3510_, 3);
lean_inc_ref(v_type_3512_);
v_bi_3513_ = lean_ctor_get_uint8(v_val_3510_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3510_, 4);
v_n_3499_ = v_userName_3511_;
v_ty_3500_ = v_type_3512_;
v_bi_3501_ = v_bi_3513_;
goto v___jp_3498_;
}
else
{
lean_object* v_userName_3514_; lean_object* v_type_3515_; lean_object* v_value_3516_; uint8_t v_nondep_3517_; uint8_t v___y_3524_; 
v_userName_3514_ = lean_ctor_get(v_val_3510_, 2);
lean_inc(v_userName_3514_);
v_type_3515_ = lean_ctor_get(v_val_3510_, 3);
lean_inc_ref(v_type_3515_);
v_value_3516_ = lean_ctor_get(v_val_3510_, 4);
lean_inc_ref(v_value_3516_);
v_nondep_3517_ = lean_ctor_get_uint8(v_val_3510_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3510_, 5);
if (v_nondep_3517_ == 0)
{
v___y_3524_ = v_nondep_3517_;
goto v___jp_3523_;
}
else
{
if (v_generalizeNondepLet_3491_ == 0)
{
v___y_3524_ = v_generalizeNondepLet_3491_;
goto v___jp_3523_;
}
else
{
uint8_t v___x_3528_; 
lean_dec_ref(v_value_3516_);
v___x_3528_ = 0;
v_n_3499_ = v_userName_3514_;
v_ty_3500_ = v_type_3515_;
v_bi_3501_ = v___x_3528_;
goto v___jp_3498_;
}
}
v___jp_3518_:
{
lean_object* v_ty_3519_; lean_object* v_val_3520_; lean_object* v___x_3521_; 
v_ty_3519_ = lean_expr_abstract_range(v_type_3515_, v_n_3497_, v_xs_3488_);
lean_dec_ref(v_type_3515_);
v_val_3520_ = lean_expr_abstract_range(v_value_3516_, v_n_3497_, v_xs_3488_);
lean_dec_ref(v_value_3516_);
v___x_3521_ = l_Lean_Expr_letE___override(v_userName_3514_, v_ty_3519_, v_val_3520_, v_x_3493_, v_nondep_3517_);
v_x_3492_ = v_n_3497_;
v_x_3493_ = v___x_3521_;
goto _start;
}
v___jp_3523_:
{
if (v_usedLetOnly_3490_ == 0)
{
goto v___jp_3518_;
}
else
{
if (v___y_3524_ == 0)
{
uint8_t v___x_3525_; 
v___x_3525_ = lean_expr_has_loose_bvar(v_x_3493_, v_zero_3494_);
if (v___x_3525_ == 0)
{
lean_object* v___x_3526_; 
lean_dec_ref(v_value_3516_);
lean_dec_ref(v_type_3515_);
lean_dec(v_userName_3514_);
v___x_3526_ = lean_expr_lower_loose_bvars(v_x_3493_, v_one_3496_, v_one_3496_);
lean_dec_ref(v_x_3493_);
v_x_3492_ = v_n_3497_;
v_x_3493_ = v___x_3526_;
goto _start;
}
else
{
goto v___jp_3518_;
}
}
else
{
goto v___jp_3518_;
}
}
}
}
}
v___jp_3498_:
{
lean_object* v_ty_3502_; lean_object* v___x_3503_; 
v_ty_3502_ = lean_expr_abstract_range(v_ty_3500_, v_n_3497_, v_xs_3488_);
lean_dec_ref(v_ty_3500_);
v___x_3503_ = l_Lean_mkForall(v_n_3499_, v_bi_3501_, v_ty_3502_, v_x_3493_);
v_x_3492_ = v_n_3497_;
v_x_3493_ = v___x_3503_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0___boxed(lean_object* v_xs_3529_, lean_object* v_lctx_3530_, lean_object* v_usedLetOnly_3531_, lean_object* v_generalizeNondepLet_3532_, lean_object* v_x_3533_, lean_object* v_x_3534_){
_start:
{
uint8_t v_usedLetOnly_boxed_3535_; uint8_t v_generalizeNondepLet_boxed_3536_; lean_object* v_res_3537_; 
v_usedLetOnly_boxed_3535_ = lean_unbox(v_usedLetOnly_3531_);
v_generalizeNondepLet_boxed_3536_ = lean_unbox(v_generalizeNondepLet_3532_);
v_res_3537_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3529_, v_lctx_3530_, v_usedLetOnly_boxed_3535_, v_generalizeNondepLet_boxed_3536_, v_x_3533_, v_x_3534_);
lean_dec_ref(v_lctx_3530_);
lean_dec_ref(v_xs_3529_);
return v_res_3537_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(lean_object* v_xs_3538_, lean_object* v_lctx_3539_, uint8_t v_usedLetOnly_3540_, uint8_t v_generalizeNondepLet_3541_, lean_object* v_x_3542_, lean_object* v_x_3543_){
_start:
{
lean_object* v_zero_3544_; uint8_t v_isZero_3545_; 
v_zero_3544_ = lean_unsigned_to_nat(0u);
v_isZero_3545_ = lean_nat_dec_eq(v_x_3542_, v_zero_3544_);
if (v_isZero_3545_ == 1)
{
return v_x_3543_;
}
else
{
lean_object* v_one_3546_; lean_object* v_n_3547_; lean_object* v_n_3549_; lean_object* v_ty_3550_; uint8_t v_bi_3551_; lean_object* v_x_3555_; lean_object* v___x_3556_; 
v_one_3546_ = lean_unsigned_to_nat(1u);
v_n_3547_ = lean_nat_sub(v_x_3542_, v_one_3546_);
v_x_3555_ = lean_array_fget_borrowed(v_xs_3538_, v_n_3547_);
v___x_3556_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3539_, v_x_3555_);
if (lean_obj_tag(v___x_3556_) == 0)
{
lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; 
lean_dec_ref(v_x_3543_);
v___x_3557_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3558_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3557_);
v___x_3559_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3538_, v_lctx_3539_, v_usedLetOnly_3540_, v_generalizeNondepLet_3541_, v_n_3547_, v___x_3558_);
return v___x_3559_;
}
else
{
lean_object* v_val_3560_; 
v_val_3560_ = lean_ctor_get(v___x_3556_, 0);
lean_inc(v_val_3560_);
lean_dec_ref_known(v___x_3556_, 1);
if (lean_obj_tag(v_val_3560_) == 0)
{
lean_object* v_userName_3561_; lean_object* v_type_3562_; uint8_t v_bi_3563_; 
v_userName_3561_ = lean_ctor_get(v_val_3560_, 2);
lean_inc(v_userName_3561_);
v_type_3562_ = lean_ctor_get(v_val_3560_, 3);
lean_inc_ref(v_type_3562_);
v_bi_3563_ = lean_ctor_get_uint8(v_val_3560_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3560_, 4);
v_n_3549_ = v_userName_3561_;
v_ty_3550_ = v_type_3562_;
v_bi_3551_ = v_bi_3563_;
goto v___jp_3548_;
}
else
{
lean_object* v_userName_3564_; lean_object* v_type_3565_; lean_object* v_value_3566_; uint8_t v_nondep_3567_; uint8_t v___y_3574_; 
v_userName_3564_ = lean_ctor_get(v_val_3560_, 2);
lean_inc(v_userName_3564_);
v_type_3565_ = lean_ctor_get(v_val_3560_, 3);
lean_inc_ref(v_type_3565_);
v_value_3566_ = lean_ctor_get(v_val_3560_, 4);
lean_inc_ref(v_value_3566_);
v_nondep_3567_ = lean_ctor_get_uint8(v_val_3560_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3560_, 5);
if (v_nondep_3567_ == 0)
{
v___y_3574_ = v_nondep_3567_;
goto v___jp_3573_;
}
else
{
if (v_generalizeNondepLet_3541_ == 0)
{
v___y_3574_ = v_generalizeNondepLet_3541_;
goto v___jp_3573_;
}
else
{
uint8_t v___x_3578_; 
lean_dec_ref(v_value_3566_);
v___x_3578_ = 0;
v_n_3549_ = v_userName_3564_;
v_ty_3550_ = v_type_3565_;
v_bi_3551_ = v___x_3578_;
goto v___jp_3548_;
}
}
v___jp_3568_:
{
lean_object* v_ty_3569_; lean_object* v_val_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; 
v_ty_3569_ = lean_expr_abstract_range(v_type_3565_, v_n_3547_, v_xs_3538_);
lean_dec_ref(v_type_3565_);
v_val_3570_ = lean_expr_abstract_range(v_value_3566_, v_n_3547_, v_xs_3538_);
lean_dec_ref(v_value_3566_);
v___x_3571_ = l_Lean_Expr_letE___override(v_userName_3564_, v_ty_3569_, v_val_3570_, v_x_3543_, v_nondep_3567_);
v___x_3572_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3538_, v_lctx_3539_, v_usedLetOnly_3540_, v_generalizeNondepLet_3541_, v_n_3547_, v___x_3571_);
return v___x_3572_;
}
v___jp_3573_:
{
if (v_usedLetOnly_3540_ == 0)
{
goto v___jp_3568_;
}
else
{
if (v___y_3574_ == 0)
{
uint8_t v___x_3575_; 
v___x_3575_ = lean_expr_has_loose_bvar(v_x_3543_, v_zero_3544_);
if (v___x_3575_ == 0)
{
lean_object* v___x_3576_; lean_object* v___x_3577_; 
lean_dec_ref(v_value_3566_);
lean_dec_ref(v_type_3565_);
lean_dec(v_userName_3564_);
v___x_3576_ = lean_expr_lower_loose_bvars(v_x_3543_, v_one_3546_, v_one_3546_);
lean_dec_ref(v_x_3543_);
v___x_3577_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3538_, v_lctx_3539_, v_usedLetOnly_3540_, v_generalizeNondepLet_3541_, v_n_3547_, v___x_3576_);
return v___x_3577_;
}
else
{
goto v___jp_3568_;
}
}
else
{
goto v___jp_3568_;
}
}
}
}
}
v___jp_3548_:
{
lean_object* v_ty_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; 
v_ty_3552_ = lean_expr_abstract_range(v_ty_3550_, v_n_3547_, v_xs_3538_);
lean_dec_ref(v_ty_3550_);
v___x_3553_ = l_Lean_mkForall(v_n_3549_, v_bi_3551_, v_ty_3552_, v_x_3543_);
v___x_3554_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3538_, v_lctx_3539_, v_usedLetOnly_3540_, v_generalizeNondepLet_3541_, v_n_3547_, v___x_3553_);
return v___x_3554_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0___boxed(lean_object* v_xs_3579_, lean_object* v_lctx_3580_, lean_object* v_usedLetOnly_3581_, lean_object* v_generalizeNondepLet_3582_, lean_object* v_x_3583_, lean_object* v_x_3584_){
_start:
{
uint8_t v_usedLetOnly_boxed_3585_; uint8_t v_generalizeNondepLet_boxed_3586_; lean_object* v_res_3587_; 
v_usedLetOnly_boxed_3585_ = lean_unbox(v_usedLetOnly_3581_);
v_generalizeNondepLet_boxed_3586_ = lean_unbox(v_generalizeNondepLet_3582_);
v_res_3587_ = l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(v_xs_3579_, v_lctx_3580_, v_usedLetOnly_boxed_3585_, v_generalizeNondepLet_boxed_3586_, v_x_3583_, v_x_3584_);
lean_dec(v_x_3583_);
lean_dec_ref(v_lctx_3580_);
lean_dec_ref(v_xs_3579_);
return v_res_3587_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall(lean_object* v_lctx_3588_, lean_object* v_xs_3589_, lean_object* v_b_3590_, uint8_t v_usedLetOnly_3591_, uint8_t v_generalizeNondepLet_3592_){
_start:
{
lean_object* v_b_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
v_b_3593_ = lean_expr_abstract(v_b_3590_, v_xs_3589_);
v___x_3594_ = lean_array_get_size(v_xs_3589_);
v___x_3595_ = l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(v_xs_3589_, v_lctx_3588_, v_usedLetOnly_3591_, v_generalizeNondepLet_3592_, v___x_3594_, v_b_3593_);
return v___x_3595_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall___boxed(lean_object* v_lctx_3596_, lean_object* v_xs_3597_, lean_object* v_b_3598_, lean_object* v_usedLetOnly_3599_, lean_object* v_generalizeNondepLet_3600_){
_start:
{
uint8_t v_usedLetOnly_boxed_3601_; uint8_t v_generalizeNondepLet_boxed_3602_; lean_object* v_res_3603_; 
v_usedLetOnly_boxed_3601_ = lean_unbox(v_usedLetOnly_3599_);
v_generalizeNondepLet_boxed_3602_ = lean_unbox(v_generalizeNondepLet_3600_);
v_res_3603_ = l_Lean_LocalContext_mkForall(v_lctx_3596_, v_xs_3597_, v_b_3598_, v_usedLetOnly_boxed_3601_, v_generalizeNondepLet_boxed_3602_);
lean_dec_ref(v_b_3598_);
lean_dec_ref(v_xs_3597_);
lean_dec_ref(v_lctx_3596_);
return v_res_3603_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg___lam__0(lean_object* v_toPure_3604_, lean_object* v_p_3605_, lean_object* v_d_3606_){
_start:
{
if (lean_obj_tag(v_d_3606_) == 0)
{
uint8_t v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; 
lean_dec(v_p_3605_);
v___x_3607_ = 0;
v___x_3608_ = lean_box(v___x_3607_);
v___x_3609_ = lean_apply_2(v_toPure_3604_, lean_box(0), v___x_3608_);
return v___x_3609_;
}
else
{
lean_object* v_val_3610_; lean_object* v___x_3611_; 
lean_dec(v_toPure_3604_);
v_val_3610_ = lean_ctor_get(v_d_3606_, 0);
lean_inc(v_val_3610_);
lean_dec_ref_known(v_d_3606_, 1);
v___x_3611_ = lean_apply_1(v_p_3605_, v_val_3610_);
return v___x_3611_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg(lean_object* v_inst_3612_, lean_object* v_lctx_3613_, lean_object* v_p_3614_){
_start:
{
lean_object* v_toApplicative_3615_; lean_object* v_decls_3616_; lean_object* v_toPure_3617_; lean_object* v___f_3618_; lean_object* v___x_3619_; 
v_toApplicative_3615_ = lean_ctor_get(v_inst_3612_, 0);
v_decls_3616_ = lean_ctor_get(v_lctx_3613_, 1);
lean_inc_ref(v_decls_3616_);
lean_dec_ref(v_lctx_3613_);
v_toPure_3617_ = lean_ctor_get(v_toApplicative_3615_, 1);
lean_inc(v_toPure_3617_);
v___f_3618_ = lean_alloc_closure((void*)(l_Lean_LocalContext_anyM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3618_, 0, v_toPure_3617_);
lean_closure_set(v___f_3618_, 1, v_p_3614_);
v___x_3619_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3612_, v_decls_3616_, v___f_3618_);
return v___x_3619_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM(lean_object* v_m_3620_, lean_object* v_inst_3621_, lean_object* v_lctx_3622_, lean_object* v_p_3623_){
_start:
{
lean_object* v_toApplicative_3624_; lean_object* v_decls_3625_; lean_object* v_toPure_3626_; lean_object* v___f_3627_; lean_object* v___x_3628_; 
v_toApplicative_3624_ = lean_ctor_get(v_inst_3621_, 0);
v_decls_3625_ = lean_ctor_get(v_lctx_3622_, 1);
lean_inc_ref(v_decls_3625_);
lean_dec_ref(v_lctx_3622_);
v_toPure_3626_ = lean_ctor_get(v_toApplicative_3624_, 1);
lean_inc(v_toPure_3626_);
v___f_3627_ = lean_alloc_closure((void*)(l_Lean_LocalContext_anyM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3627_, 0, v_toPure_3626_);
lean_closure_set(v___f_3627_, 1, v_p_3623_);
v___x_3628_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3621_, v_decls_3625_, v___f_3627_);
return v___x_3628_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0(lean_object* v_toPure_3629_, uint8_t v_b_3630_){
_start:
{
if (v_b_3630_ == 0)
{
uint8_t v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; 
v___x_3631_ = 1;
v___x_3632_ = lean_box(v___x_3631_);
v___x_3633_ = lean_apply_2(v_toPure_3629_, lean_box(0), v___x_3632_);
return v___x_3633_;
}
else
{
uint8_t v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; 
v___x_3634_ = 0;
v___x_3635_ = lean_box(v___x_3634_);
v___x_3636_ = lean_apply_2(v_toPure_3629_, lean_box(0), v___x_3635_);
return v___x_3636_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0___boxed(lean_object* v_toPure_3637_, lean_object* v_b_3638_){
_start:
{
uint8_t v_b_boxed_3639_; lean_object* v_res_3640_; 
v_b_boxed_3639_ = lean_unbox(v_b_3638_);
v_res_3640_ = l_Lean_LocalContext_allM___redArg___lam__0(v_toPure_3637_, v_b_boxed_3639_);
return v_res_3640_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__2(lean_object* v_toPure_3641_, lean_object* v_toBind_3642_, lean_object* v___f_3643_, lean_object* v_p_3644_, lean_object* v_v_3645_){
_start:
{
if (lean_obj_tag(v_v_3645_) == 0)
{
uint8_t v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; 
lean_dec(v_p_3644_);
v___x_3646_ = 1;
v___x_3647_ = lean_box(v___x_3646_);
v___x_3648_ = lean_apply_2(v_toPure_3641_, lean_box(0), v___x_3647_);
v___x_3649_ = lean_apply_4(v_toBind_3642_, lean_box(0), lean_box(0), v___x_3648_, v___f_3643_);
return v___x_3649_;
}
else
{
lean_object* v_val_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; 
lean_dec(v_toPure_3641_);
v_val_3650_ = lean_ctor_get(v_v_3645_, 0);
lean_inc(v_val_3650_);
lean_dec_ref_known(v_v_3645_, 1);
v___x_3651_ = lean_apply_1(v_p_3644_, v_val_3650_);
v___x_3652_ = lean_apply_4(v_toBind_3642_, lean_box(0), lean_box(0), v___x_3651_, v___f_3643_);
return v___x_3652_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg(lean_object* v_inst_3653_, lean_object* v_lctx_3654_, lean_object* v_p_3655_){
_start:
{
lean_object* v_toApplicative_3656_; lean_object* v_decls_3657_; lean_object* v_toBind_3658_; lean_object* v_toPure_3659_; lean_object* v___f_3660_; lean_object* v___f_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; 
v_toApplicative_3656_ = lean_ctor_get(v_inst_3653_, 0);
v_decls_3657_ = lean_ctor_get(v_lctx_3654_, 1);
lean_inc_ref(v_decls_3657_);
lean_dec_ref(v_lctx_3654_);
v_toBind_3658_ = lean_ctor_get(v_inst_3653_, 1);
lean_inc_n(v_toBind_3658_, 2);
v_toPure_3659_ = lean_ctor_get(v_toApplicative_3656_, 1);
lean_inc_n(v_toPure_3659_, 2);
v___f_3660_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3660_, 0, v_toPure_3659_);
lean_inc_ref(v___f_3660_);
v___f_3661_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3661_, 0, v_toPure_3659_);
lean_closure_set(v___f_3661_, 1, v_toBind_3658_);
lean_closure_set(v___f_3661_, 2, v___f_3660_);
lean_closure_set(v___f_3661_, 3, v_p_3655_);
v___x_3662_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3653_, v_decls_3657_, v___f_3661_);
v___x_3663_ = lean_apply_4(v_toBind_3658_, lean_box(0), lean_box(0), v___x_3662_, v___f_3660_);
return v___x_3663_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM(lean_object* v_m_3664_, lean_object* v_inst_3665_, lean_object* v_lctx_3666_, lean_object* v_p_3667_){
_start:
{
lean_object* v_toApplicative_3668_; lean_object* v_decls_3669_; lean_object* v_toBind_3670_; lean_object* v_toPure_3671_; lean_object* v___f_3672_; lean_object* v___f_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; 
v_toApplicative_3668_ = lean_ctor_get(v_inst_3665_, 0);
v_decls_3669_ = lean_ctor_get(v_lctx_3666_, 1);
lean_inc_ref(v_decls_3669_);
lean_dec_ref(v_lctx_3666_);
v_toBind_3670_ = lean_ctor_get(v_inst_3665_, 1);
lean_inc_n(v_toBind_3670_, 2);
v_toPure_3671_ = lean_ctor_get(v_toApplicative_3668_, 1);
lean_inc_n(v_toPure_3671_, 2);
v___f_3672_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3672_, 0, v_toPure_3671_);
lean_inc_ref(v___f_3672_);
v___f_3673_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3673_, 0, v_toPure_3671_);
lean_closure_set(v___f_3673_, 1, v_toBind_3670_);
lean_closure_set(v___f_3673_, 2, v___f_3672_);
lean_closure_set(v___f_3673_, 3, v_p_3667_);
v___x_3674_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3665_, v_decls_3669_, v___f_3673_);
v___x_3675_ = lean_apply_4(v_toBind_3670_, lean_box(0), lean_box(0), v___x_3674_, v___f_3672_);
return v___x_3675_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_any___lam__0(lean_object* v_p_3676_, lean_object* v_d_3677_){
_start:
{
if (lean_obj_tag(v_d_3677_) == 0)
{
uint8_t v___x_3678_; 
lean_dec_ref(v_p_3676_);
v___x_3678_ = 0;
return v___x_3678_;
}
else
{
lean_object* v_val_3679_; lean_object* v___x_3680_; uint8_t v___x_3681_; 
v_val_3679_ = lean_ctor_get(v_d_3677_, 0);
lean_inc(v_val_3679_);
lean_dec_ref_known(v_d_3677_, 1);
v___x_3680_ = lean_apply_1(v_p_3676_, v_val_3679_);
v___x_3681_ = lean_unbox(v___x_3680_);
return v___x_3681_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___lam__0___boxed(lean_object* v_p_3682_, lean_object* v_d_3683_){
_start:
{
uint8_t v_res_3684_; lean_object* v_r_3685_; 
v_res_3684_ = l_Lean_LocalContext_any___lam__0(v_p_3682_, v_d_3683_);
v_r_3685_ = lean_box(v_res_3684_);
return v_r_3685_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_any(lean_object* v_lctx_3686_, lean_object* v_p_3687_){
_start:
{
lean_object* v___x_3688_; lean_object* v_decls_3689_; lean_object* v___f_3690_; lean_object* v___x_3691_; uint8_t v___x_3692_; 
v___x_3688_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v_decls_3689_ = lean_ctor_get(v_lctx_3686_, 1);
lean_inc_ref(v_decls_3689_);
lean_dec_ref(v_lctx_3686_);
v___f_3690_ = lean_alloc_closure((void*)(l_Lean_LocalContext_any___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3690_, 0, v_p_3687_);
v___x_3691_ = l_Lean_PersistentArray_anyM___redArg(v___x_3688_, v_decls_3689_, v___f_3690_);
v___x_3692_ = lean_unbox(v___x_3691_);
lean_dec(v___x_3691_);
return v___x_3692_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___boxed(lean_object* v_lctx_3693_, lean_object* v_p_3694_){
_start:
{
uint8_t v_res_3695_; lean_object* v_r_3696_; 
v_res_3695_ = l_Lean_LocalContext_any(v_lctx_3693_, v_p_3694_);
v_r_3696_ = lean_box(v_res_3695_);
return v_r_3696_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_all___lam__0(lean_object* v_p_3697_, lean_object* v_v_3698_){
_start:
{
if (lean_obj_tag(v_v_3698_) == 0)
{
uint8_t v___x_3699_; 
lean_dec_ref(v_p_3697_);
v___x_3699_ = 0;
return v___x_3699_;
}
else
{
lean_object* v_val_3700_; lean_object* v___x_3701_; uint8_t v___x_3702_; 
v_val_3700_ = lean_ctor_get(v_v_3698_, 0);
lean_inc(v_val_3700_);
lean_dec_ref_known(v_v_3698_, 1);
v___x_3701_ = lean_apply_1(v_p_3697_, v_val_3700_);
v___x_3702_ = lean_unbox(v___x_3701_);
if (v___x_3702_ == 0)
{
uint8_t v___x_3703_; 
v___x_3703_ = 1;
return v___x_3703_;
}
else
{
uint8_t v___x_3704_; 
v___x_3704_ = 0;
return v___x_3704_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___lam__0___boxed(lean_object* v_p_3705_, lean_object* v_v_3706_){
_start:
{
uint8_t v_res_3707_; lean_object* v_r_3708_; 
v_res_3707_ = l_Lean_LocalContext_all___lam__0(v_p_3705_, v_v_3706_);
v_r_3708_ = lean_box(v_res_3707_);
return v_r_3708_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_all(lean_object* v_lctx_3709_, lean_object* v_p_3710_){
_start:
{
lean_object* v___x_3711_; lean_object* v_decls_3712_; lean_object* v___f_3713_; lean_object* v___x_3714_; uint8_t v___x_3715_; 
v___x_3711_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v_decls_3712_ = lean_ctor_get(v_lctx_3709_, 1);
lean_inc_ref(v_decls_3712_);
lean_dec_ref(v_lctx_3709_);
v___f_3713_ = lean_alloc_closure((void*)(l_Lean_LocalContext_all___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3713_, 0, v_p_3710_);
v___x_3714_ = l_Lean_PersistentArray_anyM___redArg(v___x_3711_, v_decls_3712_, v___f_3713_);
v___x_3715_ = lean_unbox(v___x_3714_);
lean_dec(v___x_3714_);
if (v___x_3715_ == 0)
{
uint8_t v___x_3716_; 
v___x_3716_ = 1;
return v___x_3716_;
}
else
{
uint8_t v___x_3717_; 
v___x_3717_ = 0;
return v___x_3717_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___boxed(lean_object* v_lctx_3718_, lean_object* v_p_3719_){
_start:
{
uint8_t v_res_3720_; lean_object* v_r_3721_; 
v_res_3720_ = l_Lean_LocalContext_all(v_lctx_3718_, v_p_3719_);
v_r_3721_ = lean_box(v_res_3720_);
return v_r_3721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(lean_object* v_i_3722_, lean_object* v_a_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_){
_start:
{
lean_object* v_zero_3726_; uint8_t v_isZero_3727_; 
v_zero_3726_ = lean_unsigned_to_nat(0u);
v_isZero_3727_ = lean_nat_dec_eq(v_i_3722_, v_zero_3726_);
if (v_isZero_3727_ == 1)
{
lean_object* v___x_3728_; lean_object* v___x_3729_; 
lean_dec(v_i_3722_);
v___x_3728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3728_, 0, v_a_3723_);
lean_ctor_set(v___x_3728_, 1, v___y_3724_);
v___x_3729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3729_, 0, v___x_3728_);
lean_ctor_set(v___x_3729_, 1, v___y_3725_);
return v___x_3729_;
}
else
{
lean_object* v_decls_3730_; lean_object* v_size_3731_; lean_object* v___x_3732_; lean_object* v_one_3733_; lean_object* v_n_3734_; lean_object* v___y_3736_; lean_object* v___y_3737_; lean_object* v___y_3738_; lean_object* v___y_3739_; lean_object* v___y_3743_; lean_object* v___y_3744_; lean_object* v___y_3751_; lean_object* v___y_3752_; uint8_t v___y_3753_; lean_object* v___y_3757_; lean_object* v___y_3758_; lean_object* v___y_3763_; uint8_t v___x_3767_; 
v_decls_3730_ = lean_ctor_get(v_a_3723_, 1);
v_size_3731_ = lean_ctor_get(v_decls_3730_, 2);
v___x_3732_ = lean_box(0);
v_one_3733_ = lean_unsigned_to_nat(1u);
v_n_3734_ = lean_nat_sub(v_i_3722_, v_one_3733_);
lean_dec(v_i_3722_);
v___x_3767_ = lean_nat_dec_lt(v_n_3734_, v_size_3731_);
if (v___x_3767_ == 0)
{
lean_object* v___x_3768_; 
v___x_3768_ = l_outOfBounds___redArg(v___x_3732_);
v___y_3763_ = v___x_3768_;
goto v___jp_3762_;
}
else
{
lean_object* v___x_3769_; 
v___x_3769_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3732_, v_decls_3730_, v_n_3734_);
v___y_3763_ = v___x_3769_;
goto v___jp_3762_;
}
v___jp_3735_:
{
lean_object* v___x_3740_; 
v___x_3740_ = l_Lean_LocalContext_setUserName(v_a_3723_, v___y_3739_, v___y_3738_);
lean_dec(v___y_3739_);
v_i_3722_ = v_n_3734_;
v_a_3723_ = v___x_3740_;
v___y_3724_ = v___y_3737_;
v___y_3725_ = v___y_3736_;
goto _start;
}
v___jp_3742_:
{
lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v_fst_3747_; lean_object* v_snd_3748_; lean_object* v_fvarId_3749_; 
lean_inc(v___y_3744_);
v___x_3745_ = l_Lean_NameSet_insert(v___y_3724_, v___y_3744_);
v___x_3746_ = l_Lean_sanitizeName(v___y_3744_, v___y_3725_);
v_fst_3747_ = lean_ctor_get(v___x_3746_, 0);
lean_inc(v_fst_3747_);
v_snd_3748_ = lean_ctor_get(v___x_3746_, 1);
lean_inc(v_snd_3748_);
lean_dec_ref(v___x_3746_);
v_fvarId_3749_ = lean_ctor_get(v___y_3743_, 1);
lean_inc(v_fvarId_3749_);
lean_dec_ref(v___y_3743_);
v___y_3736_ = v_snd_3748_;
v___y_3737_ = v___x_3745_;
v___y_3738_ = v_fst_3747_;
v___y_3739_ = v_fvarId_3749_;
goto v___jp_3735_;
}
v___jp_3750_:
{
if (v___y_3753_ == 0)
{
lean_object* v___x_3754_; 
lean_dec_ref(v___y_3751_);
v___x_3754_ = l_Lean_NameSet_insert(v___y_3724_, v___y_3752_);
v_i_3722_ = v_n_3734_;
v___y_3724_ = v___x_3754_;
goto _start;
}
else
{
v___y_3743_ = v___y_3751_;
v___y_3744_ = v___y_3752_;
goto v___jp_3742_;
}
}
v___jp_3756_:
{
uint8_t v___x_3759_; 
v___x_3759_ = l_Lean_Name_hasMacroScopes(v___y_3758_);
if (v___x_3759_ == 0)
{
lean_object* v_userName_3760_; uint8_t v___x_3761_; 
v_userName_3760_ = lean_ctor_get(v___y_3757_, 2);
v___x_3761_ = l_Lean_NameSet_contains(v___y_3724_, v_userName_3760_);
v___y_3751_ = v___y_3757_;
v___y_3752_ = v___y_3758_;
v___y_3753_ = v___x_3761_;
goto v___jp_3750_;
}
else
{
v___y_3743_ = v___y_3757_;
v___y_3744_ = v___y_3758_;
goto v___jp_3742_;
}
}
v___jp_3762_:
{
if (lean_obj_tag(v___y_3763_) == 0)
{
v_i_3722_ = v_n_3734_;
goto _start;
}
else
{
lean_object* v_val_3765_; lean_object* v_userName_3766_; 
v_val_3765_ = lean_ctor_get(v___y_3763_, 0);
lean_inc(v_val_3765_);
lean_dec_ref_known(v___y_3763_, 1);
v_userName_3766_ = lean_ctor_get(v_val_3765_, 2);
lean_inc(v_userName_3766_);
v___y_3757_ = v_val_3765_;
v___y_3758_ = v_userName_3766_;
goto v___jp_3756_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sanitizeNames(lean_object* v_lctx_3770_, lean_object* v_a_3771_){
_start:
{
lean_object* v_options_3772_; uint8_t v___x_3773_; 
v_options_3772_ = lean_ctor_get(v_a_3771_, 0);
v___x_3773_ = l_Lean_getSanitizeNames(v_options_3772_);
if (v___x_3773_ == 0)
{
lean_object* v___x_3774_; 
v___x_3774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3774_, 0, v_lctx_3770_);
lean_ctor_set(v___x_3774_, 1, v_a_3771_);
return v___x_3774_;
}
else
{
lean_object* v_decls_3775_; lean_object* v_size_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v_fst_3779_; lean_object* v_snd_3780_; lean_object* v_fst_3781_; lean_object* v___x_3783_; uint8_t v_isShared_3784_; uint8_t v_isSharedCheck_3788_; 
v_decls_3775_ = lean_ctor_get(v_lctx_3770_, 1);
v_size_3776_ = lean_ctor_get(v_decls_3775_, 2);
lean_inc(v_size_3776_);
v___x_3777_ = l_Lean_NameSet_empty;
v___x_3778_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(v_size_3776_, v_lctx_3770_, v___x_3777_, v_a_3771_);
v_fst_3779_ = lean_ctor_get(v___x_3778_, 0);
lean_inc(v_fst_3779_);
v_snd_3780_ = lean_ctor_get(v___x_3778_, 1);
lean_inc(v_snd_3780_);
lean_dec_ref(v___x_3778_);
v_fst_3781_ = lean_ctor_get(v_fst_3779_, 0);
v_isSharedCheck_3788_ = !lean_is_exclusive(v_fst_3779_);
if (v_isSharedCheck_3788_ == 0)
{
lean_object* v_unused_3789_; 
v_unused_3789_ = lean_ctor_get(v_fst_3779_, 1);
lean_dec(v_unused_3789_);
v___x_3783_ = v_fst_3779_;
v_isShared_3784_ = v_isSharedCheck_3788_;
goto v_resetjp_3782_;
}
else
{
lean_inc(v_fst_3781_);
lean_dec(v_fst_3779_);
v___x_3783_ = lean_box(0);
v_isShared_3784_ = v_isSharedCheck_3788_;
goto v_resetjp_3782_;
}
v_resetjp_3782_:
{
lean_object* v___x_3786_; 
if (v_isShared_3784_ == 0)
{
lean_ctor_set(v___x_3783_, 1, v_snd_3780_);
v___x_3786_ = v___x_3783_;
goto v_reusejp_3785_;
}
else
{
lean_object* v_reuseFailAlloc_3787_; 
v_reuseFailAlloc_3787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3787_, 0, v_fst_3781_);
lean_ctor_set(v_reuseFailAlloc_3787_, 1, v_snd_3780_);
v___x_3786_ = v_reuseFailAlloc_3787_;
goto v_reusejp_3785_;
}
v_reusejp_3785_:
{
return v___x_3786_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(lean_object* v_n_3790_, lean_object* v_i_3791_, lean_object* v_a_3792_, lean_object* v_a_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_){
_start:
{
lean_object* v___x_3796_; 
v___x_3796_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(v_i_3791_, v_a_3793_, v___y_3794_, v___y_3795_);
return v___x_3796_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___boxed(lean_object* v_n_3797_, lean_object* v_i_3798_, lean_object* v_a_3799_, lean_object* v_a_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_){
_start:
{
lean_object* v_res_3803_; 
v_res_3803_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(v_n_3797_, v_i_3798_, v_a_3799_, v_a_3800_, v___y_3801_, v___y_3802_);
lean_dec(v_n_3797_);
return v_res_3803_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f(lean_object* v_lctx_3804_, lean_object* v_fvarId_3805_){
_start:
{
lean_object* v___y_3807_; lean_object* v___y_3808_; lean_object* v___y_3809_; lean_object* v___y_3814_; lean_object* v___y_3815_; lean_object* v___y_3816_; lean_object* v___x_3818_; 
v___x_3818_ = lean_local_ctx_find(v_lctx_3804_, v_fvarId_3805_);
if (lean_obj_tag(v___x_3818_) == 0)
{
lean_object* v___x_3819_; 
v___x_3819_ = lean_box(0);
return v___x_3819_;
}
else
{
lean_object* v_val_3820_; lean_object* v___y_3822_; lean_object* v_userName_3827_; 
v_val_3820_ = lean_ctor_get(v___x_3818_, 0);
lean_inc(v_val_3820_);
lean_dec_ref_known(v___x_3818_, 1);
v_userName_3827_ = lean_ctor_get(v_val_3820_, 2);
lean_inc(v_userName_3827_);
v___y_3822_ = v_userName_3827_;
goto v___jp_3821_;
v___jp_3821_:
{
lean_object* v___x_3823_; 
v___x_3823_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_3804_, v___y_3822_);
if (lean_obj_tag(v___x_3823_) == 0)
{
lean_object* v___x_3824_; 
lean_dec(v___y_3822_);
lean_dec(v_val_3820_);
v___x_3824_ = lean_box(0);
return v___x_3824_;
}
else
{
lean_object* v_val_3825_; lean_object* v_fvarId_3826_; 
v_val_3825_ = lean_ctor_get(v___x_3823_, 0);
lean_inc(v_val_3825_);
lean_dec_ref_known(v___x_3823_, 1);
v_fvarId_3826_ = lean_ctor_get(v_val_3820_, 1);
lean_inc(v_fvarId_3826_);
lean_dec(v_val_3820_);
v___y_3814_ = v_val_3825_;
v___y_3815_ = v___y_3822_;
v___y_3816_ = v_fvarId_3826_;
goto v___jp_3813_;
}
}
}
v___jp_3806_:
{
uint8_t v___x_3810_; 
v___x_3810_ = l_Lean_instBEqFVarId_beq(v___y_3808_, v___y_3809_);
lean_dec(v___y_3809_);
lean_dec(v___y_3808_);
if (v___x_3810_ == 0)
{
lean_object* v___x_3811_; 
lean_dec(v___y_3807_);
v___x_3811_ = lean_box(0);
return v___x_3811_;
}
else
{
lean_object* v___x_3812_; 
v___x_3812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3812_, 0, v___y_3807_);
return v___x_3812_;
}
}
v___jp_3813_:
{
lean_object* v_fvarId_3817_; 
v_fvarId_3817_ = lean_ctor_get(v___y_3814_, 1);
lean_inc(v_fvarId_3817_);
lean_dec_ref(v___y_3814_);
v___y_3807_ = v___y_3815_;
v___y_3808_ = v___y_3816_;
v___y_3809_ = v_fvarId_3817_;
goto v___jp_3806_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f___boxed(lean_object* v_lctx_3828_, lean_object* v_fvarId_3829_){
_start:
{
lean_object* v_res_3830_; 
v_res_3830_ = l_Lean_LocalContext_getRoundtrippingUserName_x3f(v_lctx_3828_, v_fvarId_3829_);
lean_dec(v_fvarId_3829_);
lean_dec_ref(v_lctx_3828_);
return v_res_3830_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(size_t v_sz_3831_, size_t v_i_3832_, lean_object* v_bs_3833_){
_start:
{
uint8_t v___x_3834_; 
v___x_3834_ = lean_usize_dec_lt(v_i_3832_, v_sz_3831_);
if (v___x_3834_ == 0)
{
return v_bs_3833_;
}
else
{
lean_object* v_v_3835_; lean_object* v_snd_3836_; lean_object* v___x_3837_; lean_object* v_bs_x27_3838_; size_t v___x_3839_; size_t v___x_3840_; lean_object* v___x_3841_; 
v_v_3835_ = lean_array_uget_borrowed(v_bs_3833_, v_i_3832_);
v_snd_3836_ = lean_ctor_get(v_v_3835_, 1);
lean_inc(v_snd_3836_);
v___x_3837_ = lean_unsigned_to_nat(0u);
v_bs_x27_3838_ = lean_array_uset(v_bs_3833_, v_i_3832_, v___x_3837_);
v___x_3839_ = ((size_t)1ULL);
v___x_3840_ = lean_usize_add(v_i_3832_, v___x_3839_);
v___x_3841_ = lean_array_uset(v_bs_x27_3838_, v_i_3832_, v_snd_3836_);
v_i_3832_ = v___x_3840_;
v_bs_3833_ = v___x_3841_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0___boxed(lean_object* v_sz_3843_, lean_object* v_i_3844_, lean_object* v_bs_3845_){
_start:
{
size_t v_sz_boxed_3846_; size_t v_i_boxed_3847_; lean_object* v_res_3848_; 
v_sz_boxed_3846_ = lean_unbox_usize(v_sz_3843_);
lean_dec(v_sz_3843_);
v_i_boxed_3847_ = lean_unbox_usize(v_i_3844_);
lean_dec(v_i_3844_);
v_res_3848_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(v_sz_boxed_3846_, v_i_boxed_3847_, v_bs_3845_);
return v_res_3848_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(lean_object* v_lctx_3849_, size_t v_sz_3850_, size_t v_i_3851_, lean_object* v_bs_3852_){
_start:
{
uint8_t v___x_3853_; 
v___x_3853_ = lean_usize_dec_lt(v_i_3851_, v_sz_3850_);
if (v___x_3853_ == 0)
{
return v_bs_3852_;
}
else
{
lean_object* v_fvarIdToDecl_3854_; lean_object* v_v_3855_; lean_object* v___x_3856_; lean_object* v_bs_x27_3857_; lean_object* v___y_3859_; lean_object* v___x_3864_; 
v_fvarIdToDecl_3854_ = lean_ctor_get(v_lctx_3849_, 0);
v_v_3855_ = lean_array_uget(v_bs_3852_, v_i_3851_);
v___x_3856_ = lean_unsigned_to_nat(0u);
v_bs_x27_3857_ = lean_array_uset(v_bs_3852_, v_i_3851_, v___x_3856_);
v___x_3864_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_3854_, v_v_3855_);
if (lean_obj_tag(v___x_3864_) == 0)
{
lean_object* v___x_3865_; 
v___x_3865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3865_, 0, v___x_3856_);
lean_ctor_set(v___x_3865_, 1, v_v_3855_);
v___y_3859_ = v___x_3865_;
goto v___jp_3858_;
}
else
{
lean_object* v_val_3866_; lean_object* v_index_3867_; lean_object* v___x_3868_; 
v_val_3866_ = lean_ctor_get(v___x_3864_, 0);
lean_inc(v_val_3866_);
lean_dec_ref_known(v___x_3864_, 1);
v_index_3867_ = lean_ctor_get(v_val_3866_, 0);
lean_inc(v_index_3867_);
lean_dec(v_val_3866_);
v___x_3868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3868_, 0, v_index_3867_);
lean_ctor_set(v___x_3868_, 1, v_v_3855_);
v___y_3859_ = v___x_3868_;
goto v___jp_3858_;
}
v___jp_3858_:
{
size_t v___x_3860_; size_t v___x_3861_; lean_object* v___x_3862_; 
v___x_3860_ = ((size_t)1ULL);
v___x_3861_ = lean_usize_add(v_i_3851_, v___x_3860_);
v___x_3862_ = lean_array_uset(v_bs_x27_3857_, v_i_3851_, v___y_3859_);
v_i_3851_ = v___x_3861_;
v_bs_3852_ = v___x_3862_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1___boxed(lean_object* v_lctx_3869_, lean_object* v_sz_3870_, lean_object* v_i_3871_, lean_object* v_bs_3872_){
_start:
{
size_t v_sz_boxed_3873_; size_t v_i_boxed_3874_; lean_object* v_res_3875_; 
v_sz_boxed_3873_ = lean_unbox_usize(v_sz_3870_);
lean_dec(v_sz_3870_);
v_i_boxed_3874_ = lean_unbox_usize(v_i_3871_);
lean_dec(v_i_3871_);
v_res_3875_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(v_lctx_3869_, v_sz_boxed_3873_, v_i_boxed_3874_, v_bs_3872_);
lean_dec_ref(v_lctx_3869_);
return v_res_3875_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(lean_object* v_hi_3876_, lean_object* v_pivot_3877_, lean_object* v_as_3878_, lean_object* v_i_3879_, lean_object* v_k_3880_){
_start:
{
uint8_t v___x_3881_; 
v___x_3881_ = lean_nat_dec_lt(v_k_3880_, v_hi_3876_);
if (v___x_3881_ == 0)
{
lean_object* v___x_3882_; lean_object* v___x_3883_; 
lean_dec(v_k_3880_);
v___x_3882_ = lean_array_fswap(v_as_3878_, v_i_3879_, v_hi_3876_);
v___x_3883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3883_, 0, v_i_3879_);
lean_ctor_set(v___x_3883_, 1, v___x_3882_);
return v___x_3883_;
}
else
{
lean_object* v___x_3884_; lean_object* v_fst_3885_; lean_object* v_fst_3886_; uint8_t v___x_3887_; 
v___x_3884_ = lean_array_fget_borrowed(v_as_3878_, v_k_3880_);
v_fst_3885_ = lean_ctor_get(v___x_3884_, 0);
v_fst_3886_ = lean_ctor_get(v_pivot_3877_, 0);
v___x_3887_ = lean_nat_dec_lt(v_fst_3885_, v_fst_3886_);
if (v___x_3887_ == 0)
{
lean_object* v___x_3888_; lean_object* v___x_3889_; 
v___x_3888_ = lean_unsigned_to_nat(1u);
v___x_3889_ = lean_nat_add(v_k_3880_, v___x_3888_);
lean_dec(v_k_3880_);
v_k_3880_ = v___x_3889_;
goto _start;
}
else
{
lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; 
v___x_3891_ = lean_array_fswap(v_as_3878_, v_i_3879_, v_k_3880_);
v___x_3892_ = lean_unsigned_to_nat(1u);
v___x_3893_ = lean_nat_add(v_i_3879_, v___x_3892_);
lean_dec(v_i_3879_);
v___x_3894_ = lean_nat_add(v_k_3880_, v___x_3892_);
lean_dec(v_k_3880_);
v_as_3878_ = v___x_3891_;
v_i_3879_ = v___x_3893_;
v_k_3880_ = v___x_3894_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg___boxed(lean_object* v_hi_3896_, lean_object* v_pivot_3897_, lean_object* v_as_3898_, lean_object* v_i_3899_, lean_object* v_k_3900_){
_start:
{
lean_object* v_res_3901_; 
v_res_3901_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(v_hi_3896_, v_pivot_3897_, v_as_3898_, v_i_3899_, v_k_3900_);
lean_dec_ref(v_pivot_3897_);
lean_dec(v_hi_3896_);
return v_res_3901_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(lean_object* v_h_3902_, lean_object* v_i_3903_){
_start:
{
lean_object* v_fst_3904_; lean_object* v_fst_3905_; uint8_t v___x_3906_; 
v_fst_3904_ = lean_ctor_get(v_h_3902_, 0);
v_fst_3905_ = lean_ctor_get(v_i_3903_, 0);
v___x_3906_ = lean_nat_dec_lt(v_fst_3904_, v_fst_3905_);
return v___x_3906_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0___boxed(lean_object* v_h_3907_, lean_object* v_i_3908_){
_start:
{
uint8_t v_res_3909_; lean_object* v_r_3910_; 
v_res_3909_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v_h_3907_, v_i_3908_);
lean_dec_ref(v_i_3908_);
lean_dec_ref(v_h_3907_);
v_r_3910_ = lean_box(v_res_3909_);
return v_r_3910_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(lean_object* v_n_3911_, lean_object* v_as_3912_, lean_object* v_lo_3913_, lean_object* v_hi_3914_){
_start:
{
lean_object* v___y_3916_; uint8_t v___x_3926_; 
v___x_3926_ = lean_nat_dec_lt(v_lo_3913_, v_hi_3914_);
if (v___x_3926_ == 0)
{
lean_dec(v_lo_3913_);
return v_as_3912_;
}
else
{
lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v_mid_3929_; lean_object* v___y_3931_; lean_object* v___y_3937_; lean_object* v___x_3942_; lean_object* v___x_3943_; uint8_t v___x_3944_; 
v___x_3927_ = lean_nat_add(v_lo_3913_, v_hi_3914_);
v___x_3928_ = lean_unsigned_to_nat(1u);
v_mid_3929_ = lean_nat_shiftr(v___x_3927_, v___x_3928_);
lean_dec(v___x_3927_);
v___x_3942_ = lean_array_fget_borrowed(v_as_3912_, v_mid_3929_);
v___x_3943_ = lean_array_fget_borrowed(v_as_3912_, v_lo_3913_);
v___x_3944_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v___x_3942_, v___x_3943_);
if (v___x_3944_ == 0)
{
v___y_3937_ = v_as_3912_;
goto v___jp_3936_;
}
else
{
lean_object* v___x_3945_; 
v___x_3945_ = lean_array_fswap(v_as_3912_, v_lo_3913_, v_mid_3929_);
v___y_3937_ = v___x_3945_;
goto v___jp_3936_;
}
v___jp_3930_:
{
lean_object* v___x_3932_; lean_object* v___x_3933_; uint8_t v___x_3934_; 
v___x_3932_ = lean_array_fget_borrowed(v___y_3931_, v_mid_3929_);
v___x_3933_ = lean_array_fget_borrowed(v___y_3931_, v_hi_3914_);
v___x_3934_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v___x_3932_, v___x_3933_);
if (v___x_3934_ == 0)
{
lean_dec(v_mid_3929_);
v___y_3916_ = v___y_3931_;
goto v___jp_3915_;
}
else
{
lean_object* v___x_3935_; 
v___x_3935_ = lean_array_fswap(v___y_3931_, v_mid_3929_, v_hi_3914_);
lean_dec(v_mid_3929_);
v___y_3916_ = v___x_3935_;
goto v___jp_3915_;
}
}
v___jp_3936_:
{
lean_object* v___x_3938_; lean_object* v___x_3939_; uint8_t v___x_3940_; 
v___x_3938_ = lean_array_fget_borrowed(v___y_3937_, v_hi_3914_);
v___x_3939_ = lean_array_fget_borrowed(v___y_3937_, v_lo_3913_);
v___x_3940_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v___x_3938_, v___x_3939_);
if (v___x_3940_ == 0)
{
v___y_3931_ = v___y_3937_;
goto v___jp_3930_;
}
else
{
lean_object* v___x_3941_; 
v___x_3941_ = lean_array_fswap(v___y_3937_, v_lo_3913_, v_hi_3914_);
v___y_3931_ = v___x_3941_;
goto v___jp_3930_;
}
}
}
v___jp_3915_:
{
lean_object* v_pivot_3917_; lean_object* v___x_3918_; lean_object* v_fst_3919_; lean_object* v_snd_3920_; uint8_t v___x_3921_; 
v_pivot_3917_ = lean_array_fget(v___y_3916_, v_hi_3914_);
lean_inc_n(v_lo_3913_, 2);
v___x_3918_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(v_hi_3914_, v_pivot_3917_, v___y_3916_, v_lo_3913_, v_lo_3913_);
lean_dec(v_pivot_3917_);
v_fst_3919_ = lean_ctor_get(v___x_3918_, 0);
lean_inc(v_fst_3919_);
v_snd_3920_ = lean_ctor_get(v___x_3918_, 1);
lean_inc(v_snd_3920_);
lean_dec_ref(v___x_3918_);
v___x_3921_ = lean_nat_dec_le(v_hi_3914_, v_fst_3919_);
if (v___x_3921_ == 0)
{
lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; 
v___x_3922_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_n_3911_, v_snd_3920_, v_lo_3913_, v_fst_3919_);
v___x_3923_ = lean_unsigned_to_nat(1u);
v___x_3924_ = lean_nat_add(v_fst_3919_, v___x_3923_);
lean_dec(v_fst_3919_);
v_as_3912_ = v___x_3922_;
v_lo_3913_ = v___x_3924_;
goto _start;
}
else
{
lean_dec(v_fst_3919_);
lean_dec(v_lo_3913_);
return v_snd_3920_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___boxed(lean_object* v_n_3946_, lean_object* v_as_3947_, lean_object* v_lo_3948_, lean_object* v_hi_3949_){
_start:
{
lean_object* v_res_3950_; 
v_res_3950_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_n_3946_, v_as_3947_, v_lo_3948_, v_hi_3949_);
lean_dec(v_hi_3949_);
lean_dec(v_n_3946_);
return v_res_3950_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder(lean_object* v_lctx_3951_, lean_object* v_hyps_3952_){
_start:
{
lean_object* v___y_3954_; size_t v_sz_3958_; size_t v___x_3959_; lean_object* v_hyps_3960_; lean_object* v___x_3961_; lean_object* v___y_3963_; lean_object* v___y_3964_; lean_object* v___x_3966_; uint8_t v___x_3967_; 
v_sz_3958_ = lean_array_size(v_hyps_3952_);
v___x_3959_ = ((size_t)0ULL);
v_hyps_3960_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(v_lctx_3951_, v_sz_3958_, v___x_3959_, v_hyps_3952_);
v___x_3961_ = lean_array_get_size(v_hyps_3960_);
v___x_3966_ = lean_unsigned_to_nat(0u);
v___x_3967_ = lean_nat_dec_eq(v___x_3961_, v___x_3966_);
if (v___x_3967_ == 0)
{
lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___y_3971_; uint8_t v___x_3973_; 
v___x_3968_ = lean_unsigned_to_nat(1u);
v___x_3969_ = lean_nat_sub(v___x_3961_, v___x_3968_);
v___x_3973_ = lean_nat_dec_le(v___x_3966_, v___x_3969_);
if (v___x_3973_ == 0)
{
lean_inc(v___x_3969_);
v___y_3971_ = v___x_3969_;
goto v___jp_3970_;
}
else
{
v___y_3971_ = v___x_3966_;
goto v___jp_3970_;
}
v___jp_3970_:
{
uint8_t v___x_3972_; 
v___x_3972_ = lean_nat_dec_le(v___y_3971_, v___x_3969_);
if (v___x_3972_ == 0)
{
lean_dec(v___x_3969_);
lean_inc(v___y_3971_);
v___y_3963_ = v___y_3971_;
v___y_3964_ = v___y_3971_;
goto v___jp_3962_;
}
else
{
v___y_3963_ = v___y_3971_;
v___y_3964_ = v___x_3969_;
goto v___jp_3962_;
}
}
}
else
{
v___y_3954_ = v_hyps_3960_;
goto v___jp_3953_;
}
v___jp_3953_:
{
size_t v_sz_3955_; size_t v___x_3956_; lean_object* v___x_3957_; 
v_sz_3955_ = lean_array_size(v___y_3954_);
v___x_3956_ = ((size_t)0ULL);
v___x_3957_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(v_sz_3955_, v___x_3956_, v___y_3954_);
return v___x_3957_;
}
v___jp_3962_:
{
lean_object* v___x_3965_; 
v___x_3965_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v___x_3961_, v_hyps_3960_, v___y_3963_, v___y_3964_);
lean_dec(v___y_3964_);
v___y_3954_ = v___x_3965_;
goto v___jp_3953_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___boxed(lean_object* v_lctx_3974_, lean_object* v_hyps_3975_){
_start:
{
lean_object* v_res_3976_; 
v_res_3976_ = l_Lean_LocalContext_sortFVarsByContextOrder(v_lctx_3974_, v_hyps_3975_);
lean_dec_ref(v_lctx_3974_);
return v_res_3976_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(lean_object* v_n_3977_, lean_object* v_as_3978_, lean_object* v_lo_3979_, lean_object* v_hi_3980_, lean_object* v_w_3981_, lean_object* v_hlo_3982_, lean_object* v_hhi_3983_){
_start:
{
lean_object* v___x_3984_; 
v___x_3984_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_n_3977_, v_as_3978_, v_lo_3979_, v_hi_3980_);
return v___x_3984_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___boxed(lean_object* v_n_3985_, lean_object* v_as_3986_, lean_object* v_lo_3987_, lean_object* v_hi_3988_, lean_object* v_w_3989_, lean_object* v_hlo_3990_, lean_object* v_hhi_3991_){
_start:
{
lean_object* v_res_3992_; 
v_res_3992_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(v_n_3985_, v_as_3986_, v_lo_3987_, v_hi_3988_, v_w_3989_, v_hlo_3990_, v_hhi_3991_);
lean_dec(v_hi_3988_);
lean_dec(v_n_3985_);
return v_res_3992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2(lean_object* v_n_3993_, lean_object* v_lo_3994_, lean_object* v_hi_3995_, lean_object* v_hhi_3996_, lean_object* v_pivot_3997_, lean_object* v_as_3998_, lean_object* v_i_3999_, lean_object* v_k_4000_, lean_object* v_ilo_4001_, lean_object* v_ik_4002_, lean_object* v_w_4003_){
_start:
{
lean_object* v___x_4004_; 
v___x_4004_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(v_hi_3995_, v_pivot_3997_, v_as_3998_, v_i_3999_, v_k_4000_);
return v___x_4004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___boxed(lean_object* v_n_4005_, lean_object* v_lo_4006_, lean_object* v_hi_4007_, lean_object* v_hhi_4008_, lean_object* v_pivot_4009_, lean_object* v_as_4010_, lean_object* v_i_4011_, lean_object* v_k_4012_, lean_object* v_ilo_4013_, lean_object* v_ik_4014_, lean_object* v_w_4015_){
_start:
{
lean_object* v_res_4016_; 
v_res_4016_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2(v_n_4005_, v_lo_4006_, v_hi_4007_, v_hhi_4008_, v_pivot_4009_, v_as_4010_, v_i_4011_, v_k_4012_, v_ilo_4013_, v_ik_4014_, v_w_4015_);
lean_dec_ref(v_pivot_4009_);
lean_dec(v_hi_4007_);
lean_dec(v_lo_4006_);
lean_dec(v_n_4005_);
return v_res_4016_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(lean_object* v_a_4017_, lean_object* v_x_4018_){
_start:
{
if (lean_obj_tag(v_x_4018_) == 0)
{
uint8_t v___x_4019_; 
v___x_4019_ = 0;
return v___x_4019_;
}
else
{
lean_object* v_key_4020_; lean_object* v_tail_4021_; uint8_t v___x_4022_; 
v_key_4020_ = lean_ctor_get(v_x_4018_, 0);
v_tail_4021_ = lean_ctor_get(v_x_4018_, 2);
v___x_4022_ = lean_name_eq(v_key_4020_, v_a_4017_);
if (v___x_4022_ == 0)
{
v_x_4018_ = v_tail_4021_;
goto _start;
}
else
{
return v___x_4022_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg___boxed(lean_object* v_a_4024_, lean_object* v_x_4025_){
_start:
{
uint8_t v_res_4026_; lean_object* v_r_4027_; 
v_res_4026_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4024_, v_x_4025_);
lean_dec(v_x_4025_);
lean_dec(v_a_4024_);
v_r_4027_ = lean_box(v_res_4026_);
return v_r_4027_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(lean_object* v_a_4028_, lean_object* v_x_4029_){
_start:
{
if (lean_obj_tag(v_x_4029_) == 0)
{
return v_x_4029_;
}
else
{
lean_object* v_key_4030_; lean_object* v_value_4031_; lean_object* v_tail_4032_; lean_object* v___x_4034_; uint8_t v_isShared_4035_; uint8_t v_isSharedCheck_4041_; 
v_key_4030_ = lean_ctor_get(v_x_4029_, 0);
v_value_4031_ = lean_ctor_get(v_x_4029_, 1);
v_tail_4032_ = lean_ctor_get(v_x_4029_, 2);
v_isSharedCheck_4041_ = !lean_is_exclusive(v_x_4029_);
if (v_isSharedCheck_4041_ == 0)
{
v___x_4034_ = v_x_4029_;
v_isShared_4035_ = v_isSharedCheck_4041_;
goto v_resetjp_4033_;
}
else
{
lean_inc(v_tail_4032_);
lean_inc(v_value_4031_);
lean_inc(v_key_4030_);
lean_dec(v_x_4029_);
v___x_4034_ = lean_box(0);
v_isShared_4035_ = v_isSharedCheck_4041_;
goto v_resetjp_4033_;
}
v_resetjp_4033_:
{
uint8_t v___x_4036_; 
v___x_4036_ = lean_name_eq(v_key_4030_, v_a_4028_);
if (v___x_4036_ == 0)
{
lean_object* v___x_4037_; lean_object* v___x_4039_; 
v___x_4037_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4028_, v_tail_4032_);
if (v_isShared_4035_ == 0)
{
lean_ctor_set(v___x_4034_, 2, v___x_4037_);
v___x_4039_ = v___x_4034_;
goto v_reusejp_4038_;
}
else
{
lean_object* v_reuseFailAlloc_4040_; 
v_reuseFailAlloc_4040_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4040_, 0, v_key_4030_);
lean_ctor_set(v_reuseFailAlloc_4040_, 1, v_value_4031_);
lean_ctor_set(v_reuseFailAlloc_4040_, 2, v___x_4037_);
v___x_4039_ = v_reuseFailAlloc_4040_;
goto v_reusejp_4038_;
}
v_reusejp_4038_:
{
return v___x_4039_;
}
}
else
{
lean_del_object(v___x_4034_);
lean_dec(v_value_4031_);
lean_dec(v_key_4030_);
return v_tail_4032_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg___boxed(lean_object* v_a_4042_, lean_object* v_x_4043_){
_start:
{
lean_object* v_res_4044_; 
v_res_4044_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4042_, v_x_4043_);
lean_dec(v_a_4042_);
return v_res_4044_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(lean_object* v_m_4045_, lean_object* v_a_4046_){
_start:
{
lean_object* v_size_4047_; lean_object* v_buckets_4048_; lean_object* v___x_4049_; uint64_t v___y_4051_; 
v_size_4047_ = lean_ctor_get(v_m_4045_, 0);
v_buckets_4048_ = lean_ctor_get(v_m_4045_, 1);
v___x_4049_ = lean_array_get_size(v_buckets_4048_);
if (lean_obj_tag(v_a_4046_) == 0)
{
uint64_t v___x_4080_; 
v___x_4080_ = 1723ULL;
v___y_4051_ = v___x_4080_;
goto v___jp_4050_;
}
else
{
uint64_t v_hash_4081_; 
v_hash_4081_ = lean_ctor_get_uint64(v_a_4046_, sizeof(void*)*2);
v___y_4051_ = v_hash_4081_;
goto v___jp_4050_;
}
v___jp_4050_:
{
uint64_t v___x_4052_; uint64_t v___x_4053_; uint64_t v_fold_4054_; uint64_t v___x_4055_; uint64_t v___x_4056_; uint64_t v___x_4057_; size_t v___x_4058_; size_t v___x_4059_; size_t v___x_4060_; size_t v___x_4061_; size_t v___x_4062_; lean_object* v_bkt_4063_; uint8_t v___x_4064_; 
v___x_4052_ = 32ULL;
v___x_4053_ = lean_uint64_shift_right(v___y_4051_, v___x_4052_);
v_fold_4054_ = lean_uint64_xor(v___y_4051_, v___x_4053_);
v___x_4055_ = 16ULL;
v___x_4056_ = lean_uint64_shift_right(v_fold_4054_, v___x_4055_);
v___x_4057_ = lean_uint64_xor(v_fold_4054_, v___x_4056_);
v___x_4058_ = lean_uint64_to_usize(v___x_4057_);
v___x_4059_ = lean_usize_of_nat(v___x_4049_);
v___x_4060_ = ((size_t)1ULL);
v___x_4061_ = lean_usize_sub(v___x_4059_, v___x_4060_);
v___x_4062_ = lean_usize_land(v___x_4058_, v___x_4061_);
v_bkt_4063_ = lean_array_uget_borrowed(v_buckets_4048_, v___x_4062_);
v___x_4064_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4046_, v_bkt_4063_);
if (v___x_4064_ == 0)
{
return v_m_4045_;
}
else
{
lean_object* v___x_4066_; uint8_t v_isShared_4067_; uint8_t v_isSharedCheck_4077_; 
lean_inc(v_bkt_4063_);
lean_inc_ref(v_buckets_4048_);
lean_inc(v_size_4047_);
v_isSharedCheck_4077_ = !lean_is_exclusive(v_m_4045_);
if (v_isSharedCheck_4077_ == 0)
{
lean_object* v_unused_4078_; lean_object* v_unused_4079_; 
v_unused_4078_ = lean_ctor_get(v_m_4045_, 1);
lean_dec(v_unused_4078_);
v_unused_4079_ = lean_ctor_get(v_m_4045_, 0);
lean_dec(v_unused_4079_);
v___x_4066_ = v_m_4045_;
v_isShared_4067_ = v_isSharedCheck_4077_;
goto v_resetjp_4065_;
}
else
{
lean_dec(v_m_4045_);
v___x_4066_ = lean_box(0);
v_isShared_4067_ = v_isSharedCheck_4077_;
goto v_resetjp_4065_;
}
v_resetjp_4065_:
{
lean_object* v___x_4068_; lean_object* v_buckets_x27_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; lean_object* v___x_4075_; 
v___x_4068_ = lean_box(0);
v_buckets_x27_4069_ = lean_array_uset(v_buckets_4048_, v___x_4062_, v___x_4068_);
v___x_4070_ = lean_unsigned_to_nat(1u);
v___x_4071_ = lean_nat_sub(v_size_4047_, v___x_4070_);
lean_dec(v_size_4047_);
v___x_4072_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4046_, v_bkt_4063_);
v___x_4073_ = lean_array_uset(v_buckets_x27_4069_, v___x_4062_, v___x_4072_);
if (v_isShared_4067_ == 0)
{
lean_ctor_set(v___x_4066_, 1, v___x_4073_);
lean_ctor_set(v___x_4066_, 0, v___x_4071_);
v___x_4075_ = v___x_4066_;
goto v_reusejp_4074_;
}
else
{
lean_object* v_reuseFailAlloc_4076_; 
v_reuseFailAlloc_4076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4076_, 0, v___x_4071_);
lean_ctor_set(v_reuseFailAlloc_4076_, 1, v___x_4073_);
v___x_4075_ = v_reuseFailAlloc_4076_;
goto v_reusejp_4074_;
}
v_reusejp_4074_:
{
return v___x_4075_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg___boxed(lean_object* v_m_4082_, lean_object* v_a_4083_){
_start:
{
lean_object* v_res_4084_; 
v_res_4084_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_m_4082_, v_a_4083_);
lean_dec(v_a_4083_);
return v_res_4084_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(lean_object* v_m_4085_, lean_object* v_a_4086_){
_start:
{
lean_object* v_buckets_4087_; lean_object* v___x_4088_; uint64_t v___y_4090_; 
v_buckets_4087_ = lean_ctor_get(v_m_4085_, 1);
v___x_4088_ = lean_array_get_size(v_buckets_4087_);
if (lean_obj_tag(v_a_4086_) == 0)
{
uint64_t v___x_4104_; 
v___x_4104_ = 1723ULL;
v___y_4090_ = v___x_4104_;
goto v___jp_4089_;
}
else
{
uint64_t v_hash_4105_; 
v_hash_4105_ = lean_ctor_get_uint64(v_a_4086_, sizeof(void*)*2);
v___y_4090_ = v_hash_4105_;
goto v___jp_4089_;
}
v___jp_4089_:
{
uint64_t v___x_4091_; uint64_t v___x_4092_; uint64_t v_fold_4093_; uint64_t v___x_4094_; uint64_t v___x_4095_; uint64_t v___x_4096_; size_t v___x_4097_; size_t v___x_4098_; size_t v___x_4099_; size_t v___x_4100_; size_t v___x_4101_; lean_object* v___x_4102_; uint8_t v___x_4103_; 
v___x_4091_ = 32ULL;
v___x_4092_ = lean_uint64_shift_right(v___y_4090_, v___x_4091_);
v_fold_4093_ = lean_uint64_xor(v___y_4090_, v___x_4092_);
v___x_4094_ = 16ULL;
v___x_4095_ = lean_uint64_shift_right(v_fold_4093_, v___x_4094_);
v___x_4096_ = lean_uint64_xor(v_fold_4093_, v___x_4095_);
v___x_4097_ = lean_uint64_to_usize(v___x_4096_);
v___x_4098_ = lean_usize_of_nat(v___x_4088_);
v___x_4099_ = ((size_t)1ULL);
v___x_4100_ = lean_usize_sub(v___x_4098_, v___x_4099_);
v___x_4101_ = lean_usize_land(v___x_4097_, v___x_4100_);
v___x_4102_ = lean_array_uget_borrowed(v_buckets_4087_, v___x_4101_);
v___x_4103_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4086_, v___x_4102_);
return v___x_4103_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg___boxed(lean_object* v_m_4106_, lean_object* v_a_4107_){
_start:
{
uint8_t v_res_4108_; lean_object* v_r_4109_; 
v_res_4108_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_m_4106_, v_a_4107_);
lean_dec(v_a_4107_);
lean_dec_ref(v_m_4106_);
v_r_4109_ = lean_box(v_res_4108_);
return v_r_4109_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(lean_object* v_start_4110_, lean_object* v_as_4111_, size_t v_i_4112_, size_t v_stop_4113_, lean_object* v_b_4114_){
_start:
{
uint8_t v___x_4115_; 
v___x_4115_ = lean_usize_dec_eq(v_i_4112_, v_stop_4113_);
if (v___x_4115_ == 0)
{
size_t v___x_4116_; size_t v___x_4117_; lean_object* v___x_4118_; 
v___x_4116_ = ((size_t)1ULL);
v___x_4117_ = lean_usize_sub(v_i_4112_, v___x_4116_);
v___x_4118_ = lean_array_uget(v_as_4111_, v___x_4117_);
if (lean_obj_tag(v___x_4118_) == 0)
{
v_i_4112_ = v___x_4117_;
goto _start;
}
else
{
lean_object* v_val_4120_; lean_object* v___x_4122_; uint8_t v_isShared_4123_; uint8_t v_isSharedCheck_4154_; 
v_val_4120_ = lean_ctor_get(v___x_4118_, 0);
v_isSharedCheck_4154_ = !lean_is_exclusive(v___x_4118_);
if (v_isSharedCheck_4154_ == 0)
{
v___x_4122_ = v___x_4118_;
v_isShared_4123_ = v_isSharedCheck_4154_;
goto v_resetjp_4121_;
}
else
{
lean_inc(v_val_4120_);
lean_dec(v___x_4118_);
v___x_4122_ = lean_box(0);
v_isShared_4123_ = v_isSharedCheck_4154_;
goto v_resetjp_4121_;
}
v_resetjp_4121_:
{
lean_object* v_fst_4124_; lean_object* v_snd_4125_; lean_object* v___y_4127_; lean_object* v___y_4143_; lean_object* v_size_4149_; lean_object* v___x_4150_; uint8_t v___x_4151_; 
v_fst_4124_ = lean_ctor_get(v_b_4114_, 0);
v_snd_4125_ = lean_ctor_get(v_b_4114_, 1);
v_size_4149_ = lean_ctor_get(v_fst_4124_, 0);
v___x_4150_ = lean_unsigned_to_nat(0u);
v___x_4151_ = lean_nat_dec_eq(v_size_4149_, v___x_4150_);
if (v___x_4151_ == 0)
{
lean_object* v_index_4152_; 
v_index_4152_ = lean_ctor_get(v_val_4120_, 0);
lean_inc(v_index_4152_);
v___y_4143_ = v_index_4152_;
goto v___jp_4142_;
}
else
{
lean_object* v___x_4153_; 
lean_inc(v_snd_4125_);
lean_del_object(v___x_4122_);
lean_dec(v_val_4120_);
lean_dec_ref(v_b_4114_);
v___x_4153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4153_, 0, v_snd_4125_);
return v___x_4153_;
}
v___jp_4126_:
{
uint8_t v___x_4128_; 
v___x_4128_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_fst_4124_, v___y_4127_);
if (v___x_4128_ == 0)
{
lean_dec(v___y_4127_);
lean_dec(v_val_4120_);
v_i_4112_ = v___x_4117_;
goto _start;
}
else
{
lean_object* v___x_4131_; uint8_t v_isShared_4132_; uint8_t v_isSharedCheck_4139_; 
lean_inc(v_snd_4125_);
lean_inc(v_fst_4124_);
v_isSharedCheck_4139_ = !lean_is_exclusive(v_b_4114_);
if (v_isSharedCheck_4139_ == 0)
{
lean_object* v_unused_4140_; lean_object* v_unused_4141_; 
v_unused_4140_ = lean_ctor_get(v_b_4114_, 1);
lean_dec(v_unused_4140_);
v_unused_4141_ = lean_ctor_get(v_b_4114_, 0);
lean_dec(v_unused_4141_);
v___x_4131_ = v_b_4114_;
v_isShared_4132_ = v_isSharedCheck_4139_;
goto v_resetjp_4130_;
}
else
{
lean_dec(v_b_4114_);
v___x_4131_ = lean_box(0);
v_isShared_4132_ = v_isSharedCheck_4139_;
goto v_resetjp_4130_;
}
v_resetjp_4130_:
{
lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4136_; 
v___x_4133_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_fst_4124_, v___y_4127_);
lean_dec(v___y_4127_);
v___x_4134_ = lean_array_push(v_snd_4125_, v_val_4120_);
if (v_isShared_4132_ == 0)
{
lean_ctor_set(v___x_4131_, 1, v___x_4134_);
lean_ctor_set(v___x_4131_, 0, v___x_4133_);
v___x_4136_ = v___x_4131_;
goto v_reusejp_4135_;
}
else
{
lean_object* v_reuseFailAlloc_4138_; 
v_reuseFailAlloc_4138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4138_, 0, v___x_4133_);
lean_ctor_set(v_reuseFailAlloc_4138_, 1, v___x_4134_);
v___x_4136_ = v_reuseFailAlloc_4138_;
goto v_reusejp_4135_;
}
v_reusejp_4135_:
{
v_i_4112_ = v___x_4117_;
v_b_4114_ = v___x_4136_;
goto _start;
}
}
}
}
v___jp_4142_:
{
uint8_t v___x_4144_; 
v___x_4144_ = lean_nat_dec_lt(v___y_4143_, v_start_4110_);
lean_dec(v___y_4143_);
if (v___x_4144_ == 0)
{
lean_object* v_userName_4145_; 
lean_del_object(v___x_4122_);
v_userName_4145_ = lean_ctor_get(v_val_4120_, 2);
lean_inc(v_userName_4145_);
v___y_4127_ = v_userName_4145_;
goto v___jp_4126_;
}
else
{
lean_object* v___x_4147_; 
lean_inc(v_snd_4125_);
lean_dec(v_val_4120_);
lean_dec_ref(v_b_4114_);
if (v_isShared_4123_ == 0)
{
lean_ctor_set_tag(v___x_4122_, 0);
lean_ctor_set(v___x_4122_, 0, v_snd_4125_);
v___x_4147_ = v___x_4122_;
goto v_reusejp_4146_;
}
else
{
lean_object* v_reuseFailAlloc_4148_; 
v_reuseFailAlloc_4148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4148_, 0, v_snd_4125_);
v___x_4147_ = v_reuseFailAlloc_4148_;
goto v_reusejp_4146_;
}
v_reusejp_4146_:
{
return v___x_4147_;
}
}
}
}
}
}
else
{
lean_object* v___x_4155_; 
v___x_4155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4155_, 0, v_b_4114_);
return v___x_4155_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_start_4156_, lean_object* v_as_4157_, lean_object* v_i_4158_, lean_object* v_stop_4159_, lean_object* v_b_4160_){
_start:
{
size_t v_i_boxed_4161_; size_t v_stop_boxed_4162_; lean_object* v_res_4163_; 
v_i_boxed_4161_ = lean_unbox_usize(v_i_4158_);
lean_dec(v_i_4158_);
v_stop_boxed_4162_ = lean_unbox_usize(v_stop_4159_);
lean_dec(v_stop_4159_);
v_res_4163_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4156_, v_as_4157_, v_i_boxed_4161_, v_stop_boxed_4162_, v_b_4160_);
lean_dec_ref(v_as_4157_);
lean_dec(v_start_4156_);
return v_res_4163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(lean_object* v_start_4164_, lean_object* v_x_4165_, lean_object* v_x_4166_){
_start:
{
if (lean_obj_tag(v_x_4165_) == 0)
{
lean_object* v_cs_4167_; lean_object* v___x_4169_; uint8_t v_isShared_4170_; uint8_t v_isSharedCheck_4180_; 
v_cs_4167_ = lean_ctor_get(v_x_4165_, 0);
v_isSharedCheck_4180_ = !lean_is_exclusive(v_x_4165_);
if (v_isSharedCheck_4180_ == 0)
{
v___x_4169_ = v_x_4165_;
v_isShared_4170_ = v_isSharedCheck_4180_;
goto v_resetjp_4168_;
}
else
{
lean_inc(v_cs_4167_);
lean_dec(v_x_4165_);
v___x_4169_ = lean_box(0);
v_isShared_4170_ = v_isSharedCheck_4180_;
goto v_resetjp_4168_;
}
v_resetjp_4168_:
{
lean_object* v___x_4171_; lean_object* v___x_4172_; uint8_t v___x_4173_; 
v___x_4171_ = lean_array_get_size(v_cs_4167_);
v___x_4172_ = lean_unsigned_to_nat(0u);
v___x_4173_ = lean_nat_dec_lt(v___x_4172_, v___x_4171_);
if (v___x_4173_ == 0)
{
lean_object* v___x_4175_; 
lean_dec_ref(v_cs_4167_);
if (v_isShared_4170_ == 0)
{
lean_ctor_set_tag(v___x_4169_, 1);
lean_ctor_set(v___x_4169_, 0, v_x_4166_);
v___x_4175_ = v___x_4169_;
goto v_reusejp_4174_;
}
else
{
lean_object* v_reuseFailAlloc_4176_; 
v_reuseFailAlloc_4176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4176_, 0, v_x_4166_);
v___x_4175_ = v_reuseFailAlloc_4176_;
goto v_reusejp_4174_;
}
v_reusejp_4174_:
{
return v___x_4175_;
}
}
else
{
size_t v___x_4177_; size_t v___x_4178_; lean_object* v___x_4179_; 
lean_del_object(v___x_4169_);
v___x_4177_ = lean_usize_of_nat(v___x_4171_);
v___x_4178_ = ((size_t)0ULL);
v___x_4179_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4164_, v_cs_4167_, v___x_4177_, v___x_4178_, v_x_4166_);
lean_dec_ref(v_cs_4167_);
return v___x_4179_;
}
}
}
else
{
lean_object* v_vs_4181_; lean_object* v___x_4183_; uint8_t v_isShared_4184_; uint8_t v_isSharedCheck_4194_; 
v_vs_4181_ = lean_ctor_get(v_x_4165_, 0);
v_isSharedCheck_4194_ = !lean_is_exclusive(v_x_4165_);
if (v_isSharedCheck_4194_ == 0)
{
v___x_4183_ = v_x_4165_;
v_isShared_4184_ = v_isSharedCheck_4194_;
goto v_resetjp_4182_;
}
else
{
lean_inc(v_vs_4181_);
lean_dec(v_x_4165_);
v___x_4183_ = lean_box(0);
v_isShared_4184_ = v_isSharedCheck_4194_;
goto v_resetjp_4182_;
}
v_resetjp_4182_:
{
lean_object* v___x_4185_; lean_object* v___x_4186_; uint8_t v___x_4187_; 
v___x_4185_ = lean_array_get_size(v_vs_4181_);
v___x_4186_ = lean_unsigned_to_nat(0u);
v___x_4187_ = lean_nat_dec_lt(v___x_4186_, v___x_4185_);
if (v___x_4187_ == 0)
{
lean_object* v___x_4189_; 
lean_dec_ref(v_vs_4181_);
if (v_isShared_4184_ == 0)
{
lean_ctor_set(v___x_4183_, 0, v_x_4166_);
v___x_4189_ = v___x_4183_;
goto v_reusejp_4188_;
}
else
{
lean_object* v_reuseFailAlloc_4190_; 
v_reuseFailAlloc_4190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4190_, 0, v_x_4166_);
v___x_4189_ = v_reuseFailAlloc_4190_;
goto v_reusejp_4188_;
}
v_reusejp_4188_:
{
return v___x_4189_;
}
}
else
{
size_t v___x_4191_; size_t v___x_4192_; lean_object* v___x_4193_; 
lean_del_object(v___x_4183_);
v___x_4191_ = lean_usize_of_nat(v___x_4185_);
v___x_4192_ = ((size_t)0ULL);
v___x_4193_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4164_, v_vs_4181_, v___x_4191_, v___x_4192_, v_x_4166_);
lean_dec_ref(v_vs_4181_);
return v___x_4193_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_start_4195_, lean_object* v_as_4196_, size_t v_i_4197_, size_t v_stop_4198_, lean_object* v_b_4199_){
_start:
{
uint8_t v___x_4200_; 
v___x_4200_ = lean_usize_dec_eq(v_i_4197_, v_stop_4198_);
if (v___x_4200_ == 0)
{
size_t v___x_4201_; size_t v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; 
v___x_4201_ = ((size_t)1ULL);
v___x_4202_ = lean_usize_sub(v_i_4197_, v___x_4201_);
v___x_4203_ = lean_array_uget_borrowed(v_as_4196_, v___x_4202_);
lean_inc(v___x_4203_);
v___x_4204_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4195_, v___x_4203_, v_b_4199_);
if (lean_obj_tag(v___x_4204_) == 0)
{
return v___x_4204_;
}
else
{
lean_object* v_a_4205_; 
v_a_4205_ = lean_ctor_get(v___x_4204_, 0);
lean_inc(v_a_4205_);
lean_dec_ref_known(v___x_4204_, 1);
v_i_4197_ = v___x_4202_;
v_b_4199_ = v_a_4205_;
goto _start;
}
}
else
{
lean_object* v___x_4207_; 
v___x_4207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4207_, 0, v_b_4199_);
return v___x_4207_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_start_4208_, lean_object* v_as_4209_, lean_object* v_i_4210_, lean_object* v_stop_4211_, lean_object* v_b_4212_){
_start:
{
size_t v_i_boxed_4213_; size_t v_stop_boxed_4214_; lean_object* v_res_4215_; 
v_i_boxed_4213_ = lean_unbox_usize(v_i_4210_);
lean_dec(v_i_4210_);
v_stop_boxed_4214_ = lean_unbox_usize(v_stop_4211_);
lean_dec(v_stop_4211_);
v_res_4215_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4208_, v_as_4209_, v_i_boxed_4213_, v_stop_boxed_4214_, v_b_4212_);
lean_dec_ref(v_as_4209_);
lean_dec(v_start_4208_);
return v_res_4215_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg___boxed(lean_object* v_start_4216_, lean_object* v_x_4217_, lean_object* v_x_4218_){
_start:
{
lean_object* v_res_4219_; 
v_res_4219_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4216_, v_x_4217_, v_x_4218_);
lean_dec(v_start_4216_);
return v_res_4219_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(lean_object* v_start_4220_, lean_object* v_t_4221_, lean_object* v_init_4222_){
_start:
{
lean_object* v_root_4223_; lean_object* v_tail_4224_; lean_object* v___x_4225_; lean_object* v___x_4226_; uint8_t v___x_4227_; 
v_root_4223_ = lean_ctor_get(v_t_4221_, 0);
lean_inc_ref(v_root_4223_);
v_tail_4224_ = lean_ctor_get(v_t_4221_, 1);
lean_inc_ref(v_tail_4224_);
lean_dec_ref(v_t_4221_);
v___x_4225_ = lean_array_get_size(v_tail_4224_);
v___x_4226_ = lean_unsigned_to_nat(0u);
v___x_4227_ = lean_nat_dec_lt(v___x_4226_, v___x_4225_);
if (v___x_4227_ == 0)
{
lean_object* v___x_4228_; 
lean_dec_ref(v_tail_4224_);
v___x_4228_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4220_, v_root_4223_, v_init_4222_);
return v___x_4228_;
}
else
{
size_t v___x_4229_; size_t v___x_4230_; lean_object* v___x_4231_; 
v___x_4229_ = lean_usize_of_nat(v___x_4225_);
v___x_4230_ = ((size_t)0ULL);
v___x_4231_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4220_, v_tail_4224_, v___x_4229_, v___x_4230_, v_init_4222_);
lean_dec_ref(v_tail_4224_);
if (lean_obj_tag(v___x_4231_) == 0)
{
lean_dec_ref(v_root_4223_);
return v___x_4231_;
}
else
{
lean_object* v_a_4232_; lean_object* v___x_4233_; 
v_a_4232_ = lean_ctor_get(v___x_4231_, 0);
lean_inc(v_a_4232_);
lean_dec_ref_known(v___x_4231_, 1);
v___x_4233_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4220_, v_root_4223_, v_a_4232_);
return v___x_4233_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg___boxed(lean_object* v_start_4234_, lean_object* v_t_4235_, lean_object* v_init_4236_){
_start:
{
lean_object* v_res_4237_; 
v_res_4237_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4234_, v_t_4235_, v_init_4236_);
lean_dec(v_start_4234_);
return v_res_4237_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(lean_object* v_start_4238_, lean_object* v_lctx_4239_, lean_object* v_init_4240_){
_start:
{
lean_object* v_decls_4241_; lean_object* v___x_4242_; 
v_decls_4241_ = lean_ctor_get(v_lctx_4239_, 1);
lean_inc_ref(v_decls_4241_);
lean_dec_ref(v_lctx_4239_);
v___x_4242_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4238_, v_decls_4241_, v_init_4240_);
return v___x_4242_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg___boxed(lean_object* v_start_4243_, lean_object* v_lctx_4244_, lean_object* v_init_4245_){
_start:
{
lean_object* v_res_4246_; 
v_res_4246_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4243_, v_lctx_4244_, v_init_4245_);
lean_dec(v_start_4243_);
return v_res_4246_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___redArg(lean_object* v_lctx_4249_, lean_object* v_userNames_4250_, lean_object* v_start_4251_){
_start:
{
lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; 
v___x_4252_ = ((lean_object*)(l_Lean_LocalContext_findFromUserNames___redArg___closed__0));
v___x_4253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4253_, 0, v_userNames_4250_);
lean_ctor_set(v___x_4253_, 1, v___x_4252_);
v___x_4254_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4251_, v_lctx_4249_, v___x_4253_);
if (lean_obj_tag(v___x_4254_) == 0)
{
lean_object* v_a_4255_; lean_object* v___x_4256_; 
v_a_4255_ = lean_ctor_get(v___x_4254_, 0);
lean_inc(v_a_4255_);
lean_dec_ref_known(v___x_4254_, 1);
v___x_4256_ = l_Array_reverse___redArg(v_a_4255_);
return v___x_4256_;
}
else
{
lean_object* v_a_4257_; lean_object* v_snd_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; 
v_a_4257_ = lean_ctor_get(v___x_4254_, 0);
lean_inc(v_a_4257_);
lean_dec_ref_known(v___x_4254_, 1);
v_snd_4258_ = lean_ctor_get(v_a_4257_, 1);
lean_inc(v_snd_4258_);
lean_dec(v_a_4257_);
v___x_4259_ = l_Array_reverse___redArg(v_snd_4258_);
v___x_4260_ = l_Array_reverse___redArg(v___x_4259_);
return v___x_4260_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___redArg___boxed(lean_object* v_lctx_4261_, lean_object* v_userNames_4262_, lean_object* v_start_4263_){
_start:
{
lean_object* v_res_4264_; 
v_res_4264_ = l_Lean_LocalContext_findFromUserNames___redArg(v_lctx_4261_, v_userNames_4262_, v_start_4263_);
lean_dec(v_start_4263_);
return v_res_4264_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames(lean_object* v_00_u03b1_4265_, lean_object* v_lctx_4266_, lean_object* v_userNames_4267_, lean_object* v_start_4268_){
_start:
{
lean_object* v___x_4269_; 
v___x_4269_ = l_Lean_LocalContext_findFromUserNames___redArg(v_lctx_4266_, v_userNames_4267_, v_start_4268_);
return v___x_4269_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___boxed(lean_object* v_00_u03b1_4270_, lean_object* v_lctx_4271_, lean_object* v_userNames_4272_, lean_object* v_start_4273_){
_start:
{
lean_object* v_res_4274_; 
v_res_4274_ = l_Lean_LocalContext_findFromUserNames(v_00_u03b1_4270_, v_lctx_4271_, v_userNames_4272_, v_start_4273_);
lean_dec(v_start_4273_);
return v_res_4274_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0(lean_object* v_00_u03b2_4275_, lean_object* v_m_4276_, lean_object* v_a_4277_){
_start:
{
uint8_t v___x_4278_; 
v___x_4278_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_m_4276_, v_a_4277_);
return v___x_4278_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___boxed(lean_object* v_00_u03b2_4279_, lean_object* v_m_4280_, lean_object* v_a_4281_){
_start:
{
uint8_t v_res_4282_; lean_object* v_r_4283_; 
v_res_4282_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0(v_00_u03b2_4279_, v_m_4280_, v_a_4281_);
lean_dec(v_a_4281_);
lean_dec_ref(v_m_4280_);
v_r_4283_ = lean_box(v_res_4282_);
return v_r_4283_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1(lean_object* v_00_u03b2_4284_, lean_object* v_m_4285_, lean_object* v_a_4286_){
_start:
{
lean_object* v___x_4287_; 
v___x_4287_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_m_4285_, v_a_4286_);
return v___x_4287_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___boxed(lean_object* v_00_u03b2_4288_, lean_object* v_m_4289_, lean_object* v_a_4290_){
_start:
{
lean_object* v_res_4291_; 
v_res_4291_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1(v_00_u03b2_4288_, v_m_4289_, v_a_4290_);
lean_dec(v_a_4290_);
return v_res_4291_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2(lean_object* v_00_u03b1_4292_, lean_object* v_start_4293_, lean_object* v_lctx_4294_, lean_object* v_init_4295_){
_start:
{
lean_object* v___x_4296_; 
v___x_4296_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4293_, v_lctx_4294_, v_init_4295_);
return v___x_4296_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___boxed(lean_object* v_00_u03b1_4297_, lean_object* v_start_4298_, lean_object* v_lctx_4299_, lean_object* v_init_4300_){
_start:
{
lean_object* v_res_4301_; 
v_res_4301_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2(v_00_u03b1_4297_, v_start_4298_, v_lctx_4299_, v_init_4300_);
lean_dec(v_start_4298_);
return v_res_4301_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0(lean_object* v_00_u03b2_4302_, lean_object* v_a_4303_, lean_object* v_x_4304_){
_start:
{
uint8_t v___x_4305_; 
v___x_4305_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4303_, v_x_4304_);
return v___x_4305_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4306_, lean_object* v_a_4307_, lean_object* v_x_4308_){
_start:
{
uint8_t v_res_4309_; lean_object* v_r_4310_; 
v_res_4309_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0(v_00_u03b2_4306_, v_a_4307_, v_x_4308_);
lean_dec(v_x_4308_);
lean_dec(v_a_4307_);
v_r_4310_ = lean_box(v_res_4309_);
return v_r_4310_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2(lean_object* v_00_u03b2_4311_, lean_object* v_a_4312_, lean_object* v_x_4313_){
_start:
{
lean_object* v___x_4314_; 
v___x_4314_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4312_, v_x_4313_);
return v___x_4314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___boxed(lean_object* v_00_u03b2_4315_, lean_object* v_a_4316_, lean_object* v_x_4317_){
_start:
{
lean_object* v_res_4318_; 
v_res_4318_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2(v_00_u03b2_4315_, v_a_4316_, v_x_4317_);
lean_dec(v_a_4316_);
return v_res_4318_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4(lean_object* v_00_u03b1_4319_, lean_object* v_start_4320_, lean_object* v_t_4321_, lean_object* v_init_4322_){
_start:
{
lean_object* v___x_4323_; 
v___x_4323_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4320_, v_t_4321_, v_init_4322_);
return v___x_4323_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___boxed(lean_object* v_00_u03b1_4324_, lean_object* v_start_4325_, lean_object* v_t_4326_, lean_object* v_init_4327_){
_start:
{
lean_object* v_res_4328_; 
v_res_4328_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4(v_00_u03b1_4324_, v_start_4325_, v_t_4326_, v_init_4327_);
lean_dec(v_start_4325_);
return v_res_4328_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5(lean_object* v_00_u03b1_4329_, lean_object* v_start_4330_, lean_object* v_x_4331_, lean_object* v_x_4332_){
_start:
{
lean_object* v___x_4333_; 
v___x_4333_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4330_, v_x_4331_, v_x_4332_);
return v___x_4333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___boxed(lean_object* v_00_u03b1_4334_, lean_object* v_start_4335_, lean_object* v_x_4336_, lean_object* v_x_4337_){
_start:
{
lean_object* v_res_4338_; 
v_res_4338_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5(v_00_u03b1_4334_, v_start_4335_, v_x_4336_, v_x_4337_);
lean_dec(v_start_4335_);
return v_res_4338_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6(lean_object* v_00_u03b1_4339_, lean_object* v_start_4340_, lean_object* v_as_4341_, size_t v_i_4342_, size_t v_stop_4343_, lean_object* v_b_4344_){
_start:
{
lean_object* v___x_4345_; 
v___x_4345_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4340_, v_as_4341_, v_i_4342_, v_stop_4343_, v_b_4344_);
return v___x_4345_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_4346_, lean_object* v_start_4347_, lean_object* v_as_4348_, lean_object* v_i_4349_, lean_object* v_stop_4350_, lean_object* v_b_4351_){
_start:
{
size_t v_i_boxed_4352_; size_t v_stop_boxed_4353_; lean_object* v_res_4354_; 
v_i_boxed_4352_ = lean_unbox_usize(v_i_4349_);
lean_dec(v_i_4349_);
v_stop_boxed_4353_ = lean_unbox_usize(v_stop_4350_);
lean_dec(v_stop_4350_);
v_res_4354_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6(v_00_u03b1_4346_, v_start_4347_, v_as_4348_, v_i_boxed_4352_, v_stop_boxed_4353_, v_b_4351_);
lean_dec_ref(v_as_4348_);
lean_dec(v_start_4347_);
return v_res_4354_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6(lean_object* v_00_u03b1_4355_, lean_object* v_start_4356_, lean_object* v_as_4357_, size_t v_i_4358_, size_t v_stop_4359_, lean_object* v_b_4360_){
_start:
{
lean_object* v___x_4361_; 
v___x_4361_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4356_, v_as_4357_, v_i_4358_, v_stop_4359_, v_b_4360_);
return v___x_4361_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___boxed(lean_object* v_00_u03b1_4362_, lean_object* v_start_4363_, lean_object* v_as_4364_, lean_object* v_i_4365_, lean_object* v_stop_4366_, lean_object* v_b_4367_){
_start:
{
size_t v_i_boxed_4368_; size_t v_stop_boxed_4369_; lean_object* v_res_4370_; 
v_i_boxed_4368_ = lean_unbox_usize(v_i_4365_);
lean_dec(v_i_4365_);
v_stop_boxed_4369_ = lean_unbox_usize(v_stop_4366_);
lean_dec(v_stop_4366_);
v_res_4370_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6(v_00_u03b1_4362_, v_start_4363_, v_as_4364_, v_i_boxed_4368_, v_stop_boxed_4369_, v_b_4367_);
lean_dec_ref(v_as_4364_);
lean_dec(v_start_4363_);
return v_res_4370_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLCtxOfMonadLift___redArg(lean_object* v_inst_4371_, lean_object* v_inst_4372_){
_start:
{
lean_object* v___x_4373_; 
v___x_4373_ = lean_apply_2(v_inst_4371_, lean_box(0), v_inst_4372_);
return v___x_4373_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLCtxOfMonadLift(lean_object* v_m_4374_, lean_object* v_n_4375_, lean_object* v_inst_4376_, lean_object* v_inst_4377_){
_start:
{
lean_object* v___x_4378_; 
v___x_4378_ = lean_apply_2(v_inst_4376_, lean_box(0), v_inst_4377_);
return v___x_4378_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__0(lean_object* v_toPure_4379_, lean_object* v_d_x3f_4380_, lean_object* v_b_4381_){
_start:
{
if (lean_obj_tag(v_d_x3f_4380_) == 0)
{
lean_object* v___x_4382_; lean_object* v___x_4383_; 
v___x_4382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4382_, 0, v_b_4381_);
v___x_4383_ = lean_apply_2(v_toPure_4379_, lean_box(0), v___x_4382_);
return v___x_4383_;
}
else
{
lean_object* v_val_4384_; lean_object* v___x_4386_; uint8_t v_isShared_4387_; uint8_t v_isSharedCheck_4399_; 
v_val_4384_ = lean_ctor_get(v_d_x3f_4380_, 0);
v_isSharedCheck_4399_ = !lean_is_exclusive(v_d_x3f_4380_);
if (v_isSharedCheck_4399_ == 0)
{
v___x_4386_ = v_d_x3f_4380_;
v_isShared_4387_ = v_isSharedCheck_4399_;
goto v_resetjp_4385_;
}
else
{
lean_inc(v_val_4384_);
lean_dec(v_d_x3f_4380_);
v___x_4386_ = lean_box(0);
v_isShared_4387_ = v_isSharedCheck_4399_;
goto v_resetjp_4385_;
}
v_resetjp_4385_:
{
uint8_t v___x_4388_; 
v___x_4388_ = l_Lean_LocalDecl_isImplementationDetail(v_val_4384_);
if (v___x_4388_ == 0)
{
lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4392_; 
v___x_4389_ = l_Lean_LocalDecl_toExpr(v_val_4384_);
v___x_4390_ = lean_array_push(v_b_4381_, v___x_4389_);
if (v_isShared_4387_ == 0)
{
lean_ctor_set(v___x_4386_, 0, v___x_4390_);
v___x_4392_ = v___x_4386_;
goto v_reusejp_4391_;
}
else
{
lean_object* v_reuseFailAlloc_4394_; 
v_reuseFailAlloc_4394_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4394_, 0, v___x_4390_);
v___x_4392_ = v_reuseFailAlloc_4394_;
goto v_reusejp_4391_;
}
v_reusejp_4391_:
{
lean_object* v___x_4393_; 
v___x_4393_ = lean_apply_2(v_toPure_4379_, lean_box(0), v___x_4392_);
return v___x_4393_;
}
}
else
{
lean_object* v___x_4396_; 
lean_dec(v_val_4384_);
if (v_isShared_4387_ == 0)
{
lean_ctor_set(v___x_4386_, 0, v_b_4381_);
v___x_4396_ = v___x_4386_;
goto v_reusejp_4395_;
}
else
{
lean_object* v_reuseFailAlloc_4398_; 
v_reuseFailAlloc_4398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4398_, 0, v_b_4381_);
v___x_4396_ = v_reuseFailAlloc_4398_;
goto v_reusejp_4395_;
}
v_reusejp_4395_:
{
lean_object* v___x_4397_; 
v___x_4397_ = lean_apply_2(v_toPure_4379_, lean_box(0), v___x_4396_);
return v___x_4397_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__1(lean_object* v_toPure_4400_, lean_object* v_____s_4401_){
_start:
{
lean_object* v___x_4402_; 
v___x_4402_ = lean_apply_2(v_toPure_4400_, lean_box(0), v_____s_4401_);
return v___x_4402_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__2(lean_object* v_inst_4403_, lean_object* v_hs_4404_, lean_object* v___f_4405_, lean_object* v_toBind_4406_, lean_object* v___f_4407_, lean_object* v_____do__lift_4408_){
_start:
{
lean_object* v_decls_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; 
v_decls_4409_ = lean_ctor_get(v_____do__lift_4408_, 1);
v___x_4410_ = l_Lean_PersistentArray_forIn___redArg(v_inst_4403_, v_decls_4409_, v_hs_4404_, v___f_4405_);
v___x_4411_ = lean_apply_4(v_toBind_4406_, lean_box(0), lean_box(0), v___x_4410_, v___f_4407_);
return v___x_4411_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__2___boxed(lean_object* v_inst_4412_, lean_object* v_hs_4413_, lean_object* v___f_4414_, lean_object* v_toBind_4415_, lean_object* v___f_4416_, lean_object* v_____do__lift_4417_){
_start:
{
lean_object* v_res_4418_; 
v_res_4418_ = l_Lean_getLocalHyps___redArg___lam__2(v_inst_4412_, v_hs_4413_, v___f_4414_, v_toBind_4415_, v___f_4416_, v_____do__lift_4417_);
lean_dec_ref(v_____do__lift_4417_);
return v_res_4418_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg(lean_object* v_inst_4421_, lean_object* v_inst_4422_){
_start:
{
lean_object* v_toApplicative_4423_; lean_object* v_toBind_4424_; lean_object* v_toPure_4425_; lean_object* v_hs_4426_; lean_object* v___f_4427_; lean_object* v___f_4428_; lean_object* v___f_4429_; lean_object* v___x_4430_; 
v_toApplicative_4423_ = lean_ctor_get(v_inst_4421_, 0);
v_toBind_4424_ = lean_ctor_get(v_inst_4421_, 1);
lean_inc_n(v_toBind_4424_, 2);
v_toPure_4425_ = lean_ctor_get(v_toApplicative_4423_, 1);
v_hs_4426_ = ((lean_object*)(l_Lean_getLocalHyps___redArg___closed__0));
lean_inc_n(v_toPure_4425_, 2);
v___f_4427_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4427_, 0, v_toPure_4425_);
v___f_4428_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4428_, 0, v_toPure_4425_);
v___f_4429_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_4429_, 0, v_inst_4421_);
lean_closure_set(v___f_4429_, 1, v_hs_4426_);
lean_closure_set(v___f_4429_, 2, v___f_4427_);
lean_closure_set(v___f_4429_, 3, v_toBind_4424_);
lean_closure_set(v___f_4429_, 4, v___f_4428_);
v___x_4430_ = lean_apply_4(v_toBind_4424_, lean_box(0), lean_box(0), v_inst_4422_, v___f_4429_);
return v___x_4430_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps(lean_object* v_m_4431_, lean_object* v_inst_4432_, lean_object* v_inst_4433_){
_start:
{
lean_object* v___x_4434_; 
v___x_4434_ = l_Lean_getLocalHyps___redArg(v_inst_4432_, v_inst_4433_);
return v___x_4434_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_replaceFVarId(lean_object* v_fvarId_4435_, lean_object* v_e_4436_, lean_object* v_d_4437_){
_start:
{
lean_object* v___y_4439_; lean_object* v_fvarId_4471_; 
v_fvarId_4471_ = lean_ctor_get(v_d_4437_, 1);
lean_inc(v_fvarId_4471_);
v___y_4439_ = v_fvarId_4471_;
goto v___jp_4438_;
v___jp_4438_:
{
uint8_t v___x_4440_; 
v___x_4440_ = l_Lean_instBEqFVarId_beq(v___y_4439_, v_fvarId_4435_);
lean_dec(v___y_4439_);
if (v___x_4440_ == 0)
{
if (lean_obj_tag(v_d_4437_) == 0)
{
lean_object* v_index_4441_; lean_object* v_fvarId_4442_; lean_object* v_userName_4443_; lean_object* v_type_4444_; uint8_t v_bi_4445_; uint8_t v_kind_4446_; lean_object* v___x_4448_; uint8_t v_isShared_4449_; uint8_t v_isSharedCheck_4454_; 
v_index_4441_ = lean_ctor_get(v_d_4437_, 0);
v_fvarId_4442_ = lean_ctor_get(v_d_4437_, 1);
v_userName_4443_ = lean_ctor_get(v_d_4437_, 2);
v_type_4444_ = lean_ctor_get(v_d_4437_, 3);
v_bi_4445_ = lean_ctor_get_uint8(v_d_4437_, sizeof(void*)*4);
v_kind_4446_ = lean_ctor_get_uint8(v_d_4437_, sizeof(void*)*4 + 1);
v_isSharedCheck_4454_ = !lean_is_exclusive(v_d_4437_);
if (v_isSharedCheck_4454_ == 0)
{
v___x_4448_ = v_d_4437_;
v_isShared_4449_ = v_isSharedCheck_4454_;
goto v_resetjp_4447_;
}
else
{
lean_inc(v_type_4444_);
lean_inc(v_userName_4443_);
lean_inc(v_fvarId_4442_);
lean_inc(v_index_4441_);
lean_dec(v_d_4437_);
v___x_4448_ = lean_box(0);
v_isShared_4449_ = v_isSharedCheck_4454_;
goto v_resetjp_4447_;
}
v_resetjp_4447_:
{
lean_object* v___x_4450_; lean_object* v___x_4452_; 
v___x_4450_ = l_Lean_Expr_replaceFVarId(v_type_4444_, v_fvarId_4435_, v_e_4436_);
lean_dec_ref(v_type_4444_);
if (v_isShared_4449_ == 0)
{
lean_ctor_set(v___x_4448_, 3, v___x_4450_);
v___x_4452_ = v___x_4448_;
goto v_reusejp_4451_;
}
else
{
lean_object* v_reuseFailAlloc_4453_; 
v_reuseFailAlloc_4453_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4453_, 0, v_index_4441_);
lean_ctor_set(v_reuseFailAlloc_4453_, 1, v_fvarId_4442_);
lean_ctor_set(v_reuseFailAlloc_4453_, 2, v_userName_4443_);
lean_ctor_set(v_reuseFailAlloc_4453_, 3, v___x_4450_);
lean_ctor_set_uint8(v_reuseFailAlloc_4453_, sizeof(void*)*4, v_bi_4445_);
lean_ctor_set_uint8(v_reuseFailAlloc_4453_, sizeof(void*)*4 + 1, v_kind_4446_);
v___x_4452_ = v_reuseFailAlloc_4453_;
goto v_reusejp_4451_;
}
v_reusejp_4451_:
{
return v___x_4452_;
}
}
}
else
{
lean_object* v_index_4455_; lean_object* v_fvarId_4456_; lean_object* v_userName_4457_; lean_object* v_type_4458_; lean_object* v_value_4459_; uint8_t v_nondep_4460_; uint8_t v_kind_4461_; lean_object* v___x_4463_; uint8_t v_isShared_4464_; uint8_t v_isSharedCheck_4470_; 
v_index_4455_ = lean_ctor_get(v_d_4437_, 0);
v_fvarId_4456_ = lean_ctor_get(v_d_4437_, 1);
v_userName_4457_ = lean_ctor_get(v_d_4437_, 2);
v_type_4458_ = lean_ctor_get(v_d_4437_, 3);
v_value_4459_ = lean_ctor_get(v_d_4437_, 4);
v_nondep_4460_ = lean_ctor_get_uint8(v_d_4437_, sizeof(void*)*5);
v_kind_4461_ = lean_ctor_get_uint8(v_d_4437_, sizeof(void*)*5 + 1);
v_isSharedCheck_4470_ = !lean_is_exclusive(v_d_4437_);
if (v_isSharedCheck_4470_ == 0)
{
v___x_4463_ = v_d_4437_;
v_isShared_4464_ = v_isSharedCheck_4470_;
goto v_resetjp_4462_;
}
else
{
lean_inc(v_value_4459_);
lean_inc(v_type_4458_);
lean_inc(v_userName_4457_);
lean_inc(v_fvarId_4456_);
lean_inc(v_index_4455_);
lean_dec(v_d_4437_);
v___x_4463_ = lean_box(0);
v_isShared_4464_ = v_isSharedCheck_4470_;
goto v_resetjp_4462_;
}
v_resetjp_4462_:
{
lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4468_; 
lean_inc(v_fvarId_4435_);
v___x_4465_ = l_Lean_Expr_replaceFVarId(v_type_4458_, v_fvarId_4435_, v_e_4436_);
lean_dec_ref(v_type_4458_);
v___x_4466_ = l_Lean_Expr_replaceFVarId(v_value_4459_, v_fvarId_4435_, v_e_4436_);
lean_dec_ref(v_value_4459_);
if (v_isShared_4464_ == 0)
{
lean_ctor_set(v___x_4463_, 4, v___x_4466_);
lean_ctor_set(v___x_4463_, 3, v___x_4465_);
v___x_4468_ = v___x_4463_;
goto v_reusejp_4467_;
}
else
{
lean_object* v_reuseFailAlloc_4469_; 
v_reuseFailAlloc_4469_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_4469_, 0, v_index_4455_);
lean_ctor_set(v_reuseFailAlloc_4469_, 1, v_fvarId_4456_);
lean_ctor_set(v_reuseFailAlloc_4469_, 2, v_userName_4457_);
lean_ctor_set(v_reuseFailAlloc_4469_, 3, v___x_4465_);
lean_ctor_set(v_reuseFailAlloc_4469_, 4, v___x_4466_);
lean_ctor_set_uint8(v_reuseFailAlloc_4469_, sizeof(void*)*5, v_nondep_4460_);
lean_ctor_set_uint8(v_reuseFailAlloc_4469_, sizeof(void*)*5 + 1, v_kind_4461_);
v___x_4468_ = v_reuseFailAlloc_4469_;
goto v_reusejp_4467_;
}
v_reusejp_4467_:
{
return v___x_4468_;
}
}
}
}
else
{
lean_dec(v_fvarId_4435_);
return v_d_4437_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_replaceFVarId___boxed(lean_object* v_fvarId_4472_, lean_object* v_e_4473_, lean_object* v_d_4474_){
_start:
{
lean_object* v_res_4475_; 
v_res_4475_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4472_, v_e_4473_, v_d_4474_);
lean_dec_ref(v_e_4473_);
return v_res_4475_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId___lam__0(lean_object* v_fvarId_4476_, lean_object* v_e_4477_, lean_object* v_x_4478_){
_start:
{
lean_object* v___x_4479_; 
v___x_4479_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4476_, v_e_4477_, v_x_4478_);
return v___x_4479_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId___lam__0___boxed(lean_object* v_fvarId_4480_, lean_object* v_e_4481_, lean_object* v_x_4482_){
_start:
{
lean_object* v_res_4483_; 
v_res_4483_ = l_Lean_LocalContext_replaceFVarId___lam__0(v_fvarId_4480_, v_e_4481_, v_x_4482_);
lean_dec_ref(v_e_4481_);
return v_res_4483_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(lean_object* v_fvarId_4484_, lean_object* v_e_4485_, size_t v_sz_4486_, size_t v_i_4487_, lean_object* v_bs_4488_){
_start:
{
uint8_t v___x_4489_; 
v___x_4489_ = lean_usize_dec_lt(v_i_4487_, v_sz_4486_);
if (v___x_4489_ == 0)
{
lean_dec(v_fvarId_4484_);
return v_bs_4488_;
}
else
{
lean_object* v_v_4490_; lean_object* v___x_4491_; lean_object* v_bs_x27_4492_; lean_object* v___y_4494_; 
v_v_4490_ = lean_array_uget(v_bs_4488_, v_i_4487_);
v___x_4491_ = lean_unsigned_to_nat(0u);
v_bs_x27_4492_ = lean_array_uset(v_bs_4488_, v_i_4487_, v___x_4491_);
if (lean_obj_tag(v_v_4490_) == 0)
{
v___y_4494_ = v_v_4490_;
goto v___jp_4493_;
}
else
{
lean_object* v_val_4499_; lean_object* v___x_4501_; uint8_t v_isShared_4502_; uint8_t v_isSharedCheck_4507_; 
v_val_4499_ = lean_ctor_get(v_v_4490_, 0);
v_isSharedCheck_4507_ = !lean_is_exclusive(v_v_4490_);
if (v_isSharedCheck_4507_ == 0)
{
v___x_4501_ = v_v_4490_;
v_isShared_4502_ = v_isSharedCheck_4507_;
goto v_resetjp_4500_;
}
else
{
lean_inc(v_val_4499_);
lean_dec(v_v_4490_);
v___x_4501_ = lean_box(0);
v_isShared_4502_ = v_isSharedCheck_4507_;
goto v_resetjp_4500_;
}
v_resetjp_4500_:
{
lean_object* v___x_4503_; lean_object* v___x_4505_; 
lean_inc(v_fvarId_4484_);
v___x_4503_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4484_, v_e_4485_, v_val_4499_);
if (v_isShared_4502_ == 0)
{
lean_ctor_set(v___x_4501_, 0, v___x_4503_);
v___x_4505_ = v___x_4501_;
goto v_reusejp_4504_;
}
else
{
lean_object* v_reuseFailAlloc_4506_; 
v_reuseFailAlloc_4506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4506_, 0, v___x_4503_);
v___x_4505_ = v_reuseFailAlloc_4506_;
goto v_reusejp_4504_;
}
v_reusejp_4504_:
{
v___y_4494_ = v___x_4505_;
goto v___jp_4493_;
}
}
}
v___jp_4493_:
{
size_t v___x_4495_; size_t v___x_4496_; lean_object* v___x_4497_; 
v___x_4495_ = ((size_t)1ULL);
v___x_4496_ = lean_usize_add(v_i_4487_, v___x_4495_);
v___x_4497_ = lean_array_uset(v_bs_x27_4492_, v_i_4487_, v___y_4494_);
v_i_4487_ = v___x_4496_;
v_bs_4488_ = v___x_4497_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3___boxed(lean_object* v_fvarId_4508_, lean_object* v_e_4509_, lean_object* v_sz_4510_, lean_object* v_i_4511_, lean_object* v_bs_4512_){
_start:
{
size_t v_sz_boxed_4513_; size_t v_i_boxed_4514_; lean_object* v_res_4515_; 
v_sz_boxed_4513_ = lean_unbox_usize(v_sz_4510_);
lean_dec(v_sz_4510_);
v_i_boxed_4514_ = lean_unbox_usize(v_i_4511_);
lean_dec(v_i_4511_);
v_res_4515_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(v_fvarId_4508_, v_e_4509_, v_sz_boxed_4513_, v_i_boxed_4514_, v_bs_4512_);
lean_dec_ref(v_e_4509_);
return v_res_4515_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4(lean_object* v_fvarId_4516_, lean_object* v_e_4517_, size_t v_sz_4518_, size_t v_i_4519_, lean_object* v_bs_4520_){
_start:
{
uint8_t v___x_4521_; 
v___x_4521_ = lean_usize_dec_lt(v_i_4519_, v_sz_4518_);
if (v___x_4521_ == 0)
{
lean_dec(v_fvarId_4516_);
return v_bs_4520_;
}
else
{
lean_object* v_v_4522_; lean_object* v___x_4523_; lean_object* v_bs_x27_4524_; lean_object* v___x_4525_; size_t v___x_4526_; size_t v___x_4527_; lean_object* v___x_4528_; 
v_v_4522_ = lean_array_uget(v_bs_4520_, v_i_4519_);
v___x_4523_ = lean_unsigned_to_nat(0u);
v_bs_x27_4524_ = lean_array_uset(v_bs_4520_, v_i_4519_, v___x_4523_);
lean_inc(v_fvarId_4516_);
v___x_4525_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4516_, v_e_4517_, v_v_4522_);
v___x_4526_ = ((size_t)1ULL);
v___x_4527_ = lean_usize_add(v_i_4519_, v___x_4526_);
v___x_4528_ = lean_array_uset(v_bs_x27_4524_, v_i_4519_, v___x_4525_);
v_i_4519_ = v___x_4527_;
v_bs_4520_ = v___x_4528_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(lean_object* v_fvarId_4530_, lean_object* v_e_4531_, lean_object* v_x_4532_){
_start:
{
if (lean_obj_tag(v_x_4532_) == 0)
{
lean_object* v_cs_4533_; lean_object* v___x_4535_; uint8_t v_isShared_4536_; uint8_t v_isSharedCheck_4543_; 
v_cs_4533_ = lean_ctor_get(v_x_4532_, 0);
v_isSharedCheck_4543_ = !lean_is_exclusive(v_x_4532_);
if (v_isSharedCheck_4543_ == 0)
{
v___x_4535_ = v_x_4532_;
v_isShared_4536_ = v_isSharedCheck_4543_;
goto v_resetjp_4534_;
}
else
{
lean_inc(v_cs_4533_);
lean_dec(v_x_4532_);
v___x_4535_ = lean_box(0);
v_isShared_4536_ = v_isSharedCheck_4543_;
goto v_resetjp_4534_;
}
v_resetjp_4534_:
{
size_t v_sz_4537_; size_t v___x_4538_; lean_object* v___x_4539_; lean_object* v___x_4541_; 
v_sz_4537_ = lean_array_size(v_cs_4533_);
v___x_4538_ = ((size_t)0ULL);
v___x_4539_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4(v_fvarId_4530_, v_e_4531_, v_sz_4537_, v___x_4538_, v_cs_4533_);
if (v_isShared_4536_ == 0)
{
lean_ctor_set(v___x_4535_, 0, v___x_4539_);
v___x_4541_ = v___x_4535_;
goto v_reusejp_4540_;
}
else
{
lean_object* v_reuseFailAlloc_4542_; 
v_reuseFailAlloc_4542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4542_, 0, v___x_4539_);
v___x_4541_ = v_reuseFailAlloc_4542_;
goto v_reusejp_4540_;
}
v_reusejp_4540_:
{
return v___x_4541_;
}
}
}
else
{
lean_object* v_vs_4544_; lean_object* v___x_4546_; uint8_t v_isShared_4547_; uint8_t v_isSharedCheck_4554_; 
v_vs_4544_ = lean_ctor_get(v_x_4532_, 0);
v_isSharedCheck_4554_ = !lean_is_exclusive(v_x_4532_);
if (v_isSharedCheck_4554_ == 0)
{
v___x_4546_ = v_x_4532_;
v_isShared_4547_ = v_isSharedCheck_4554_;
goto v_resetjp_4545_;
}
else
{
lean_inc(v_vs_4544_);
lean_dec(v_x_4532_);
v___x_4546_ = lean_box(0);
v_isShared_4547_ = v_isSharedCheck_4554_;
goto v_resetjp_4545_;
}
v_resetjp_4545_:
{
size_t v_sz_4548_; size_t v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4552_; 
v_sz_4548_ = lean_array_size(v_vs_4544_);
v___x_4549_ = ((size_t)0ULL);
v___x_4550_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(v_fvarId_4530_, v_e_4531_, v_sz_4548_, v___x_4549_, v_vs_4544_);
if (v_isShared_4547_ == 0)
{
lean_ctor_set(v___x_4546_, 0, v___x_4550_);
v___x_4552_ = v___x_4546_;
goto v_reusejp_4551_;
}
else
{
lean_object* v_reuseFailAlloc_4553_; 
v_reuseFailAlloc_4553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4553_, 0, v___x_4550_);
v___x_4552_ = v_reuseFailAlloc_4553_;
goto v_reusejp_4551_;
}
v_reusejp_4551_:
{
return v___x_4552_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2___boxed(lean_object* v_fvarId_4555_, lean_object* v_e_4556_, lean_object* v_x_4557_){
_start:
{
lean_object* v_res_4558_; 
v_res_4558_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4555_, v_e_4556_, v_x_4557_);
lean_dec_ref(v_e_4556_);
return v_res_4558_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4___boxed(lean_object* v_fvarId_4559_, lean_object* v_e_4560_, lean_object* v_sz_4561_, lean_object* v_i_4562_, lean_object* v_bs_4563_){
_start:
{
size_t v_sz_boxed_4564_; size_t v_i_boxed_4565_; lean_object* v_res_4566_; 
v_sz_boxed_4564_ = lean_unbox_usize(v_sz_4561_);
lean_dec(v_sz_4561_);
v_i_boxed_4565_ = lean_unbox_usize(v_i_4562_);
lean_dec(v_i_4562_);
v_res_4566_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4(v_fvarId_4559_, v_e_4560_, v_sz_boxed_4564_, v_i_boxed_4565_, v_bs_4563_);
lean_dec_ref(v_e_4560_);
return v_res_4566_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1(lean_object* v_fvarId_4567_, lean_object* v_e_4568_, lean_object* v_t_4569_){
_start:
{
lean_object* v_root_4570_; lean_object* v_tail_4571_; lean_object* v_size_4572_; size_t v_shift_4573_; lean_object* v_tailOff_4574_; lean_object* v___x_4576_; uint8_t v_isShared_4577_; uint8_t v_isSharedCheck_4585_; 
v_root_4570_ = lean_ctor_get(v_t_4569_, 0);
v_tail_4571_ = lean_ctor_get(v_t_4569_, 1);
v_size_4572_ = lean_ctor_get(v_t_4569_, 2);
v_shift_4573_ = lean_ctor_get_usize(v_t_4569_, 4);
v_tailOff_4574_ = lean_ctor_get(v_t_4569_, 3);
v_isSharedCheck_4585_ = !lean_is_exclusive(v_t_4569_);
if (v_isSharedCheck_4585_ == 0)
{
v___x_4576_ = v_t_4569_;
v_isShared_4577_ = v_isSharedCheck_4585_;
goto v_resetjp_4575_;
}
else
{
lean_inc(v_tailOff_4574_);
lean_inc(v_size_4572_);
lean_inc(v_tail_4571_);
lean_inc(v_root_4570_);
lean_dec(v_t_4569_);
v___x_4576_ = lean_box(0);
v_isShared_4577_ = v_isSharedCheck_4585_;
goto v_resetjp_4575_;
}
v_resetjp_4575_:
{
lean_object* v___x_4578_; size_t v_sz_4579_; size_t v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4583_; 
lean_inc(v_fvarId_4567_);
v___x_4578_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4567_, v_e_4568_, v_root_4570_);
v_sz_4579_ = lean_array_size(v_tail_4571_);
v___x_4580_ = ((size_t)0ULL);
v___x_4581_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(v_fvarId_4567_, v_e_4568_, v_sz_4579_, v___x_4580_, v_tail_4571_);
if (v_isShared_4577_ == 0)
{
lean_ctor_set(v___x_4576_, 1, v___x_4581_);
lean_ctor_set(v___x_4576_, 0, v___x_4578_);
v___x_4583_ = v___x_4576_;
goto v_reusejp_4582_;
}
else
{
lean_object* v_reuseFailAlloc_4584_; 
v_reuseFailAlloc_4584_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_4584_, 0, v___x_4578_);
lean_ctor_set(v_reuseFailAlloc_4584_, 1, v___x_4581_);
lean_ctor_set(v_reuseFailAlloc_4584_, 2, v_size_4572_);
lean_ctor_set(v_reuseFailAlloc_4584_, 3, v_tailOff_4574_);
lean_ctor_set_usize(v_reuseFailAlloc_4584_, 4, v_shift_4573_);
v___x_4583_ = v_reuseFailAlloc_4584_;
goto v_reusejp_4582_;
}
v_reusejp_4582_:
{
return v___x_4583_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1___boxed(lean_object* v_fvarId_4586_, lean_object* v_e_4587_, lean_object* v_t_4588_){
_start:
{
lean_object* v_res_4589_; 
v_res_4589_ = l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1(v_fvarId_4586_, v_e_4587_, v_t_4588_);
lean_dec_ref(v_e_4587_);
return v_res_4589_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0(lean_object* v_f_4590_, lean_object* v_x_4591_){
_start:
{
lean_object* v___x_4592_; 
v___x_4592_ = lean_apply_1(v_f_4590_, v_x_4591_);
return v___x_4592_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(lean_object* v_f_4593_, lean_object* v_as_4594_, lean_object* v_i_4595_, lean_object* v_acc_4596_){
_start:
{
lean_object* v___x_4597_; uint8_t v___x_4598_; 
v___x_4597_ = lean_array_get_size(v_as_4594_);
v___x_4598_ = lean_nat_dec_eq(v_i_4595_, v___x_4597_);
if (v___x_4598_ == 0)
{
lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; 
v___x_4599_ = lean_array_fget_borrowed(v_as_4594_, v_i_4595_);
lean_inc(v_f_4593_);
lean_inc(v___x_4599_);
v___x_4600_ = lean_apply_1(v_f_4593_, v___x_4599_);
v___x_4601_ = lean_unsigned_to_nat(1u);
v___x_4602_ = lean_nat_add(v_i_4595_, v___x_4601_);
lean_dec(v_i_4595_);
v___x_4603_ = lean_array_push(v_acc_4596_, v___x_4600_);
v_i_4595_ = v___x_4602_;
v_acc_4596_ = v___x_4603_;
goto _start;
}
else
{
lean_dec(v_i_4595_);
lean_dec(v_f_4593_);
return v_acc_4596_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg___boxed(lean_object* v_f_4605_, lean_object* v_as_4606_, lean_object* v_i_4607_, lean_object* v_acc_4608_){
_start:
{
lean_object* v_res_4609_; 
v_res_4609_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(v_f_4605_, v_as_4606_, v_i_4607_, v_acc_4608_);
lean_dec_ref(v_as_4606_);
return v_res_4609_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_f_4610_, lean_object* v_as_4611_){
_start:
{
lean_object* v___x_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; 
v___x_4612_ = lean_unsigned_to_nat(0u);
v___x_4613_ = lean_array_get_size(v_as_4611_);
v___x_4614_ = lean_mk_empty_array_with_capacity(v___x_4613_);
v___x_4615_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(v_f_4610_, v_as_4611_, v___x_4612_, v___x_4614_);
return v___x_4615_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_f_4616_, lean_object* v_as_4617_){
_start:
{
lean_object* v_res_4618_; 
v_res_4618_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4616_, v_as_4617_);
lean_dec_ref(v_as_4617_);
return v_res_4618_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_4619_, size_t v_sz_4620_, size_t v_i_4621_, lean_object* v_bs_4622_){
_start:
{
uint8_t v___x_4623_; 
v___x_4623_ = lean_usize_dec_lt(v_i_4621_, v_sz_4620_);
if (v___x_4623_ == 0)
{
lean_dec(v_f_4619_);
return v_bs_4622_;
}
else
{
lean_object* v_v_4624_; lean_object* v___x_4625_; lean_object* v_bs_x27_4626_; lean_object* v___y_4628_; 
v_v_4624_ = lean_array_uget(v_bs_4622_, v_i_4621_);
v___x_4625_ = lean_unsigned_to_nat(0u);
v_bs_x27_4626_ = lean_array_uset(v_bs_4622_, v_i_4621_, v___x_4625_);
switch(lean_obj_tag(v_v_4624_))
{
case 0:
{
lean_object* v_key_4633_; lean_object* v_val_4634_; lean_object* v___x_4636_; uint8_t v_isShared_4637_; uint8_t v_isSharedCheck_4642_; 
v_key_4633_ = lean_ctor_get(v_v_4624_, 0);
v_val_4634_ = lean_ctor_get(v_v_4624_, 1);
v_isSharedCheck_4642_ = !lean_is_exclusive(v_v_4624_);
if (v_isSharedCheck_4642_ == 0)
{
v___x_4636_ = v_v_4624_;
v_isShared_4637_ = v_isSharedCheck_4642_;
goto v_resetjp_4635_;
}
else
{
lean_inc(v_val_4634_);
lean_inc(v_key_4633_);
lean_dec(v_v_4624_);
v___x_4636_ = lean_box(0);
v_isShared_4637_ = v_isSharedCheck_4642_;
goto v_resetjp_4635_;
}
v_resetjp_4635_:
{
lean_object* v___x_4638_; lean_object* v___x_4640_; 
lean_inc(v_f_4619_);
v___x_4638_ = lean_apply_1(v_f_4619_, v_val_4634_);
if (v_isShared_4637_ == 0)
{
lean_ctor_set(v___x_4636_, 1, v___x_4638_);
v___x_4640_ = v___x_4636_;
goto v_reusejp_4639_;
}
else
{
lean_object* v_reuseFailAlloc_4641_; 
v_reuseFailAlloc_4641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4641_, 0, v_key_4633_);
lean_ctor_set(v_reuseFailAlloc_4641_, 1, v___x_4638_);
v___x_4640_ = v_reuseFailAlloc_4641_;
goto v_reusejp_4639_;
}
v_reusejp_4639_:
{
v___y_4628_ = v___x_4640_;
goto v___jp_4627_;
}
}
}
case 1:
{
lean_object* v_node_4643_; lean_object* v___x_4645_; uint8_t v_isShared_4646_; uint8_t v_isSharedCheck_4651_; 
v_node_4643_ = lean_ctor_get(v_v_4624_, 0);
v_isSharedCheck_4651_ = !lean_is_exclusive(v_v_4624_);
if (v_isSharedCheck_4651_ == 0)
{
v___x_4645_ = v_v_4624_;
v_isShared_4646_ = v_isSharedCheck_4651_;
goto v_resetjp_4644_;
}
else
{
lean_inc(v_node_4643_);
lean_dec(v_v_4624_);
v___x_4645_ = lean_box(0);
v_isShared_4646_ = v_isSharedCheck_4651_;
goto v_resetjp_4644_;
}
v_resetjp_4644_:
{
lean_object* v___x_4647_; lean_object* v___x_4649_; 
lean_inc(v_f_4619_);
v___x_4647_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4619_, v_node_4643_);
if (v_isShared_4646_ == 0)
{
lean_ctor_set(v___x_4645_, 0, v___x_4647_);
v___x_4649_ = v___x_4645_;
goto v_reusejp_4648_;
}
else
{
lean_object* v_reuseFailAlloc_4650_; 
v_reuseFailAlloc_4650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4650_, 0, v___x_4647_);
v___x_4649_ = v_reuseFailAlloc_4650_;
goto v_reusejp_4648_;
}
v_reusejp_4648_:
{
v___y_4628_ = v___x_4649_;
goto v___jp_4627_;
}
}
}
default: 
{
lean_object* v___x_4652_; 
v___x_4652_ = lean_box(2);
v___y_4628_ = v___x_4652_;
goto v___jp_4627_;
}
}
v___jp_4627_:
{
size_t v___x_4629_; size_t v___x_4630_; lean_object* v___x_4631_; 
v___x_4629_ = ((size_t)1ULL);
v___x_4630_ = lean_usize_add(v_i_4621_, v___x_4629_);
v___x_4631_ = lean_array_uset(v_bs_x27_4626_, v_i_4621_, v___y_4628_);
v_i_4621_ = v___x_4630_;
v_bs_4622_ = v___x_4631_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(lean_object* v_f_4653_, lean_object* v_n_4654_){
_start:
{
if (lean_obj_tag(v_n_4654_) == 0)
{
lean_object* v_es_4655_; lean_object* v___x_4657_; uint8_t v_isShared_4658_; uint8_t v_isSharedCheck_4665_; 
v_es_4655_ = lean_ctor_get(v_n_4654_, 0);
v_isSharedCheck_4665_ = !lean_is_exclusive(v_n_4654_);
if (v_isSharedCheck_4665_ == 0)
{
v___x_4657_ = v_n_4654_;
v_isShared_4658_ = v_isSharedCheck_4665_;
goto v_resetjp_4656_;
}
else
{
lean_inc(v_es_4655_);
lean_dec(v_n_4654_);
v___x_4657_ = lean_box(0);
v_isShared_4658_ = v_isSharedCheck_4665_;
goto v_resetjp_4656_;
}
v_resetjp_4656_:
{
size_t v_sz_4659_; size_t v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4663_; 
v_sz_4659_ = lean_array_size(v_es_4655_);
v___x_4660_ = ((size_t)0ULL);
v___x_4661_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(v_f_4653_, v_sz_4659_, v___x_4660_, v_es_4655_);
if (v_isShared_4658_ == 0)
{
lean_ctor_set(v___x_4657_, 0, v___x_4661_);
v___x_4663_ = v___x_4657_;
goto v_reusejp_4662_;
}
else
{
lean_object* v_reuseFailAlloc_4664_; 
v_reuseFailAlloc_4664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4664_, 0, v___x_4661_);
v___x_4663_ = v_reuseFailAlloc_4664_;
goto v_reusejp_4662_;
}
v_reusejp_4662_:
{
return v___x_4663_;
}
}
}
else
{
lean_object* v_ks_4666_; lean_object* v_vs_4667_; lean_object* v___x_4669_; uint8_t v_isShared_4670_; uint8_t v_isSharedCheck_4675_; 
v_ks_4666_ = lean_ctor_get(v_n_4654_, 0);
v_vs_4667_ = lean_ctor_get(v_n_4654_, 1);
v_isSharedCheck_4675_ = !lean_is_exclusive(v_n_4654_);
if (v_isSharedCheck_4675_ == 0)
{
v___x_4669_ = v_n_4654_;
v_isShared_4670_ = v_isSharedCheck_4675_;
goto v_resetjp_4668_;
}
else
{
lean_inc(v_vs_4667_);
lean_inc(v_ks_4666_);
lean_dec(v_n_4654_);
v___x_4669_ = lean_box(0);
v_isShared_4670_ = v_isSharedCheck_4675_;
goto v_resetjp_4668_;
}
v_resetjp_4668_:
{
lean_object* v_val_4671_; lean_object* v___x_4673_; 
v_val_4671_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4653_, v_vs_4667_);
lean_dec_ref(v_vs_4667_);
if (v_isShared_4670_ == 0)
{
lean_ctor_set(v___x_4669_, 1, v_val_4671_);
v___x_4673_ = v___x_4669_;
goto v_reusejp_4672_;
}
else
{
lean_object* v_reuseFailAlloc_4674_; 
v_reuseFailAlloc_4674_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4674_, 0, v_ks_4666_);
lean_ctor_set(v_reuseFailAlloc_4674_, 1, v_val_4671_);
v___x_4673_ = v_reuseFailAlloc_4674_;
goto v_reusejp_4672_;
}
v_reusejp_4672_:
{
return v___x_4673_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_4676_, lean_object* v_sz_4677_, lean_object* v_i_4678_, lean_object* v_bs_4679_){
_start:
{
size_t v_sz_boxed_4680_; size_t v_i_boxed_4681_; lean_object* v_res_4682_; 
v_sz_boxed_4680_ = lean_unbox_usize(v_sz_4677_);
lean_dec(v_sz_4677_);
v_i_boxed_4681_ = lean_unbox_usize(v_i_4678_);
lean_dec(v_i_4678_);
v_res_4682_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(v_f_4676_, v_sz_boxed_4680_, v_i_boxed_4681_, v_bs_4679_);
return v_res_4682_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(lean_object* v_pm_4683_, lean_object* v_f_4684_){
_start:
{
lean_object* v___f_4685_; lean_object* v___x_4686_; 
v___f_4685_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4685_, 0, v_f_4684_);
v___x_4686_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v___f_4685_, v_pm_4683_);
return v___x_4686_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId(lean_object* v_fvarId_4687_, lean_object* v_e_4688_, lean_object* v_lctx_4689_){
_start:
{
lean_object* v_lctx_4690_; lean_object* v_fvarIdToDecl_4691_; lean_object* v_decls_4692_; lean_object* v_auxDeclToFullName_4693_; lean_object* v___x_4695_; uint8_t v_isShared_4696_; uint8_t v_isSharedCheck_4703_; 
v_lctx_4690_ = l_Lean_LocalContext_erase(v_lctx_4689_, v_fvarId_4687_);
v_fvarIdToDecl_4691_ = lean_ctor_get(v_lctx_4690_, 0);
v_decls_4692_ = lean_ctor_get(v_lctx_4690_, 1);
v_auxDeclToFullName_4693_ = lean_ctor_get(v_lctx_4690_, 2);
v_isSharedCheck_4703_ = !lean_is_exclusive(v_lctx_4690_);
if (v_isSharedCheck_4703_ == 0)
{
v___x_4695_ = v_lctx_4690_;
v_isShared_4696_ = v_isSharedCheck_4703_;
goto v_resetjp_4694_;
}
else
{
lean_inc(v_auxDeclToFullName_4693_);
lean_inc(v_decls_4692_);
lean_inc(v_fvarIdToDecl_4691_);
lean_dec(v_lctx_4690_);
v___x_4695_ = lean_box(0);
v_isShared_4696_ = v_isSharedCheck_4703_;
goto v_resetjp_4694_;
}
v_resetjp_4694_:
{
lean_object* v___f_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; lean_object* v___x_4701_; 
lean_inc_ref(v_e_4688_);
lean_inc(v_fvarId_4687_);
v___f_4697_ = lean_alloc_closure((void*)(l_Lean_LocalContext_replaceFVarId___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4697_, 0, v_fvarId_4687_);
lean_closure_set(v___f_4697_, 1, v_e_4688_);
v___x_4698_ = l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(v_fvarIdToDecl_4691_, v___f_4697_);
v___x_4699_ = l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1(v_fvarId_4687_, v_e_4688_, v_decls_4692_);
lean_dec_ref(v_e_4688_);
if (v_isShared_4696_ == 0)
{
lean_ctor_set(v___x_4695_, 1, v___x_4699_);
lean_ctor_set(v___x_4695_, 0, v___x_4698_);
v___x_4701_ = v___x_4695_;
goto v_reusejp_4700_;
}
else
{
lean_object* v_reuseFailAlloc_4702_; 
v_reuseFailAlloc_4702_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4702_, 0, v___x_4698_);
lean_ctor_set(v_reuseFailAlloc_4702_, 1, v___x_4699_);
lean_ctor_set(v_reuseFailAlloc_4702_, 2, v_auxDeclToFullName_4693_);
v___x_4701_ = v_reuseFailAlloc_4702_;
goto v_reusejp_4700_;
}
v_reusejp_4700_:
{
return v___x_4701_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0(lean_object* v_00_u03b2_4704_, lean_object* v_00_u03c3_4705_, lean_object* v_pm_4706_, lean_object* v_f_4707_){
_start:
{
lean_object* v___x_4708_; 
v___x_4708_ = l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(v_pm_4706_, v_f_4707_);
return v___x_4708_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0___redArg(lean_object* v_pm_4709_, lean_object* v_f_4710_){
_start:
{
lean_object* v___x_4711_; 
v___x_4711_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4710_, v_pm_4709_);
return v___x_4711_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0(lean_object* v_00_u03b2_4712_, lean_object* v_00_u03c3_4713_, lean_object* v_pm_4714_, lean_object* v_f_4715_){
_start:
{
lean_object* v___x_4716_; 
v___x_4716_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4715_, v_pm_4714_);
return v___x_4716_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4717_, lean_object* v_00_u03b2_4718_, lean_object* v_00_u03c3_4719_, lean_object* v_f_4720_, lean_object* v_n_4721_){
_start:
{
lean_object* v___x_4722_; 
v___x_4722_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4720_, v_n_4721_);
return v___x_4722_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_4723_, lean_object* v_00_u03b2_4724_, lean_object* v_00_u03c3_4725_, lean_object* v_f_4726_, size_t v_sz_4727_, size_t v_i_4728_, lean_object* v_bs_4729_){
_start:
{
lean_object* v___x_4730_; 
v___x_4730_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(v_f_4726_, v_sz_4727_, v_i_4728_, v_bs_4729_);
return v___x_4730_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_4731_, lean_object* v_00_u03b2_4732_, lean_object* v_00_u03c3_4733_, lean_object* v_f_4734_, lean_object* v_sz_4735_, lean_object* v_i_4736_, lean_object* v_bs_4737_){
_start:
{
size_t v_sz_boxed_4738_; size_t v_i_boxed_4739_; lean_object* v_res_4740_; 
v_sz_boxed_4738_ = lean_unbox_usize(v_sz_4735_);
lean_dec(v_sz_4735_);
v_i_boxed_4739_ = lean_unbox_usize(v_i_4736_);
lean_dec(v_i_4736_);
v_res_4740_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_4731_, v_00_u03b2_4732_, v_00_u03c3_4733_, v_f_4734_, v_sz_boxed_4738_, v_i_boxed_4739_, v_bs_4737_);
return v_res_4740_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_4741_, lean_object* v_00_u03b2_4742_, lean_object* v_f_4743_, lean_object* v_as_4744_){
_start:
{
lean_object* v___x_4745_; 
v___x_4745_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4743_, v_as_4744_);
return v___x_4745_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_4746_, lean_object* v_00_u03b2_4747_, lean_object* v_f_4748_, lean_object* v_as_4749_){
_start:
{
lean_object* v_res_4750_; 
v_res_4750_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(v_00_u03b1_4746_, v_00_u03b2_4747_, v_f_4748_, v_as_4749_);
lean_dec_ref(v_as_4749_);
return v_res_4750_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7(lean_object* v_00_u03b1_4751_, lean_object* v_00_u03b2_4752_, lean_object* v_f_4753_, lean_object* v_as_4754_, lean_object* v_i_4755_, lean_object* v_acc_4756_, lean_object* v_hle_4757_){
_start:
{
lean_object* v___x_4758_; 
v___x_4758_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(v_f_4753_, v_as_4754_, v_i_4755_, v_acc_4756_);
return v___x_4758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___boxed(lean_object* v_00_u03b1_4759_, lean_object* v_00_u03b2_4760_, lean_object* v_f_4761_, lean_object* v_as_4762_, lean_object* v_i_4763_, lean_object* v_acc_4764_, lean_object* v_hle_4765_){
_start:
{
lean_object* v_res_4766_; 
v_res_4766_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7(v_00_u03b1_4759_, v_00_u03b2_4760_, v_f_4761_, v_as_4762_, v_i_4763_, v_acc_4764_, v_hle_4765_);
lean_dec_ref(v_as_4762_);
return v_res_4766_;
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
