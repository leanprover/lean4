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
LEAN_EXPORT lean_object* lean_mk_let_decl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* lean_mk_let_decl(lean_object* v_index_239_, lean_object* v_fvarId_240_, lean_object* v_userName_241_, lean_object* v_type_242_, lean_object* v_val_243_){
_start:
{
uint8_t v___x_244_; uint8_t v___x_245_; lean_object* v___x_246_; 
v___x_244_ = 0;
v___x_245_ = 0;
v___x_246_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v___x_246_, 0, v_index_239_);
lean_ctor_set(v___x_246_, 1, v_fvarId_240_);
lean_ctor_set(v___x_246_, 2, v_userName_241_);
lean_ctor_set(v___x_246_, 3, v_type_242_);
lean_ctor_set(v___x_246_, 4, v_val_243_);
lean_ctor_set_uint8(v___x_246_, sizeof(void*)*5, v___x_244_);
lean_ctor_set_uint8(v___x_246_, sizeof(void*)*5 + 1, v___x_245_);
return v___x_246_;
}
}
LEAN_EXPORT uint8_t lean_local_decl_binder_info(lean_object* v_x_247_){
_start:
{
if (lean_obj_tag(v_x_247_) == 0)
{
uint8_t v_bi_248_; 
v_bi_248_ = lean_ctor_get_uint8(v_x_247_, sizeof(void*)*4);
return v_bi_248_;
}
else
{
uint8_t v___x_249_; 
v___x_249_ = 0;
return v___x_249_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_binderInfoEx___boxed(lean_object* v_x_250_){
_start:
{
uint8_t v_res_251_; lean_object* v_r_252_; 
v_res_251_ = lean_local_decl_binder_info(v_x_250_);
lean_dec_ref(v_x_250_);
v_r_252_ = lean_box(v_res_251_);
return v_r_252_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isLet(lean_object* v_x_253_, uint8_t v_x_254_){
_start:
{
if (lean_obj_tag(v_x_253_) == 0)
{
uint8_t v___x_255_; 
v___x_255_ = 0;
return v___x_255_;
}
else
{
uint8_t v_nondep_256_; 
v_nondep_256_ = lean_ctor_get_uint8(v_x_253_, sizeof(void*)*5);
if (v_nondep_256_ == 0)
{
uint8_t v___x_257_; 
v___x_257_ = 1;
return v___x_257_;
}
else
{
return v_x_254_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isLet___boxed(lean_object* v_x_258_, lean_object* v_x_259_){
_start:
{
uint8_t v_x_53__boxed_260_; uint8_t v_res_261_; lean_object* v_r_262_; 
v_x_53__boxed_260_ = lean_unbox(v_x_259_);
v_res_261_ = l_Lean_LocalDecl_isLet(v_x_258_, v_x_53__boxed_260_);
lean_dec_ref(v_x_258_);
v_r_262_ = lean_box(v_res_261_);
return v_r_262_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_index(lean_object* v_x_263_){
_start:
{
lean_object* v_index_264_; 
v_index_264_ = lean_ctor_get(v_x_263_, 0);
lean_inc(v_index_264_);
return v_index_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_index___boxed(lean_object* v_x_265_){
_start:
{
lean_object* v_res_266_; 
v_res_266_ = l_Lean_LocalDecl_index(v_x_265_);
lean_dec_ref(v_x_265_);
return v_res_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setIndex(lean_object* v_x_267_, lean_object* v_x_268_){
_start:
{
if (lean_obj_tag(v_x_267_) == 0)
{
lean_object* v_fvarId_269_; lean_object* v_userName_270_; lean_object* v_type_271_; uint8_t v_bi_272_; uint8_t v_kind_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_280_; 
v_fvarId_269_ = lean_ctor_get(v_x_267_, 1);
v_userName_270_ = lean_ctor_get(v_x_267_, 2);
v_type_271_ = lean_ctor_get(v_x_267_, 3);
v_bi_272_ = lean_ctor_get_uint8(v_x_267_, sizeof(void*)*4);
v_kind_273_ = lean_ctor_get_uint8(v_x_267_, sizeof(void*)*4 + 1);
v_isSharedCheck_280_ = !lean_is_exclusive(v_x_267_);
if (v_isSharedCheck_280_ == 0)
{
lean_object* v_unused_281_; 
v_unused_281_ = lean_ctor_get(v_x_267_, 0);
lean_dec(v_unused_281_);
v___x_275_ = v_x_267_;
v_isShared_276_ = v_isSharedCheck_280_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_type_271_);
lean_inc(v_userName_270_);
lean_inc(v_fvarId_269_);
lean_dec(v_x_267_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_280_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_278_; 
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 0, v_x_268_);
v___x_278_ = v___x_275_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v_x_268_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v_fvarId_269_);
lean_ctor_set(v_reuseFailAlloc_279_, 2, v_userName_270_);
lean_ctor_set(v_reuseFailAlloc_279_, 3, v_type_271_);
lean_ctor_set_uint8(v_reuseFailAlloc_279_, sizeof(void*)*4, v_bi_272_);
lean_ctor_set_uint8(v_reuseFailAlloc_279_, sizeof(void*)*4 + 1, v_kind_273_);
v___x_278_ = v_reuseFailAlloc_279_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
return v___x_278_;
}
}
}
else
{
lean_object* v_fvarId_282_; lean_object* v_userName_283_; lean_object* v_type_284_; lean_object* v_value_285_; uint8_t v_nondep_286_; uint8_t v_kind_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_294_; 
v_fvarId_282_ = lean_ctor_get(v_x_267_, 1);
v_userName_283_ = lean_ctor_get(v_x_267_, 2);
v_type_284_ = lean_ctor_get(v_x_267_, 3);
v_value_285_ = lean_ctor_get(v_x_267_, 4);
v_nondep_286_ = lean_ctor_get_uint8(v_x_267_, sizeof(void*)*5);
v_kind_287_ = lean_ctor_get_uint8(v_x_267_, sizeof(void*)*5 + 1);
v_isSharedCheck_294_ = !lean_is_exclusive(v_x_267_);
if (v_isSharedCheck_294_ == 0)
{
lean_object* v_unused_295_; 
v_unused_295_ = lean_ctor_get(v_x_267_, 0);
lean_dec(v_unused_295_);
v___x_289_ = v_x_267_;
v_isShared_290_ = v_isSharedCheck_294_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_value_285_);
lean_inc(v_type_284_);
lean_inc(v_userName_283_);
lean_inc(v_fvarId_282_);
lean_dec(v_x_267_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_294_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_292_; 
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 0, v_x_268_);
v___x_292_ = v___x_289_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v_x_268_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_fvarId_282_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v_userName_283_);
lean_ctor_set(v_reuseFailAlloc_293_, 3, v_type_284_);
lean_ctor_set(v_reuseFailAlloc_293_, 4, v_value_285_);
lean_ctor_set_uint8(v_reuseFailAlloc_293_, sizeof(void*)*5, v_nondep_286_);
lean_ctor_set_uint8(v_reuseFailAlloc_293_, sizeof(void*)*5 + 1, v_kind_287_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
return v___x_292_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_fvarId(lean_object* v_x_296_){
_start:
{
lean_object* v_fvarId_297_; 
v_fvarId_297_ = lean_ctor_get(v_x_296_, 1);
lean_inc(v_fvarId_297_);
return v_fvarId_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_fvarId___boxed(lean_object* v_x_298_){
_start:
{
lean_object* v_res_299_; 
v_res_299_ = l_Lean_LocalDecl_fvarId(v_x_298_);
lean_dec_ref(v_x_298_);
return v_res_299_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_userName(lean_object* v_x_300_){
_start:
{
lean_object* v_userName_301_; 
v_userName_301_ = lean_ctor_get(v_x_300_, 2);
lean_inc(v_userName_301_);
return v_userName_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_userName___boxed(lean_object* v_x_302_){
_start:
{
lean_object* v_res_303_; 
v_res_303_ = l_Lean_LocalDecl_userName(v_x_302_);
lean_dec_ref(v_x_302_);
return v_res_303_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_type(lean_object* v_x_304_){
_start:
{
lean_object* v_type_305_; 
v_type_305_ = lean_ctor_get(v_x_304_, 3);
lean_inc_ref(v_type_305_);
return v_type_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_type___boxed(lean_object* v_x_306_){
_start:
{
lean_object* v_res_307_; 
v_res_307_ = l_Lean_LocalDecl_type(v_x_306_);
lean_dec_ref(v_x_306_);
return v_res_307_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setType(lean_object* v_x_308_, lean_object* v_x_309_){
_start:
{
if (lean_obj_tag(v_x_308_) == 0)
{
lean_object* v_index_310_; lean_object* v_fvarId_311_; lean_object* v_userName_312_; uint8_t v_bi_313_; uint8_t v_kind_314_; lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_321_; 
v_index_310_ = lean_ctor_get(v_x_308_, 0);
v_fvarId_311_ = lean_ctor_get(v_x_308_, 1);
v_userName_312_ = lean_ctor_get(v_x_308_, 2);
v_bi_313_ = lean_ctor_get_uint8(v_x_308_, sizeof(void*)*4);
v_kind_314_ = lean_ctor_get_uint8(v_x_308_, sizeof(void*)*4 + 1);
v_isSharedCheck_321_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_321_ == 0)
{
lean_object* v_unused_322_; 
v_unused_322_ = lean_ctor_get(v_x_308_, 3);
lean_dec(v_unused_322_);
v___x_316_ = v_x_308_;
v_isShared_317_ = v_isSharedCheck_321_;
goto v_resetjp_315_;
}
else
{
lean_inc(v_userName_312_);
lean_inc(v_fvarId_311_);
lean_inc(v_index_310_);
lean_dec(v_x_308_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_321_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_319_; 
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 3, v_x_309_);
v___x_319_ = v___x_316_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v_index_310_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v_fvarId_311_);
lean_ctor_set(v_reuseFailAlloc_320_, 2, v_userName_312_);
lean_ctor_set(v_reuseFailAlloc_320_, 3, v_x_309_);
lean_ctor_set_uint8(v_reuseFailAlloc_320_, sizeof(void*)*4, v_bi_313_);
lean_ctor_set_uint8(v_reuseFailAlloc_320_, sizeof(void*)*4 + 1, v_kind_314_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
}
else
{
lean_object* v_index_323_; lean_object* v_fvarId_324_; lean_object* v_userName_325_; lean_object* v_value_326_; uint8_t v_nondep_327_; uint8_t v_kind_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_335_; 
v_index_323_ = lean_ctor_get(v_x_308_, 0);
v_fvarId_324_ = lean_ctor_get(v_x_308_, 1);
v_userName_325_ = lean_ctor_get(v_x_308_, 2);
v_value_326_ = lean_ctor_get(v_x_308_, 4);
v_nondep_327_ = lean_ctor_get_uint8(v_x_308_, sizeof(void*)*5);
v_kind_328_ = lean_ctor_get_uint8(v_x_308_, sizeof(void*)*5 + 1);
v_isSharedCheck_335_ = !lean_is_exclusive(v_x_308_);
if (v_isSharedCheck_335_ == 0)
{
lean_object* v_unused_336_; 
v_unused_336_ = lean_ctor_get(v_x_308_, 3);
lean_dec(v_unused_336_);
v___x_330_ = v_x_308_;
v_isShared_331_ = v_isSharedCheck_335_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_value_326_);
lean_inc(v_userName_325_);
lean_inc(v_fvarId_324_);
lean_inc(v_index_323_);
lean_dec(v_x_308_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_335_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_333_; 
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 3, v_x_309_);
v___x_333_ = v___x_330_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_index_323_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_fvarId_324_);
lean_ctor_set(v_reuseFailAlloc_334_, 2, v_userName_325_);
lean_ctor_set(v_reuseFailAlloc_334_, 3, v_x_309_);
lean_ctor_set(v_reuseFailAlloc_334_, 4, v_value_326_);
lean_ctor_set_uint8(v_reuseFailAlloc_334_, sizeof(void*)*5, v_nondep_327_);
lean_ctor_set_uint8(v_reuseFailAlloc_334_, sizeof(void*)*5 + 1, v_kind_328_);
v___x_333_ = v_reuseFailAlloc_334_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
return v___x_333_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_binderInfo(lean_object* v_x_337_){
_start:
{
if (lean_obj_tag(v_x_337_) == 0)
{
uint8_t v_bi_338_; 
v_bi_338_ = lean_ctor_get_uint8(v_x_337_, sizeof(void*)*4);
return v_bi_338_;
}
else
{
uint8_t v___x_339_; 
v___x_339_ = 0;
return v___x_339_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_binderInfo___boxed(lean_object* v_x_340_){
_start:
{
uint8_t v_res_341_; lean_object* v_r_342_; 
v_res_341_ = l_Lean_LocalDecl_binderInfo(v_x_340_);
lean_dec_ref(v_x_340_);
v_r_342_ = lean_box(v_res_341_);
return v_r_342_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_kind(lean_object* v_x_343_){
_start:
{
if (lean_obj_tag(v_x_343_) == 0)
{
uint8_t v_kind_344_; 
v_kind_344_ = lean_ctor_get_uint8(v_x_343_, sizeof(void*)*4 + 1);
return v_kind_344_;
}
else
{
uint8_t v_kind_345_; 
v_kind_345_ = lean_ctor_get_uint8(v_x_343_, sizeof(void*)*5 + 1);
return v_kind_345_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_kind___boxed(lean_object* v_x_346_){
_start:
{
uint8_t v_res_347_; lean_object* v_r_348_; 
v_res_347_ = l_Lean_LocalDecl_kind(v_x_346_);
lean_dec_ref(v_x_346_);
v_r_348_ = lean_box(v_res_347_);
return v_r_348_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object* v_d_349_){
_start:
{
uint8_t v___y_351_; 
if (lean_obj_tag(v_d_349_) == 0)
{
uint8_t v_kind_356_; 
v_kind_356_ = lean_ctor_get_uint8(v_d_349_, sizeof(void*)*4 + 1);
v___y_351_ = v_kind_356_;
goto v___jp_350_;
}
else
{
uint8_t v_kind_357_; 
v_kind_357_ = lean_ctor_get_uint8(v_d_349_, sizeof(void*)*5 + 1);
v___y_351_ = v_kind_357_;
goto v___jp_350_;
}
v___jp_350_:
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; uint8_t v___x_355_; 
v___x_352_ = lean_box(v___y_351_);
v___x_353_ = lean_obj_tag_nat(v___x_352_);
lean_dec(v___x_352_);
v___x_354_ = lean_unsigned_to_nat(2u);
v___x_355_ = lean_nat_dec_eq(v___x_353_, v___x_354_);
return v___x_355_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isAuxDecl___boxed(lean_object* v_d_358_){
_start:
{
uint8_t v_res_359_; lean_object* v_r_360_; 
v_res_359_ = l_Lean_LocalDecl_isAuxDecl(v_d_358_);
lean_dec_ref(v_d_358_);
v_r_360_ = lean_box(v_res_359_);
return v_r_360_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object* v_d_361_){
_start:
{
uint8_t v___y_363_; 
if (lean_obj_tag(v_d_361_) == 0)
{
uint8_t v_kind_370_; 
v_kind_370_ = lean_ctor_get_uint8(v_d_361_, sizeof(void*)*4 + 1);
v___y_363_ = v_kind_370_;
goto v___jp_362_;
}
else
{
uint8_t v_kind_371_; 
v_kind_371_ = lean_ctor_get_uint8(v_d_361_, sizeof(void*)*5 + 1);
v___y_363_ = v_kind_371_;
goto v___jp_362_;
}
v___jp_362_:
{
lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; uint8_t v___x_367_; 
v___x_364_ = lean_box(v___y_363_);
v___x_365_ = lean_obj_tag_nat(v___x_364_);
lean_dec(v___x_364_);
v___x_366_ = lean_unsigned_to_nat(0u);
v___x_367_ = lean_nat_dec_eq(v___x_365_, v___x_366_);
if (v___x_367_ == 0)
{
uint8_t v___x_368_; 
v___x_368_ = 1;
return v___x_368_;
}
else
{
uint8_t v___x_369_; 
v___x_369_ = 0;
return v___x_369_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isImplementationDetail___boxed(lean_object* v_d_372_){
_start:
{
uint8_t v_res_373_; lean_object* v_r_374_; 
v_res_373_ = l_Lean_LocalDecl_isImplementationDetail(v_d_372_);
lean_dec_ref(v_d_372_);
v_r_374_ = lean_box(v_res_373_);
return v_r_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value_x3f(lean_object* v_x_375_, uint8_t v_x_376_){
_start:
{
if (lean_obj_tag(v_x_375_) == 1)
{
uint8_t v_nondep_377_; 
v_nondep_377_ = lean_ctor_get_uint8(v_x_375_, sizeof(void*)*5);
if (v_nondep_377_ == 0)
{
lean_object* v_value_378_; lean_object* v___x_379_; 
v_value_378_ = lean_ctor_get(v_x_375_, 4);
lean_inc_ref(v_value_378_);
v___x_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_379_, 0, v_value_378_);
return v___x_379_;
}
else
{
if (v_x_376_ == 1)
{
lean_object* v_value_380_; lean_object* v___x_381_; 
v_value_380_ = lean_ctor_get(v_x_375_, 4);
lean_inc_ref(v_value_380_);
v___x_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_381_, 0, v_value_380_);
return v___x_381_;
}
else
{
lean_object* v___x_382_; 
v___x_382_ = lean_box(0);
return v___x_382_;
}
}
}
else
{
lean_object* v___x_383_; 
v___x_383_ = lean_box(0);
return v___x_383_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value_x3f___boxed(lean_object* v_x_384_, lean_object* v_x_385_){
_start:
{
uint8_t v_x_47__boxed_386_; lean_object* v_res_387_; 
v_x_47__boxed_386_ = lean_unbox(v_x_385_);
v_res_387_ = l_Lean_LocalDecl_value_x3f(v_x_384_, v_x_47__boxed_386_);
lean_dec_ref(v_x_384_);
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_LocalDecl_value_spec__0(lean_object* v_msg_388_){
_start:
{
lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_389_ = l_Lean_instInhabitedExpr;
v___x_390_ = lean_panic_fn_borrowed(v___x_389_, v_msg_388_);
return v___x_390_;
}
}
static lean_object* _init_l_Lean_LocalDecl_value___closed__3(void){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_394_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__2));
v___x_395_ = lean_unsigned_to_nat(54u);
v___x_396_ = lean_unsigned_to_nat(184u);
v___x_397_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__1));
v___x_398_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_399_ = l_mkPanicMessageWithDecl(v___x_398_, v___x_397_, v___x_396_, v___x_395_, v___x_394_);
return v___x_399_;
}
}
static lean_object* _init_l_Lean_LocalDecl_value___closed__5(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_401_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__4));
v___x_402_ = lean_unsigned_to_nat(54u);
v___x_403_ = lean_unsigned_to_nat(187u);
v___x_404_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__1));
v___x_405_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_406_ = l_mkPanicMessageWithDecl(v___x_405_, v___x_404_, v___x_403_, v___x_402_, v___x_401_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value(lean_object* v_x_407_, uint8_t v_x_408_){
_start:
{
if (lean_obj_tag(v_x_407_) == 0)
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = lean_obj_once(&l_Lean_LocalDecl_value___closed__3, &l_Lean_LocalDecl_value___closed__3_once, _init_l_Lean_LocalDecl_value___closed__3);
v___x_410_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_409_);
return v___x_410_;
}
else
{
uint8_t v_nondep_411_; 
v_nondep_411_ = lean_ctor_get_uint8(v_x_407_, sizeof(void*)*5);
if (v_nondep_411_ == 0)
{
lean_object* v_value_412_; 
v_value_412_ = lean_ctor_get(v_x_407_, 4);
lean_inc_ref(v_value_412_);
return v_value_412_;
}
else
{
if (v_x_408_ == 0)
{
lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_413_ = lean_obj_once(&l_Lean_LocalDecl_value___closed__5, &l_Lean_LocalDecl_value___closed__5_once, _init_l_Lean_LocalDecl_value___closed__5);
v___x_414_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_413_);
return v___x_414_;
}
else
{
lean_object* v_value_415_; 
v_value_415_ = lean_ctor_get(v_x_407_, 4);
lean_inc_ref(v_value_415_);
return v_value_415_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_value___boxed(lean_object* v_x_416_, lean_object* v_x_417_){
_start:
{
uint8_t v_x_143__boxed_418_; lean_object* v_res_419_; 
v_x_143__boxed_418_ = lean_unbox(v_x_417_);
v_res_419_ = l_Lean_LocalDecl_value(v_x_416_, v_x_143__boxed_418_);
lean_dec_ref(v_x_416_);
return v_res_419_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_hasValue(lean_object* v_x_420_, uint8_t v_x_421_){
_start:
{
if (lean_obj_tag(v_x_420_) == 0)
{
uint8_t v___x_422_; 
v___x_422_ = 0;
return v___x_422_;
}
else
{
uint8_t v_nondep_423_; 
v_nondep_423_ = lean_ctor_get_uint8(v_x_420_, sizeof(void*)*5);
if (v_nondep_423_ == 0)
{
uint8_t v___x_424_; 
v___x_424_ = 1;
return v___x_424_;
}
else
{
return v_x_421_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_hasValue___boxed(lean_object* v_x_425_, lean_object* v_x_426_){
_start:
{
uint8_t v_x_72__boxed_427_; uint8_t v_res_428_; lean_object* v_r_429_; 
v_x_72__boxed_427_ = lean_unbox(v_x_426_);
v_res_428_ = l_Lean_LocalDecl_hasValue(v_x_425_, v_x_72__boxed_427_);
lean_dec_ref(v_x_425_);
v_r_429_ = lean_box(v_res_428_);
return v_r_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setValue(lean_object* v_x_430_, lean_object* v_x_431_){
_start:
{
if (lean_obj_tag(v_x_430_) == 1)
{
lean_object* v_index_432_; lean_object* v_fvarId_433_; lean_object* v_userName_434_; lean_object* v_type_435_; uint8_t v_nondep_436_; uint8_t v_kind_437_; lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_444_; 
v_index_432_ = lean_ctor_get(v_x_430_, 0);
v_fvarId_433_ = lean_ctor_get(v_x_430_, 1);
v_userName_434_ = lean_ctor_get(v_x_430_, 2);
v_type_435_ = lean_ctor_get(v_x_430_, 3);
v_nondep_436_ = lean_ctor_get_uint8(v_x_430_, sizeof(void*)*5);
v_kind_437_ = lean_ctor_get_uint8(v_x_430_, sizeof(void*)*5 + 1);
v_isSharedCheck_444_ = !lean_is_exclusive(v_x_430_);
if (v_isSharedCheck_444_ == 0)
{
lean_object* v_unused_445_; 
v_unused_445_ = lean_ctor_get(v_x_430_, 4);
lean_dec(v_unused_445_);
v___x_439_ = v_x_430_;
v_isShared_440_ = v_isSharedCheck_444_;
goto v_resetjp_438_;
}
else
{
lean_inc(v_type_435_);
lean_inc(v_userName_434_);
lean_inc(v_fvarId_433_);
lean_inc(v_index_432_);
lean_dec(v_x_430_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_444_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
lean_object* v___x_442_; 
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 4, v_x_431_);
v___x_442_ = v___x_439_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_index_432_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v_fvarId_433_);
lean_ctor_set(v_reuseFailAlloc_443_, 2, v_userName_434_);
lean_ctor_set(v_reuseFailAlloc_443_, 3, v_type_435_);
lean_ctor_set(v_reuseFailAlloc_443_, 4, v_x_431_);
lean_ctor_set_uint8(v_reuseFailAlloc_443_, sizeof(void*)*5, v_nondep_436_);
lean_ctor_set_uint8(v_reuseFailAlloc_443_, sizeof(void*)*5 + 1, v_kind_437_);
v___x_442_ = v_reuseFailAlloc_443_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
return v___x_442_;
}
}
}
else
{
lean_dec_ref(v_x_431_);
return v_x_430_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setNondep(lean_object* v_x_446_, uint8_t v_x_447_){
_start:
{
if (lean_obj_tag(v_x_446_) == 1)
{
lean_object* v_index_448_; lean_object* v_fvarId_449_; lean_object* v_userName_450_; lean_object* v_type_451_; lean_object* v_value_452_; uint8_t v_kind_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_460_; 
v_index_448_ = lean_ctor_get(v_x_446_, 0);
v_fvarId_449_ = lean_ctor_get(v_x_446_, 1);
v_userName_450_ = lean_ctor_get(v_x_446_, 2);
v_type_451_ = lean_ctor_get(v_x_446_, 3);
v_value_452_ = lean_ctor_get(v_x_446_, 4);
v_kind_453_ = lean_ctor_get_uint8(v_x_446_, sizeof(void*)*5 + 1);
v_isSharedCheck_460_ = !lean_is_exclusive(v_x_446_);
if (v_isSharedCheck_460_ == 0)
{
v___x_455_ = v_x_446_;
v_isShared_456_ = v_isSharedCheck_460_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_value_452_);
lean_inc(v_type_451_);
lean_inc(v_userName_450_);
lean_inc(v_fvarId_449_);
lean_inc(v_index_448_);
lean_dec(v_x_446_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_460_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v___x_458_; 
if (v_isShared_456_ == 0)
{
v___x_458_ = v___x_455_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v_index_448_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v_fvarId_449_);
lean_ctor_set(v_reuseFailAlloc_459_, 2, v_userName_450_);
lean_ctor_set(v_reuseFailAlloc_459_, 3, v_type_451_);
lean_ctor_set(v_reuseFailAlloc_459_, 4, v_value_452_);
lean_ctor_set_uint8(v_reuseFailAlloc_459_, sizeof(void*)*5 + 1, v_kind_453_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
lean_ctor_set_uint8(v___x_458_, sizeof(void*)*5, v_x_447_);
return v___x_458_;
}
}
}
else
{
return v_x_446_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setNondep___boxed(lean_object* v_x_461_, lean_object* v_x_462_){
_start:
{
uint8_t v_x_23__boxed_463_; lean_object* v_res_464_; 
v_x_23__boxed_463_ = lean_unbox(v_x_462_);
v_res_464_ = l_Lean_LocalDecl_setNondep(v_x_461_, v_x_23__boxed_463_);
return v_res_464_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_isNondep(lean_object* v_x_465_){
_start:
{
if (lean_obj_tag(v_x_465_) == 1)
{
uint8_t v_nondep_466_; 
v_nondep_466_ = lean_ctor_get_uint8(v_x_465_, sizeof(void*)*5);
return v_nondep_466_;
}
else
{
uint8_t v___x_467_; 
v___x_467_ = 0;
return v___x_467_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_isNondep___boxed(lean_object* v_x_468_){
_start:
{
uint8_t v_res_469_; lean_object* v_r_470_; 
v_res_469_ = l_Lean_LocalDecl_isNondep(v_x_468_);
lean_dec_ref(v_x_468_);
v_r_470_ = lean_box(v_res_469_);
return v_r_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setUserName(lean_object* v_x_471_, lean_object* v_x_472_){
_start:
{
if (lean_obj_tag(v_x_471_) == 0)
{
lean_object* v_index_473_; lean_object* v_fvarId_474_; lean_object* v_type_475_; uint8_t v_bi_476_; uint8_t v_kind_477_; lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_484_; 
v_index_473_ = lean_ctor_get(v_x_471_, 0);
v_fvarId_474_ = lean_ctor_get(v_x_471_, 1);
v_type_475_ = lean_ctor_get(v_x_471_, 3);
v_bi_476_ = lean_ctor_get_uint8(v_x_471_, sizeof(void*)*4);
v_kind_477_ = lean_ctor_get_uint8(v_x_471_, sizeof(void*)*4 + 1);
v_isSharedCheck_484_ = !lean_is_exclusive(v_x_471_);
if (v_isSharedCheck_484_ == 0)
{
lean_object* v_unused_485_; 
v_unused_485_ = lean_ctor_get(v_x_471_, 2);
lean_dec(v_unused_485_);
v___x_479_ = v_x_471_;
v_isShared_480_ = v_isSharedCheck_484_;
goto v_resetjp_478_;
}
else
{
lean_inc(v_type_475_);
lean_inc(v_fvarId_474_);
lean_inc(v_index_473_);
lean_dec(v_x_471_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_484_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
lean_object* v___x_482_; 
if (v_isShared_480_ == 0)
{
lean_ctor_set(v___x_479_, 2, v_x_472_);
v___x_482_ = v___x_479_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v_index_473_);
lean_ctor_set(v_reuseFailAlloc_483_, 1, v_fvarId_474_);
lean_ctor_set(v_reuseFailAlloc_483_, 2, v_x_472_);
lean_ctor_set(v_reuseFailAlloc_483_, 3, v_type_475_);
lean_ctor_set_uint8(v_reuseFailAlloc_483_, sizeof(void*)*4, v_bi_476_);
lean_ctor_set_uint8(v_reuseFailAlloc_483_, sizeof(void*)*4 + 1, v_kind_477_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
return v___x_482_;
}
}
}
else
{
lean_object* v_index_486_; lean_object* v_fvarId_487_; lean_object* v_type_488_; lean_object* v_value_489_; uint8_t v_nondep_490_; uint8_t v_kind_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_498_; 
v_index_486_ = lean_ctor_get(v_x_471_, 0);
v_fvarId_487_ = lean_ctor_get(v_x_471_, 1);
v_type_488_ = lean_ctor_get(v_x_471_, 3);
v_value_489_ = lean_ctor_get(v_x_471_, 4);
v_nondep_490_ = lean_ctor_get_uint8(v_x_471_, sizeof(void*)*5);
v_kind_491_ = lean_ctor_get_uint8(v_x_471_, sizeof(void*)*5 + 1);
v_isSharedCheck_498_ = !lean_is_exclusive(v_x_471_);
if (v_isSharedCheck_498_ == 0)
{
lean_object* v_unused_499_; 
v_unused_499_ = lean_ctor_get(v_x_471_, 2);
lean_dec(v_unused_499_);
v___x_493_ = v_x_471_;
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_value_489_);
lean_inc(v_type_488_);
lean_inc(v_fvarId_487_);
lean_inc(v_index_486_);
lean_dec(v_x_471_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_496_; 
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 2, v_x_472_);
v___x_496_ = v___x_493_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_index_486_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_fvarId_487_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_x_472_);
lean_ctor_set(v_reuseFailAlloc_497_, 3, v_type_488_);
lean_ctor_set(v_reuseFailAlloc_497_, 4, v_value_489_);
lean_ctor_set_uint8(v_reuseFailAlloc_497_, sizeof(void*)*5, v_nondep_490_);
lean_ctor_set_uint8(v_reuseFailAlloc_497_, sizeof(void*)*5 + 1, v_kind_491_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
return v___x_496_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(lean_object* v_msg_500_){
_start:
{
lean_object* v___x_501_; lean_object* v___x_502_; 
v___x_501_ = l_Lean_instInhabitedLocalDecl_default;
v___x_502_ = lean_panic_fn_borrowed(v___x_501_, v_msg_500_);
return v___x_502_;
}
}
static lean_object* _init_l_Lean_LocalDecl_setBinderInfo___closed__2(void){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_505_ = ((lean_object*)(l_Lean_LocalDecl_setBinderInfo___closed__1));
v___x_506_ = lean_unsigned_to_nat(38u);
v___x_507_ = lean_unsigned_to_nat(249u);
v___x_508_ = ((lean_object*)(l_Lean_LocalDecl_setBinderInfo___closed__0));
v___x_509_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_510_ = l_mkPanicMessageWithDecl(v___x_509_, v___x_508_, v___x_507_, v___x_506_, v___x_505_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setBinderInfo(lean_object* v_x_511_, uint8_t v_x_512_){
_start:
{
if (lean_obj_tag(v_x_511_) == 0)
{
lean_object* v_index_513_; lean_object* v_fvarId_514_; lean_object* v_userName_515_; lean_object* v_type_516_; uint8_t v_kind_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_524_; 
v_index_513_ = lean_ctor_get(v_x_511_, 0);
v_fvarId_514_ = lean_ctor_get(v_x_511_, 1);
v_userName_515_ = lean_ctor_get(v_x_511_, 2);
v_type_516_ = lean_ctor_get(v_x_511_, 3);
v_kind_517_ = lean_ctor_get_uint8(v_x_511_, sizeof(void*)*4 + 1);
v_isSharedCheck_524_ = !lean_is_exclusive(v_x_511_);
if (v_isSharedCheck_524_ == 0)
{
v___x_519_ = v_x_511_;
v_isShared_520_ = v_isSharedCheck_524_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_type_516_);
lean_inc(v_userName_515_);
lean_inc(v_fvarId_514_);
lean_inc(v_index_513_);
lean_dec(v_x_511_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_524_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v___x_522_; 
if (v_isShared_520_ == 0)
{
v___x_522_ = v___x_519_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v_index_513_);
lean_ctor_set(v_reuseFailAlloc_523_, 1, v_fvarId_514_);
lean_ctor_set(v_reuseFailAlloc_523_, 2, v_userName_515_);
lean_ctor_set(v_reuseFailAlloc_523_, 3, v_type_516_);
lean_ctor_set_uint8(v_reuseFailAlloc_523_, sizeof(void*)*4 + 1, v_kind_517_);
v___x_522_ = v_reuseFailAlloc_523_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
lean_ctor_set_uint8(v___x_522_, sizeof(void*)*4, v_x_512_);
return v___x_522_;
}
}
}
else
{
lean_object* v___x_525_; lean_object* v___x_526_; 
lean_dec_ref_known(v_x_511_, 5);
v___x_525_ = lean_obj_once(&l_Lean_LocalDecl_setBinderInfo___closed__2, &l_Lean_LocalDecl_setBinderInfo___closed__2_once, _init_l_Lean_LocalDecl_setBinderInfo___closed__2);
v___x_526_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_525_);
return v___x_526_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setBinderInfo___boxed(lean_object* v_x_527_, lean_object* v_x_528_){
_start:
{
uint8_t v_x_84__boxed_529_; lean_object* v_res_530_; 
v_x_84__boxed_529_ = lean_unbox(v_x_528_);
v_res_530_ = l_Lean_LocalDecl_setBinderInfo(v_x_527_, v_x_84__boxed_529_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_toExpr(lean_object* v_decl_531_){
_start:
{
lean_object* v_fvarId_532_; lean_object* v___x_533_; 
v_fvarId_532_ = lean_ctor_get(v_decl_531_, 1);
lean_inc(v_fvarId_532_);
lean_dec_ref(v_decl_531_);
v___x_533_ = l_Lean_mkFVar(v_fvarId_532_);
return v___x_533_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalDecl_hasExprMVar(lean_object* v_x_534_){
_start:
{
if (lean_obj_tag(v_x_534_) == 0)
{
lean_object* v_type_535_; uint8_t v___x_536_; 
v_type_535_ = lean_ctor_get(v_x_534_, 3);
v___x_536_ = l_Lean_Expr_hasExprMVar(v_type_535_);
return v___x_536_;
}
else
{
lean_object* v_type_537_; lean_object* v_value_538_; uint8_t v___x_539_; 
v_type_537_ = lean_ctor_get(v_x_534_, 3);
v_value_538_ = lean_ctor_get(v_x_534_, 4);
v___x_539_ = l_Lean_Expr_hasExprMVar(v_type_537_);
if (v___x_539_ == 0)
{
uint8_t v___x_540_; 
v___x_540_ = l_Lean_Expr_hasExprMVar(v_value_538_);
return v___x_540_;
}
else
{
return v___x_539_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_hasExprMVar___boxed(lean_object* v_x_541_){
_start:
{
uint8_t v_res_542_; lean_object* v_r_543_; 
v_res_542_ = l_Lean_LocalDecl_hasExprMVar(v_x_541_);
lean_dec_ref(v_x_541_);
v_r_543_ = lean_box(v_res_542_);
return v_r_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setKind(lean_object* v_x_544_, uint8_t v_x_545_){
_start:
{
if (lean_obj_tag(v_x_544_) == 0)
{
lean_object* v_index_546_; lean_object* v_fvarId_547_; lean_object* v_userName_548_; lean_object* v_type_549_; uint8_t v_bi_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_557_; 
v_index_546_ = lean_ctor_get(v_x_544_, 0);
v_fvarId_547_ = lean_ctor_get(v_x_544_, 1);
v_userName_548_ = lean_ctor_get(v_x_544_, 2);
v_type_549_ = lean_ctor_get(v_x_544_, 3);
v_bi_550_ = lean_ctor_get_uint8(v_x_544_, sizeof(void*)*4);
v_isSharedCheck_557_ = !lean_is_exclusive(v_x_544_);
if (v_isSharedCheck_557_ == 0)
{
v___x_552_ = v_x_544_;
v_isShared_553_ = v_isSharedCheck_557_;
goto v_resetjp_551_;
}
else
{
lean_inc(v_type_549_);
lean_inc(v_userName_548_);
lean_inc(v_fvarId_547_);
lean_inc(v_index_546_);
lean_dec(v_x_544_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_557_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v___x_555_; 
if (v_isShared_553_ == 0)
{
v___x_555_ = v___x_552_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v_index_546_);
lean_ctor_set(v_reuseFailAlloc_556_, 1, v_fvarId_547_);
lean_ctor_set(v_reuseFailAlloc_556_, 2, v_userName_548_);
lean_ctor_set(v_reuseFailAlloc_556_, 3, v_type_549_);
lean_ctor_set_uint8(v_reuseFailAlloc_556_, sizeof(void*)*4, v_bi_550_);
v___x_555_ = v_reuseFailAlloc_556_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
lean_ctor_set_uint8(v___x_555_, sizeof(void*)*4 + 1, v_x_545_);
return v___x_555_;
}
}
}
else
{
lean_object* v_index_558_; lean_object* v_fvarId_559_; lean_object* v_userName_560_; lean_object* v_type_561_; lean_object* v_value_562_; uint8_t v_nondep_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_570_; 
v_index_558_ = lean_ctor_get(v_x_544_, 0);
v_fvarId_559_ = lean_ctor_get(v_x_544_, 1);
v_userName_560_ = lean_ctor_get(v_x_544_, 2);
v_type_561_ = lean_ctor_get(v_x_544_, 3);
v_value_562_ = lean_ctor_get(v_x_544_, 4);
v_nondep_563_ = lean_ctor_get_uint8(v_x_544_, sizeof(void*)*5);
v_isSharedCheck_570_ = !lean_is_exclusive(v_x_544_);
if (v_isSharedCheck_570_ == 0)
{
v___x_565_ = v_x_544_;
v_isShared_566_ = v_isSharedCheck_570_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_value_562_);
lean_inc(v_type_561_);
lean_inc(v_userName_560_);
lean_inc(v_fvarId_559_);
lean_inc(v_index_558_);
lean_dec(v_x_544_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_570_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___x_568_; 
if (v_isShared_566_ == 0)
{
v___x_568_ = v___x_565_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_index_558_);
lean_ctor_set(v_reuseFailAlloc_569_, 1, v_fvarId_559_);
lean_ctor_set(v_reuseFailAlloc_569_, 2, v_userName_560_);
lean_ctor_set(v_reuseFailAlloc_569_, 3, v_type_561_);
lean_ctor_set(v_reuseFailAlloc_569_, 4, v_value_562_);
lean_ctor_set_uint8(v_reuseFailAlloc_569_, sizeof(void*)*5, v_nondep_563_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
lean_ctor_set_uint8(v___x_568_, sizeof(void*)*5 + 1, v_x_545_);
return v___x_568_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_setKind___boxed(lean_object* v_x_571_, lean_object* v_x_572_){
_start:
{
uint8_t v_x_31__boxed_573_; lean_object* v_res_574_; 
v_x_31__boxed_573_ = lean_unbox(v_x_572_);
v_res_574_ = l_Lean_LocalDecl_setKind(v_x_571_, v_x_31__boxed_573_);
return v_res_574_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default___closed__0(void){
_start:
{
lean_object* v___x_575_; 
v___x_575_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_575_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default___closed__1(void){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_576_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__0, &l_Lean_instInhabitedLocalContext_default___closed__0_once, _init_l_Lean_instInhabitedLocalContext_default___closed__0);
v___x_577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_577_, 0, v___x_576_);
return v___x_577_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default___closed__2(void){
_start:
{
lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; 
v___x_578_ = lean_unsigned_to_nat(32u);
v___x_579_ = lean_mk_empty_array_with_capacity(v___x_578_);
v___x_580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_580_, 0, v___x_579_);
return v___x_580_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default___closed__3(void){
_start:
{
size_t v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_581_ = ((size_t)5ULL);
v___x_582_ = lean_unsigned_to_nat(0u);
v___x_583_ = lean_unsigned_to_nat(32u);
v___x_584_ = lean_mk_empty_array_with_capacity(v___x_583_);
v___x_585_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__2, &l_Lean_instInhabitedLocalContext_default___closed__2_once, _init_l_Lean_instInhabitedLocalContext_default___closed__2);
v___x_586_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_586_, 0, v___x_585_);
lean_ctor_set(v___x_586_, 1, v___x_584_);
lean_ctor_set(v___x_586_, 2, v___x_582_);
lean_ctor_set(v___x_586_, 3, v___x_582_);
lean_ctor_set_usize(v___x_586_, 4, v___x_581_);
return v___x_586_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default___closed__4(void){
_start:
{
lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_587_ = lean_box(1);
v___x_588_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__3, &l_Lean_instInhabitedLocalContext_default___closed__3_once, _init_l_Lean_instInhabitedLocalContext_default___closed__3);
v___x_589_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__1, &l_Lean_instInhabitedLocalContext_default___closed__1_once, _init_l_Lean_instInhabitedLocalContext_default___closed__1);
v___x_590_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_590_, 0, v___x_589_);
lean_ctor_set(v___x_590_, 1, v___x_588_);
lean_ctor_set(v___x_590_, 2, v___x_587_);
return v___x_590_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext_default(void){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__4, &l_Lean_instInhabitedLocalContext_default___closed__4_once, _init_l_Lean_instInhabitedLocalContext_default___closed__4);
return v___x_591_;
}
}
static lean_object* _init_l_Lean_instInhabitedLocalContext(void){
_start:
{
lean_object* v___x_592_; 
v___x_592_ = l_Lean_instInhabitedLocalContext_default;
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkEmpty___redArg(){
_start:
{
lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_594_ = lean_unsigned_to_nat(32u);
v___x_595_ = lean_mk_empty_array_with_capacity(v___x_594_);
lean_dec_ref(v___x_595_);
v___x_596_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__4, &l_Lean_instInhabitedLocalContext_default___closed__4_once, _init_l_Lean_instInhabitedLocalContext_default___closed__4);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkEmpty___redArg___boxed(lean_object* v___dummy_597_){
_start:
{
lean_object* v_res_598_; 
v_res_598_ = l_Lean_LocalContext_mkEmpty___redArg();
return v_res_598_;
}
}
static lean_object* _init_l_Lean_LocalContext_mkEmpty___closed__0(void){
_start:
{
lean_object* v___x_599_; 
v___x_599_ = l_Lean_LocalContext_mkEmpty___redArg();
return v___x_599_;
}
}
LEAN_EXPORT lean_object* lean_mk_empty_local_ctx(lean_object* v_x_600_){
_start:
{
lean_object* v___x_601_; 
v___x_601_ = lean_obj_once(&l_Lean_LocalContext_mkEmpty___closed__0, &l_Lean_LocalContext_mkEmpty___closed__0_once, _init_l_Lean_LocalContext_mkEmpty___closed__0);
return v___x_601_;
}
}
static lean_object* _init_l_Lean_LocalContext_empty(void){
_start:
{
lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
v___x_602_ = lean_unsigned_to_nat(32u);
v___x_603_ = lean_mk_empty_array_with_capacity(v___x_602_);
lean_dec_ref(v___x_603_);
v___x_604_ = lean_obj_once(&l_Lean_instInhabitedLocalContext_default___closed__4, &l_Lean_instInhabitedLocalContext_default___closed__4_once, _init_l_Lean_instInhabitedLocalContext_default___closed__4);
return v___x_604_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___redArg(lean_object* v_x_605_){
_start:
{
uint8_t v___x_606_; 
v___x_606_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___redArg___boxed(lean_object* v_x_607_){
_start:
{
uint8_t v_res_608_; lean_object* v_r_609_; 
v_res_608_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___redArg(v_x_607_);
lean_dec_ref(v_x_607_);
v_r_609_ = lean_box(v_res_608_);
return v_r_609_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0(lean_object* v_00_u03b2_610_, lean_object* v_x_611_){
_start:
{
uint8_t v___x_612_; 
v___x_612_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_611_);
return v___x_612_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0___boxed(lean_object* v_00_u03b2_613_, lean_object* v_x_614_){
_start:
{
uint8_t v_res_615_; lean_object* v_r_616_; 
v_res_615_ = l_Lean_PersistentHashMap_isEmpty___at___00Lean_LocalContext_isEmpty_spec__0(v_00_u03b2_613_, v_x_614_);
lean_dec_ref(v_x_614_);
v_r_616_ = lean_box(v_res_615_);
return v_r_616_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isEmpty(lean_object* v_lctx_617_){
_start:
{
lean_object* v_fvarIdToDecl_618_; uint8_t v___x_619_; 
v_fvarIdToDecl_618_ = lean_ctor_get(v_lctx_617_, 0);
v___x_619_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_fvarIdToDecl_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isEmpty___boxed(lean_object* v_lctx_620_){
_start:
{
uint8_t v_res_621_; lean_object* v_r_622_; 
v_res_621_ = l_Lean_LocalContext_isEmpty(v_lctx_620_);
lean_dec_ref(v_lctx_620_);
v_r_622_ = lean_box(v_res_621_);
return v_r_622_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_623_, lean_object* v_x_624_, lean_object* v_x_625_, lean_object* v_x_626_){
_start:
{
lean_object* v_ks_627_; lean_object* v_vs_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_652_; 
v_ks_627_ = lean_ctor_get(v_x_623_, 0);
v_vs_628_ = lean_ctor_get(v_x_623_, 1);
v_isSharedCheck_652_ = !lean_is_exclusive(v_x_623_);
if (v_isSharedCheck_652_ == 0)
{
v___x_630_ = v_x_623_;
v_isShared_631_ = v_isSharedCheck_652_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_vs_628_);
lean_inc(v_ks_627_);
lean_dec(v_x_623_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_652_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v___x_632_; uint8_t v___x_633_; 
v___x_632_ = lean_array_get_size(v_ks_627_);
v___x_633_ = lean_nat_dec_lt(v_x_624_, v___x_632_);
if (v___x_633_ == 0)
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_637_; 
lean_dec(v_x_624_);
v___x_634_ = lean_array_push(v_ks_627_, v_x_625_);
v___x_635_ = lean_array_push(v_vs_628_, v_x_626_);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 1, v___x_635_);
lean_ctor_set(v___x_630_, 0, v___x_634_);
v___x_637_ = v___x_630_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_634_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v___x_635_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
else
{
lean_object* v_k_x27_639_; uint8_t v___x_640_; 
v_k_x27_639_ = lean_array_fget_borrowed(v_ks_627_, v_x_624_);
v___x_640_ = l_Lean_instBEqFVarId_beq(v_x_625_, v_k_x27_639_);
if (v___x_640_ == 0)
{
lean_object* v___x_642_; 
if (v_isShared_631_ == 0)
{
v___x_642_ = v___x_630_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_ks_627_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v_vs_628_);
v___x_642_ = v_reuseFailAlloc_646_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
lean_object* v___x_643_; lean_object* v___x_644_; 
v___x_643_ = lean_unsigned_to_nat(1u);
v___x_644_ = lean_nat_add(v_x_624_, v___x_643_);
lean_dec(v_x_624_);
v_x_623_ = v___x_642_;
v_x_624_ = v___x_644_;
goto _start;
}
}
else
{
lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_650_; 
v___x_647_ = lean_array_fset(v_ks_627_, v_x_624_, v_x_625_);
v___x_648_ = lean_array_fset(v_vs_628_, v_x_624_, v_x_626_);
lean_dec(v_x_624_);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 1, v___x_648_);
lean_ctor_set(v___x_630_, 0, v___x_647_);
v___x_650_ = v___x_630_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v___x_647_);
lean_ctor_set(v_reuseFailAlloc_651_, 1, v___x_648_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1___redArg(lean_object* v_n_653_, lean_object* v_k_654_, lean_object* v_v_655_){
_start:
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = lean_unsigned_to_nat(0u);
v___x_657_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2___redArg(v_n_653_, v___x_656_, v_k_654_, v_v_655_);
return v___x_657_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(lean_object* v_x_659_, size_t v_x_660_, size_t v_x_661_, lean_object* v_x_662_, lean_object* v_x_663_){
_start:
{
if (lean_obj_tag(v_x_659_) == 0)
{
lean_object* v_es_664_; size_t v___x_665_; size_t v___x_666_; lean_object* v_j_667_; lean_object* v___x_668_; uint8_t v___x_669_; 
v_es_664_ = lean_ctor_get(v_x_659_, 0);
v___x_665_ = ((size_t)31ULL);
v___x_666_ = lean_usize_land(v_x_660_, v___x_665_);
v_j_667_ = lean_usize_to_nat(v___x_666_);
v___x_668_ = lean_array_get_size(v_es_664_);
v___x_669_ = lean_nat_dec_lt(v_j_667_, v___x_668_);
if (v___x_669_ == 0)
{
lean_dec(v_j_667_);
lean_dec(v_x_663_);
lean_dec(v_x_662_);
return v_x_659_;
}
else
{
lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_708_; 
lean_inc_ref(v_es_664_);
v_isSharedCheck_708_ = !lean_is_exclusive(v_x_659_);
if (v_isSharedCheck_708_ == 0)
{
lean_object* v_unused_709_; 
v_unused_709_ = lean_ctor_get(v_x_659_, 0);
lean_dec(v_unused_709_);
v___x_671_ = v_x_659_;
v_isShared_672_ = v_isSharedCheck_708_;
goto v_resetjp_670_;
}
else
{
lean_dec(v_x_659_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_708_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v_v_673_; lean_object* v___x_674_; lean_object* v_xs_x27_675_; lean_object* v___y_677_; 
v_v_673_ = lean_array_fget(v_es_664_, v_j_667_);
v___x_674_ = lean_box(0);
v_xs_x27_675_ = lean_array_fset(v_es_664_, v_j_667_, v___x_674_);
switch(lean_obj_tag(v_v_673_))
{
case 0:
{
lean_object* v_key_682_; lean_object* v_val_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_693_; 
v_key_682_ = lean_ctor_get(v_v_673_, 0);
v_val_683_ = lean_ctor_get(v_v_673_, 1);
v_isSharedCheck_693_ = !lean_is_exclusive(v_v_673_);
if (v_isSharedCheck_693_ == 0)
{
v___x_685_ = v_v_673_;
v_isShared_686_ = v_isSharedCheck_693_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_val_683_);
lean_inc(v_key_682_);
lean_dec(v_v_673_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_693_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
uint8_t v___x_687_; 
v___x_687_ = l_Lean_instBEqFVarId_beq(v_x_662_, v_key_682_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; lean_object* v___x_689_; 
lean_del_object(v___x_685_);
v___x_688_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_682_, v_val_683_, v_x_662_, v_x_663_);
v___x_689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_689_, 0, v___x_688_);
v___y_677_ = v___x_689_;
goto v___jp_676_;
}
else
{
lean_object* v___x_691_; 
lean_dec(v_val_683_);
lean_dec(v_key_682_);
if (v_isShared_686_ == 0)
{
lean_ctor_set(v___x_685_, 1, v_x_663_);
lean_ctor_set(v___x_685_, 0, v_x_662_);
v___x_691_ = v___x_685_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v_x_662_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_x_663_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
v___y_677_ = v___x_691_;
goto v___jp_676_;
}
}
}
}
case 1:
{
lean_object* v_node_694_; lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_706_; 
v_node_694_ = lean_ctor_get(v_v_673_, 0);
v_isSharedCheck_706_ = !lean_is_exclusive(v_v_673_);
if (v_isSharedCheck_706_ == 0)
{
v___x_696_ = v_v_673_;
v_isShared_697_ = v_isSharedCheck_706_;
goto v_resetjp_695_;
}
else
{
lean_inc(v_node_694_);
lean_dec(v_v_673_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_706_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
size_t v___x_698_; size_t v___x_699_; size_t v___x_700_; size_t v___x_701_; lean_object* v___x_702_; lean_object* v___x_704_; 
v___x_698_ = ((size_t)5ULL);
v___x_699_ = lean_usize_shift_right(v_x_660_, v___x_698_);
v___x_700_ = ((size_t)1ULL);
v___x_701_ = lean_usize_add(v_x_661_, v___x_700_);
v___x_702_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_node_694_, v___x_699_, v___x_701_, v_x_662_, v_x_663_);
if (v_isShared_697_ == 0)
{
lean_ctor_set(v___x_696_, 0, v___x_702_);
v___x_704_ = v___x_696_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v___x_702_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
v___y_677_ = v___x_704_;
goto v___jp_676_;
}
}
}
default: 
{
lean_object* v___x_707_; 
v___x_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_707_, 0, v_x_662_);
lean_ctor_set(v___x_707_, 1, v_x_663_);
v___y_677_ = v___x_707_;
goto v___jp_676_;
}
}
v___jp_676_:
{
lean_object* v___x_678_; lean_object* v___x_680_; 
v___x_678_ = lean_array_fset(v_xs_x27_675_, v_j_667_, v___y_677_);
lean_dec(v_j_667_);
if (v_isShared_672_ == 0)
{
lean_ctor_set(v___x_671_, 0, v___x_678_);
v___x_680_ = v___x_671_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v___x_678_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
return v___x_680_;
}
}
}
}
}
else
{
lean_object* v_ks_710_; lean_object* v_vs_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_729_; 
v_ks_710_ = lean_ctor_get(v_x_659_, 0);
v_vs_711_ = lean_ctor_get(v_x_659_, 1);
v_isSharedCheck_729_ = !lean_is_exclusive(v_x_659_);
if (v_isSharedCheck_729_ == 0)
{
v___x_713_ = v_x_659_;
v_isShared_714_ = v_isSharedCheck_729_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_vs_711_);
lean_inc(v_ks_710_);
lean_dec(v_x_659_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_729_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_716_; 
if (v_isShared_714_ == 0)
{
v___x_716_ = v___x_713_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v_ks_710_);
lean_ctor_set(v_reuseFailAlloc_728_, 1, v_vs_711_);
v___x_716_ = v_reuseFailAlloc_728_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
lean_object* v_newNode_717_; size_t v___x_718_; uint8_t v___x_719_; 
v_newNode_717_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1___redArg(v___x_716_, v_x_662_, v_x_663_);
v___x_718_ = ((size_t)7ULL);
v___x_719_ = lean_usize_dec_le(v___x_718_, v_x_661_);
if (v___x_719_ == 0)
{
lean_object* v___x_720_; lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_720_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_717_);
v___x_721_ = lean_unsigned_to_nat(4u);
v___x_722_ = lean_nat_dec_lt(v___x_720_, v___x_721_);
lean_dec(v___x_720_);
if (v___x_722_ == 0)
{
lean_object* v_ks_723_; lean_object* v_vs_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; 
v_ks_723_ = lean_ctor_get(v_newNode_717_, 0);
lean_inc_ref(v_ks_723_);
v_vs_724_ = lean_ctor_get(v_newNode_717_, 1);
lean_inc_ref(v_vs_724_);
lean_dec_ref(v_newNode_717_);
v___x_725_ = lean_unsigned_to_nat(0u);
v___x_726_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___closed__0);
v___x_727_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(v_x_661_, v_ks_723_, v_vs_724_, v___x_725_, v___x_726_);
lean_dec_ref(v_vs_724_);
lean_dec_ref(v_ks_723_);
return v___x_727_;
}
else
{
return v_newNode_717_;
}
}
else
{
return v_newNode_717_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(size_t v_depth_730_, lean_object* v_keys_731_, lean_object* v_vals_732_, lean_object* v_i_733_, lean_object* v_entries_734_){
_start:
{
lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_735_ = lean_array_get_size(v_keys_731_);
v___x_736_ = lean_nat_dec_lt(v_i_733_, v___x_735_);
if (v___x_736_ == 0)
{
lean_dec(v_i_733_);
return v_entries_734_;
}
else
{
lean_object* v_k_737_; lean_object* v_v_738_; uint64_t v___x_739_; size_t v_h_740_; size_t v___x_741_; lean_object* v___x_742_; size_t v___x_743_; size_t v___x_744_; size_t v___x_745_; size_t v_h_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v_k_737_ = lean_array_fget_borrowed(v_keys_731_, v_i_733_);
v_v_738_ = lean_array_fget_borrowed(v_vals_732_, v_i_733_);
v___x_739_ = l_Lean_instHashableFVarId_hash(v_k_737_);
v_h_740_ = lean_uint64_to_usize(v___x_739_);
v___x_741_ = ((size_t)5ULL);
v___x_742_ = lean_unsigned_to_nat(1u);
v___x_743_ = ((size_t)1ULL);
v___x_744_ = lean_usize_sub(v_depth_730_, v___x_743_);
v___x_745_ = lean_usize_mul(v___x_741_, v___x_744_);
v_h_746_ = lean_usize_shift_right(v_h_740_, v___x_745_);
v___x_747_ = lean_nat_add(v_i_733_, v___x_742_);
lean_dec(v_i_733_);
lean_inc(v_v_738_);
lean_inc(v_k_737_);
v___x_748_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_entries_734_, v_h_746_, v_depth_730_, v_k_737_, v_v_738_);
v_i_733_ = v___x_747_;
v_entries_734_ = v___x_748_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_750_, lean_object* v_keys_751_, lean_object* v_vals_752_, lean_object* v_i_753_, lean_object* v_entries_754_){
_start:
{
size_t v_depth_boxed_755_; lean_object* v_res_756_; 
v_depth_boxed_755_ = lean_unbox_usize(v_depth_750_);
lean_dec(v_depth_750_);
v_res_756_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(v_depth_boxed_755_, v_keys_751_, v_vals_752_, v_i_753_, v_entries_754_);
lean_dec_ref(v_vals_752_);
lean_dec_ref(v_keys_751_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg___boxed(lean_object* v_x_757_, lean_object* v_x_758_, lean_object* v_x_759_, lean_object* v_x_760_, lean_object* v_x_761_){
_start:
{
size_t v_x_365__boxed_762_; size_t v_x_366__boxed_763_; lean_object* v_res_764_; 
v_x_365__boxed_762_ = lean_unbox_usize(v_x_758_);
lean_dec(v_x_758_);
v_x_366__boxed_763_ = lean_unbox_usize(v_x_759_);
lean_dec(v_x_759_);
v_res_764_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_x_757_, v_x_365__boxed_762_, v_x_366__boxed_763_, v_x_760_, v_x_761_);
return v_res_764_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(lean_object* v_x_765_, lean_object* v_x_766_, lean_object* v_x_767_){
_start:
{
uint64_t v___x_768_; size_t v___x_769_; size_t v___x_770_; lean_object* v___x_771_; 
v___x_768_ = l_Lean_instHashableFVarId_hash(v_x_766_);
v___x_769_ = lean_uint64_to_usize(v___x_768_);
v___x_770_ = ((size_t)1ULL);
v___x_771_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_x_765_, v___x_769_, v___x_770_, v_x_766_, v_x_767_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object* v_lctx_772_, lean_object* v_fvarId_773_, lean_object* v_userName_774_, lean_object* v_type_775_, uint8_t v_bi_776_, uint8_t v_kind_777_){
_start:
{
lean_object* v_decls_778_; lean_object* v_fvarIdToDecl_779_; lean_object* v_auxDeclToFullName_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_792_; 
v_decls_778_ = lean_ctor_get(v_lctx_772_, 1);
v_fvarIdToDecl_779_ = lean_ctor_get(v_lctx_772_, 0);
v_auxDeclToFullName_780_ = lean_ctor_get(v_lctx_772_, 2);
v_isSharedCheck_792_ = !lean_is_exclusive(v_lctx_772_);
if (v_isSharedCheck_792_ == 0)
{
v___x_782_ = v_lctx_772_;
v_isShared_783_ = v_isSharedCheck_792_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_auxDeclToFullName_780_);
lean_inc(v_decls_778_);
lean_inc(v_fvarIdToDecl_779_);
lean_dec(v_lctx_772_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_792_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
lean_object* v_size_784_; lean_object* v_decl_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_790_; 
v_size_784_ = lean_ctor_get(v_decls_778_, 2);
lean_inc(v_fvarId_773_);
lean_inc(v_size_784_);
v_decl_785_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_decl_785_, 0, v_size_784_);
lean_ctor_set(v_decl_785_, 1, v_fvarId_773_);
lean_ctor_set(v_decl_785_, 2, v_userName_774_);
lean_ctor_set(v_decl_785_, 3, v_type_775_);
lean_ctor_set_uint8(v_decl_785_, sizeof(void*)*4, v_bi_776_);
lean_ctor_set_uint8(v_decl_785_, sizeof(void*)*4 + 1, v_kind_777_);
lean_inc_ref(v_decl_785_);
v___x_786_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_779_, v_fvarId_773_, v_decl_785_);
v___x_787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_787_, 0, v_decl_785_);
v___x_788_ = l_Lean_PersistentArray_push___redArg(v_decls_778_, v___x_787_);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 1, v___x_788_);
lean_ctor_set(v___x_782_, 0, v___x_786_);
v___x_790_ = v___x_782_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_791_, 1, v___x_788_);
lean_ctor_set(v_reuseFailAlloc_791_, 2, v_auxDeclToFullName_780_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
return v___x_790_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLocalDecl___boxed(lean_object* v_lctx_793_, lean_object* v_fvarId_794_, lean_object* v_userName_795_, lean_object* v_type_796_, lean_object* v_bi_797_, lean_object* v_kind_798_){
_start:
{
uint8_t v_bi_boxed_799_; uint8_t v_kind_boxed_800_; lean_object* v_res_801_; 
v_bi_boxed_799_ = lean_unbox(v_bi_797_);
v_kind_boxed_800_ = lean_unbox(v_kind_798_);
v_res_801_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_793_, v_fvarId_794_, v_userName_795_, v_type_796_, v_bi_boxed_799_, v_kind_boxed_800_);
return v_res_801_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0(lean_object* v_00_u03b2_802_, lean_object* v_x_803_, lean_object* v_x_804_, lean_object* v_x_805_){
_start:
{
lean_object* v___x_806_; 
v___x_806_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_x_803_, v_x_804_, v_x_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0(lean_object* v_00_u03b2_807_, lean_object* v_x_808_, size_t v_x_809_, size_t v_x_810_, lean_object* v_x_811_, lean_object* v_x_812_){
_start:
{
lean_object* v___x_813_; 
v___x_813_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___redArg(v_x_808_, v_x_809_, v_x_810_, v_x_811_, v_x_812_);
return v___x_813_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_814_, lean_object* v_x_815_, lean_object* v_x_816_, lean_object* v_x_817_, lean_object* v_x_818_, lean_object* v_x_819_){
_start:
{
size_t v_x_565__boxed_820_; size_t v_x_566__boxed_821_; lean_object* v_res_822_; 
v_x_565__boxed_820_ = lean_unbox_usize(v_x_816_);
lean_dec(v_x_816_);
v_x_566__boxed_821_ = lean_unbox_usize(v_x_817_);
lean_dec(v_x_817_);
v_res_822_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0(v_00_u03b2_814_, v_x_815_, v_x_565__boxed_820_, v_x_566__boxed_821_, v_x_818_, v_x_819_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_823_, lean_object* v_n_824_, lean_object* v_k_825_, lean_object* v_v_826_){
_start:
{
lean_object* v___x_827_; 
v___x_827_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1___redArg(v_n_824_, v_k_825_, v_v_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_828_, size_t v_depth_829_, lean_object* v_keys_830_, lean_object* v_vals_831_, lean_object* v_heq_832_, lean_object* v_i_833_, lean_object* v_entries_834_){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___redArg(v_depth_829_, v_keys_830_, v_vals_831_, v_i_833_, v_entries_834_);
return v___x_835_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_836_, lean_object* v_depth_837_, lean_object* v_keys_838_, lean_object* v_vals_839_, lean_object* v_heq_840_, lean_object* v_i_841_, lean_object* v_entries_842_){
_start:
{
size_t v_depth_boxed_843_; lean_object* v_res_844_; 
v_depth_boxed_843_ = lean_unbox_usize(v_depth_837_);
lean_dec(v_depth_837_);
v_res_844_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__2(v_00_u03b2_836_, v_depth_boxed_843_, v_keys_838_, v_vals_839_, v_heq_840_, v_i_841_, v_entries_842_);
lean_dec_ref(v_vals_839_);
lean_dec_ref(v_keys_838_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_845_, lean_object* v_x_846_, lean_object* v_x_847_, lean_object* v_x_848_, lean_object* v_x_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0_spec__0_spec__1_spec__2___redArg(v_x_846_, v_x_847_, v_x_848_, v_x_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_mk_local_decl(lean_object* v_lctx_851_, lean_object* v_fvarId_852_, lean_object* v_userName_853_, lean_object* v_type_854_, uint8_t v_bi_855_){
_start:
{
uint8_t v___x_856_; lean_object* v___x_857_; 
v___x_856_ = 0;
v___x_857_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_851_, v_fvarId_852_, v_userName_853_, v_type_854_, v_bi_855_, v___x_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_mkLocalDeclExported___boxed(lean_object* v_lctx_858_, lean_object* v_fvarId_859_, lean_object* v_userName_860_, lean_object* v_type_861_, lean_object* v_bi_862_){
_start:
{
uint8_t v_bi_boxed_863_; lean_object* v_res_864_; 
v_bi_boxed_863_ = lean_unbox(v_bi_862_);
v_res_864_ = lean_local_ctx_mk_local_decl(v_lctx_858_, v_fvarId_859_, v_userName_860_, v_type_861_, v_bi_boxed_863_);
return v_res_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLetDecl(lean_object* v_lctx_865_, lean_object* v_fvarId_866_, lean_object* v_userName_867_, lean_object* v_type_868_, lean_object* v_value_869_, uint8_t v_nondep_870_, uint8_t v_kind_871_){
_start:
{
lean_object* v_decls_872_; lean_object* v_fvarIdToDecl_873_; lean_object* v_auxDeclToFullName_874_; lean_object* v___x_876_; uint8_t v_isShared_877_; uint8_t v_isSharedCheck_886_; 
v_decls_872_ = lean_ctor_get(v_lctx_865_, 1);
v_fvarIdToDecl_873_ = lean_ctor_get(v_lctx_865_, 0);
v_auxDeclToFullName_874_ = lean_ctor_get(v_lctx_865_, 2);
v_isSharedCheck_886_ = !lean_is_exclusive(v_lctx_865_);
if (v_isSharedCheck_886_ == 0)
{
v___x_876_ = v_lctx_865_;
v_isShared_877_ = v_isSharedCheck_886_;
goto v_resetjp_875_;
}
else
{
lean_inc(v_auxDeclToFullName_874_);
lean_inc(v_decls_872_);
lean_inc(v_fvarIdToDecl_873_);
lean_dec(v_lctx_865_);
v___x_876_ = lean_box(0);
v_isShared_877_ = v_isSharedCheck_886_;
goto v_resetjp_875_;
}
v_resetjp_875_:
{
lean_object* v_size_878_; lean_object* v_decl_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_884_; 
v_size_878_ = lean_ctor_get(v_decls_872_, 2);
lean_inc(v_fvarId_866_);
lean_inc(v_size_878_);
v_decl_879_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_decl_879_, 0, v_size_878_);
lean_ctor_set(v_decl_879_, 1, v_fvarId_866_);
lean_ctor_set(v_decl_879_, 2, v_userName_867_);
lean_ctor_set(v_decl_879_, 3, v_type_868_);
lean_ctor_set(v_decl_879_, 4, v_value_869_);
lean_ctor_set_uint8(v_decl_879_, sizeof(void*)*5, v_nondep_870_);
lean_ctor_set_uint8(v_decl_879_, sizeof(void*)*5 + 1, v_kind_871_);
lean_inc_ref(v_decl_879_);
v___x_880_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_873_, v_fvarId_866_, v_decl_879_);
v___x_881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_881_, 0, v_decl_879_);
v___x_882_ = l_Lean_PersistentArray_push___redArg(v_decls_872_, v___x_881_);
if (v_isShared_877_ == 0)
{
lean_ctor_set(v___x_876_, 1, v___x_882_);
lean_ctor_set(v___x_876_, 0, v___x_880_);
v___x_884_ = v___x_876_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v___x_880_);
lean_ctor_set(v_reuseFailAlloc_885_, 1, v___x_882_);
lean_ctor_set(v_reuseFailAlloc_885_, 2, v_auxDeclToFullName_874_);
v___x_884_ = v_reuseFailAlloc_885_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
return v___x_884_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLetDecl___boxed(lean_object* v_lctx_887_, lean_object* v_fvarId_888_, lean_object* v_userName_889_, lean_object* v_type_890_, lean_object* v_value_891_, lean_object* v_nondep_892_, lean_object* v_kind_893_){
_start:
{
uint8_t v_nondep_boxed_894_; uint8_t v_kind_boxed_895_; lean_object* v_res_896_; 
v_nondep_boxed_894_ = lean_unbox(v_nondep_892_);
v_kind_boxed_895_ = lean_unbox(v_kind_893_);
v_res_896_ = l_Lean_LocalContext_mkLetDecl(v_lctx_887_, v_fvarId_888_, v_userName_889_, v_type_890_, v_value_891_, v_nondep_boxed_894_, v_kind_boxed_895_);
return v_res_896_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_mk_let_decl(lean_object* v_lctx_897_, lean_object* v_fvarId_898_, lean_object* v_userName_899_, lean_object* v_type_900_, lean_object* v_value_901_, uint8_t v_nondep_902_){
_start:
{
uint8_t v___x_903_; lean_object* v___x_904_; 
v___x_903_ = 0;
v___x_904_ = l_Lean_LocalContext_mkLetDecl(v_lctx_897_, v_fvarId_898_, v_userName_899_, v_type_900_, v_value_901_, v_nondep_902_, v___x_903_);
return v___x_904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_mkLetDeclExported___boxed(lean_object* v_lctx_905_, lean_object* v_fvarId_906_, lean_object* v_userName_907_, lean_object* v_type_908_, lean_object* v_value_909_, lean_object* v_nondep_910_){
_start:
{
uint8_t v_nondep_boxed_911_; lean_object* v_res_912_; 
v_nondep_boxed_911_ = lean_unbox(v_nondep_910_);
v_res_912_ = lean_local_ctx_mk_let_decl(v_lctx_905_, v_fvarId_906_, v_userName_907_, v_type_908_, v_value_909_, v_nondep_boxed_911_);
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkAuxDecl(lean_object* v_lctx_913_, lean_object* v_fvarId_914_, lean_object* v_userName_915_, lean_object* v_type_916_, lean_object* v_fullName_917_){
_start:
{
lean_object* v_decls_918_; lean_object* v_fvarIdToDecl_919_; lean_object* v_auxDeclToFullName_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_935_; 
v_decls_918_ = lean_ctor_get(v_lctx_913_, 1);
v_fvarIdToDecl_919_ = lean_ctor_get(v_lctx_913_, 0);
v_auxDeclToFullName_920_ = lean_ctor_get(v_lctx_913_, 2);
v_isSharedCheck_935_ = !lean_is_exclusive(v_lctx_913_);
if (v_isSharedCheck_935_ == 0)
{
v___x_922_ = v_lctx_913_;
v_isShared_923_ = v_isSharedCheck_935_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_auxDeclToFullName_920_);
lean_inc(v_decls_918_);
lean_inc(v_fvarIdToDecl_919_);
lean_dec(v_lctx_913_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_935_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v_size_924_; uint8_t v___x_925_; uint8_t v___x_926_; lean_object* v_decl_927_; lean_object* v_auxDeclToFullName_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_933_; 
v_size_924_ = lean_ctor_get(v_decls_918_, 2);
v___x_925_ = 0;
v___x_926_ = 2;
lean_inc_n(v_fvarId_914_, 2);
lean_inc(v_size_924_);
v_decl_927_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_decl_927_, 0, v_size_924_);
lean_ctor_set(v_decl_927_, 1, v_fvarId_914_);
lean_ctor_set(v_decl_927_, 2, v_userName_915_);
lean_ctor_set(v_decl_927_, 3, v_type_916_);
lean_ctor_set_uint8(v_decl_927_, sizeof(void*)*4, v___x_925_);
lean_ctor_set_uint8(v_decl_927_, sizeof(void*)*4 + 1, v___x_926_);
v_auxDeclToFullName_928_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_914_, v_fullName_917_, v_auxDeclToFullName_920_);
lean_inc_ref(v_decl_927_);
v___x_929_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_919_, v_fvarId_914_, v_decl_927_);
v___x_930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_930_, 0, v_decl_927_);
v___x_931_ = l_Lean_PersistentArray_push___redArg(v_decls_918_, v___x_930_);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 2, v_auxDeclToFullName_928_);
lean_ctor_set(v___x_922_, 1, v___x_931_);
lean_ctor_set(v___x_922_, 0, v___x_929_);
v___x_933_ = v___x_922_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v___x_931_);
lean_ctor_set(v_reuseFailAlloc_934_, 2, v_auxDeclToFullName_928_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_addDecl(lean_object* v_lctx_936_, lean_object* v_newDecl_937_){
_start:
{
lean_object* v_decls_938_; lean_object* v_fvarIdToDecl_939_; lean_object* v_auxDeclToFullName_940_; lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_955_; 
v_decls_938_ = lean_ctor_get(v_lctx_936_, 1);
v_fvarIdToDecl_939_ = lean_ctor_get(v_lctx_936_, 0);
v_auxDeclToFullName_940_ = lean_ctor_get(v_lctx_936_, 2);
v_isSharedCheck_955_ = !lean_is_exclusive(v_lctx_936_);
if (v_isSharedCheck_955_ == 0)
{
v___x_942_ = v_lctx_936_;
v_isShared_943_ = v_isSharedCheck_955_;
goto v_resetjp_941_;
}
else
{
lean_inc(v_auxDeclToFullName_940_);
lean_inc(v_decls_938_);
lean_inc(v_fvarIdToDecl_939_);
lean_dec(v_lctx_936_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_955_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v_size_944_; lean_object* v_newDecl_945_; lean_object* v___y_947_; lean_object* v_fvarId_954_; 
v_size_944_ = lean_ctor_get(v_decls_938_, 2);
lean_inc(v_size_944_);
v_newDecl_945_ = l_Lean_LocalDecl_setIndex(v_newDecl_937_, v_size_944_);
v_fvarId_954_ = lean_ctor_get(v_newDecl_945_, 1);
lean_inc(v_fvarId_954_);
v___y_947_ = v_fvarId_954_;
goto v___jp_946_;
v___jp_946_:
{
lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_952_; 
lean_inc_ref(v_newDecl_945_);
v___x_948_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_939_, v___y_947_, v_newDecl_945_);
v___x_949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_949_, 0, v_newDecl_945_);
v___x_950_ = l_Lean_PersistentArray_push___redArg(v_decls_938_, v___x_949_);
if (v_isShared_943_ == 0)
{
lean_ctor_set(v___x_942_, 1, v___x_950_);
lean_ctor_set(v___x_942_, 0, v___x_948_);
v___x_952_ = v___x_942_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v___x_948_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v___x_950_);
lean_ctor_set(v_reuseFailAlloc_953_, 2, v_auxDeclToFullName_940_);
v___x_952_ = v_reuseFailAlloc_953_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
return v___x_952_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_956_, lean_object* v_vals_957_, lean_object* v_i_958_, lean_object* v_k_959_){
_start:
{
lean_object* v___x_960_; uint8_t v___x_961_; 
v___x_960_ = lean_array_get_size(v_keys_956_);
v___x_961_ = lean_nat_dec_lt(v_i_958_, v___x_960_);
if (v___x_961_ == 0)
{
lean_object* v___x_962_; 
lean_dec(v_i_958_);
v___x_962_ = lean_box(0);
return v___x_962_;
}
else
{
lean_object* v_k_x27_963_; uint8_t v___x_964_; 
v_k_x27_963_ = lean_array_fget_borrowed(v_keys_956_, v_i_958_);
v___x_964_ = l_Lean_instBEqFVarId_beq(v_k_959_, v_k_x27_963_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; lean_object* v___x_966_; 
v___x_965_ = lean_unsigned_to_nat(1u);
v___x_966_ = lean_nat_add(v_i_958_, v___x_965_);
lean_dec(v_i_958_);
v_i_958_ = v___x_966_;
goto _start;
}
else
{
lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_968_ = lean_array_fget_borrowed(v_vals_957_, v_i_958_);
lean_dec(v_i_958_);
lean_inc(v___x_968_);
v___x_969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_969_, 0, v___x_968_);
return v___x_969_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_970_, lean_object* v_vals_971_, lean_object* v_i_972_, lean_object* v_k_973_){
_start:
{
lean_object* v_res_974_; 
v_res_974_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_970_, v_vals_971_, v_i_972_, v_k_973_);
lean_dec(v_k_973_);
lean_dec_ref(v_vals_971_);
lean_dec_ref(v_keys_970_);
return v_res_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_975_, size_t v_x_976_, lean_object* v_x_977_){
_start:
{
if (lean_obj_tag(v_x_975_) == 0)
{
lean_object* v_es_978_; lean_object* v___x_979_; size_t v___x_980_; size_t v___x_981_; lean_object* v_j_982_; lean_object* v___x_983_; 
v_es_978_ = lean_ctor_get(v_x_975_, 0);
v___x_979_ = lean_box(2);
v___x_980_ = ((size_t)31ULL);
v___x_981_ = lean_usize_land(v_x_976_, v___x_980_);
v_j_982_ = lean_usize_to_nat(v___x_981_);
v___x_983_ = lean_array_get_borrowed(v___x_979_, v_es_978_, v_j_982_);
lean_dec(v_j_982_);
switch(lean_obj_tag(v___x_983_))
{
case 0:
{
lean_object* v_key_984_; lean_object* v_val_985_; uint8_t v___x_986_; 
v_key_984_ = lean_ctor_get(v___x_983_, 0);
v_val_985_ = lean_ctor_get(v___x_983_, 1);
v___x_986_ = l_Lean_instBEqFVarId_beq(v_x_977_, v_key_984_);
if (v___x_986_ == 0)
{
lean_object* v___x_987_; 
v___x_987_ = lean_box(0);
return v___x_987_;
}
else
{
lean_object* v___x_988_; 
lean_inc(v_val_985_);
v___x_988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_988_, 0, v_val_985_);
return v___x_988_;
}
}
case 1:
{
lean_object* v_node_989_; size_t v___x_990_; size_t v___x_991_; 
v_node_989_ = lean_ctor_get(v___x_983_, 0);
v___x_990_ = ((size_t)5ULL);
v___x_991_ = lean_usize_shift_right(v_x_976_, v___x_990_);
v_x_975_ = v_node_989_;
v_x_976_ = v___x_991_;
goto _start;
}
default: 
{
lean_object* v___x_993_; 
v___x_993_ = lean_box(0);
return v___x_993_;
}
}
}
else
{
lean_object* v_ks_994_; lean_object* v_vs_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v_ks_994_ = lean_ctor_get(v_x_975_, 0);
v_vs_995_ = lean_ctor_get(v_x_975_, 1);
v___x_996_ = lean_unsigned_to_nat(0u);
v___x_997_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_994_, v_vs_995_, v___x_996_, v_x_977_);
return v___x_997_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_998_, lean_object* v_x_999_, lean_object* v_x_1000_){
_start:
{
size_t v_x_135__boxed_1001_; lean_object* v_res_1002_; 
v_x_135__boxed_1001_ = lean_unbox_usize(v_x_999_);
lean_dec(v_x_999_);
v_res_1002_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_998_, v_x_135__boxed_1001_, v_x_1000_);
lean_dec(v_x_1000_);
lean_dec_ref(v_x_998_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(lean_object* v_x_1003_, lean_object* v_x_1004_){
_start:
{
uint64_t v___x_1005_; size_t v___x_1006_; lean_object* v___x_1007_; 
v___x_1005_ = l_Lean_instHashableFVarId_hash(v_x_1004_);
v___x_1006_ = lean_uint64_to_usize(v___x_1005_);
v___x_1007_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1003_, v___x_1006_, v_x_1004_);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg___boxed(lean_object* v_x_1008_, lean_object* v_x_1009_){
_start:
{
lean_object* v_res_1010_; 
v_res_1010_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_x_1008_, v_x_1009_);
lean_dec(v_x_1009_);
lean_dec_ref(v_x_1008_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_find(lean_object* v_lctx_1011_, lean_object* v_fvarId_1012_){
_start:
{
lean_object* v_fvarIdToDecl_1013_; lean_object* v___x_1014_; 
v_fvarIdToDecl_1013_ = lean_ctor_get(v_lctx_1011_, 0);
v___x_1014_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_1013_, v_fvarId_1012_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_find_x3f___boxed(lean_object* v_lctx_1015_, lean_object* v_fvarId_1016_){
_start:
{
lean_object* v_res_1017_; 
v_res_1017_ = lean_local_ctx_find(v_lctx_1015_, v_fvarId_1016_);
lean_dec(v_fvarId_1016_);
lean_dec_ref(v_lctx_1015_);
return v_res_1017_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0(lean_object* v_00_u03b2_1018_, lean_object* v_x_1019_, lean_object* v_x_1020_){
_start:
{
lean_object* v___x_1021_; 
v___x_1021_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_x_1019_, v_x_1020_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_1022_, lean_object* v_x_1023_, lean_object* v_x_1024_){
_start:
{
lean_object* v_res_1025_; 
v_res_1025_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0(v_00_u03b2_1022_, v_x_1023_, v_x_1024_);
lean_dec(v_x_1024_);
lean_dec_ref(v_x_1023_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1026_, lean_object* v_x_1027_, size_t v_x_1028_, lean_object* v_x_1029_){
_start:
{
lean_object* v___x_1030_; 
v___x_1030_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___redArg(v_x_1027_, v_x_1028_, v_x_1029_);
return v___x_1030_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1031_, lean_object* v_x_1032_, lean_object* v_x_1033_, lean_object* v_x_1034_){
_start:
{
size_t v_x_204__boxed_1035_; lean_object* v_res_1036_; 
v_x_204__boxed_1035_ = lean_unbox_usize(v_x_1033_);
lean_dec(v_x_1033_);
v_res_1036_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0(v_00_u03b2_1031_, v_x_1032_, v_x_204__boxed_1035_, v_x_1034_);
lean_dec(v_x_1034_);
lean_dec_ref(v_x_1032_);
return v_res_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1037_, lean_object* v_keys_1038_, lean_object* v_vals_1039_, lean_object* v_heq_1040_, lean_object* v_i_1041_, lean_object* v_k_1042_){
_start:
{
lean_object* v___x_1043_; 
v___x_1043_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1038_, v_vals_1039_, v_i_1041_, v_k_1042_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1044_, lean_object* v_keys_1045_, lean_object* v_vals_1046_, lean_object* v_heq_1047_, lean_object* v_i_1048_, lean_object* v_k_1049_){
_start:
{
lean_object* v_res_1050_; 
v_res_1050_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1044_, v_keys_1045_, v_vals_1046_, v_heq_1047_, v_i_1048_, v_k_1049_);
lean_dec(v_k_1049_);
lean_dec_ref(v_vals_1046_);
lean_dec_ref(v_keys_1045_);
return v_res_1050_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFVar_x3f(lean_object* v_lctx_1051_, lean_object* v_e_1052_){
_start:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___x_1053_ = l_Lean_Expr_fvarId_x21(v_e_1052_);
v___x_1054_ = lean_local_ctx_find(v_lctx_1051_, v___x_1053_);
lean_dec(v___x_1053_);
return v___x_1054_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFVar_x3f___boxed(lean_object* v_lctx_1055_, lean_object* v_e_1056_){
_start:
{
lean_object* v_res_1057_; 
v_res_1057_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_1055_, v_e_1056_);
lean_dec_ref(v_e_1056_);
lean_dec_ref(v_lctx_1055_);
return v_res_1057_;
}
}
static lean_object* _init_l_Lean_LocalContext_get_x21___closed__2(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1060_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__1));
v___x_1061_ = lean_unsigned_to_nat(14u);
v___x_1062_ = lean_unsigned_to_nat(352u);
v___x_1063_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__0));
v___x_1064_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_1065_ = l_mkPanicMessageWithDecl(v___x_1064_, v___x_1063_, v___x_1062_, v___x_1061_, v___x_1060_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_get_x21(lean_object* v_lctx_1066_, lean_object* v_fvarId_1067_){
_start:
{
lean_object* v___x_1068_; 
v___x_1068_ = lean_local_ctx_find(v_lctx_1066_, v_fvarId_1067_);
if (lean_obj_tag(v___x_1068_) == 0)
{
lean_object* v___x_1069_; lean_object* v___x_1070_; 
v___x_1069_ = lean_obj_once(&l_Lean_LocalContext_get_x21___closed__2, &l_Lean_LocalContext_get_x21___closed__2_once, _init_l_Lean_LocalContext_get_x21___closed__2);
v___x_1070_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_1069_);
return v___x_1070_;
}
else
{
lean_object* v_val_1071_; 
v_val_1071_ = lean_ctor_get(v___x_1068_, 0);
lean_inc(v_val_1071_);
lean_dec_ref_known(v___x_1068_, 1);
return v_val_1071_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_get_x21___boxed(lean_object* v_lctx_1072_, lean_object* v_fvarId_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_Lean_LocalContext_get_x21(v_lctx_1072_, v_fvarId_1073_);
lean_dec(v_fvarId_1073_);
lean_dec_ref(v_lctx_1072_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVar_x21(lean_object* v_lctx_1075_, lean_object* v_e_1076_){
_start:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; 
v___x_1077_ = l_Lean_Expr_fvarId_x21(v_e_1076_);
v___x_1078_ = l_Lean_LocalContext_get_x21(v_lctx_1075_, v___x_1077_);
lean_dec(v___x_1077_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVar_x21___boxed(lean_object* v_lctx_1079_, lean_object* v_e_1080_){
_start:
{
lean_object* v_res_1081_; 
v_res_1081_ = l_Lean_LocalContext_getFVar_x21(v_lctx_1079_, v_e_1080_);
lean_dec_ref(v_e_1080_);
lean_dec_ref(v_lctx_1079_);
return v_res_1081_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1082_, lean_object* v_i_1083_, lean_object* v_k_1084_){
_start:
{
lean_object* v___x_1085_; uint8_t v___x_1086_; 
v___x_1085_ = lean_array_get_size(v_keys_1082_);
v___x_1086_ = lean_nat_dec_lt(v_i_1083_, v___x_1085_);
if (v___x_1086_ == 0)
{
lean_dec(v_i_1083_);
return v___x_1086_;
}
else
{
lean_object* v_k_x27_1087_; uint8_t v___x_1088_; 
v_k_x27_1087_ = lean_array_fget_borrowed(v_keys_1082_, v_i_1083_);
v___x_1088_ = l_Lean_instBEqFVarId_beq(v_k_1084_, v_k_x27_1087_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = lean_unsigned_to_nat(1u);
v___x_1090_ = lean_nat_add(v_i_1083_, v___x_1089_);
lean_dec(v_i_1083_);
v_i_1083_ = v___x_1090_;
goto _start;
}
else
{
lean_dec(v_i_1083_);
return v___x_1086_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1092_, lean_object* v_i_1093_, lean_object* v_k_1094_){
_start:
{
uint8_t v_res_1095_; lean_object* v_r_1096_; 
v_res_1095_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_keys_1092_, v_i_1093_, v_k_1094_);
lean_dec(v_k_1094_);
lean_dec_ref(v_keys_1092_);
v_r_1096_ = lean_box(v_res_1095_);
return v_r_1096_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(lean_object* v_x_1097_, size_t v_x_1098_, lean_object* v_x_1099_){
_start:
{
if (lean_obj_tag(v_x_1097_) == 0)
{
lean_object* v_es_1100_; lean_object* v___x_1101_; size_t v___x_1102_; size_t v___x_1103_; lean_object* v_j_1104_; lean_object* v___x_1105_; 
v_es_1100_ = lean_ctor_get(v_x_1097_, 0);
v___x_1101_ = lean_box(2);
v___x_1102_ = ((size_t)31ULL);
v___x_1103_ = lean_usize_land(v_x_1098_, v___x_1102_);
v_j_1104_ = lean_usize_to_nat(v___x_1103_);
v___x_1105_ = lean_array_get_borrowed(v___x_1101_, v_es_1100_, v_j_1104_);
lean_dec(v_j_1104_);
switch(lean_obj_tag(v___x_1105_))
{
case 0:
{
lean_object* v_key_1106_; uint8_t v___x_1107_; 
v_key_1106_ = lean_ctor_get(v___x_1105_, 0);
v___x_1107_ = l_Lean_instBEqFVarId_beq(v_x_1099_, v_key_1106_);
return v___x_1107_;
}
case 1:
{
lean_object* v_node_1108_; size_t v___x_1109_; size_t v___x_1110_; 
v_node_1108_ = lean_ctor_get(v___x_1105_, 0);
v___x_1109_ = ((size_t)5ULL);
v___x_1110_ = lean_usize_shift_right(v_x_1098_, v___x_1109_);
v_x_1097_ = v_node_1108_;
v_x_1098_ = v___x_1110_;
goto _start;
}
default: 
{
uint8_t v___x_1112_; 
v___x_1112_ = 0;
return v___x_1112_;
}
}
}
else
{
lean_object* v_ks_1113_; lean_object* v___x_1114_; uint8_t v___x_1115_; 
v_ks_1113_ = lean_ctor_get(v_x_1097_, 0);
v___x_1114_ = lean_unsigned_to_nat(0u);
v___x_1115_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_ks_1113_, v___x_1114_, v_x_1099_);
return v___x_1115_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg___boxed(lean_object* v_x_1116_, lean_object* v_x_1117_, lean_object* v_x_1118_){
_start:
{
size_t v_x_119__boxed_1119_; uint8_t v_res_1120_; lean_object* v_r_1121_; 
v_x_119__boxed_1119_ = lean_unbox_usize(v_x_1117_);
lean_dec(v_x_1117_);
v_res_1120_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1116_, v_x_119__boxed_1119_, v_x_1118_);
lean_dec(v_x_1118_);
lean_dec_ref(v_x_1116_);
v_r_1121_ = lean_box(v_res_1120_);
return v_r_1121_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(lean_object* v_x_1122_, lean_object* v_x_1123_){
_start:
{
uint64_t v___x_1124_; size_t v___x_1125_; uint8_t v___x_1126_; 
v___x_1124_ = l_Lean_instHashableFVarId_hash(v_x_1123_);
v___x_1125_ = lean_uint64_to_usize(v___x_1124_);
v___x_1126_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1122_, v___x_1125_, v_x_1123_);
return v___x_1126_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg___boxed(lean_object* v_x_1127_, lean_object* v_x_1128_){
_start:
{
uint8_t v_res_1129_; lean_object* v_r_1130_; 
v_res_1129_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_x_1127_, v_x_1128_);
lean_dec(v_x_1128_);
lean_dec_ref(v_x_1127_);
v_r_1130_ = lean_box(v_res_1129_);
return v_r_1130_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_contains(lean_object* v_lctx_1131_, lean_object* v_fvarId_1132_){
_start:
{
lean_object* v_fvarIdToDecl_1133_; uint8_t v___x_1134_; 
v_fvarIdToDecl_1133_ = lean_ctor_get(v_lctx_1131_, 0);
v___x_1134_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_fvarIdToDecl_1133_, v_fvarId_1132_);
return v___x_1134_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_contains___boxed(lean_object* v_lctx_1135_, lean_object* v_fvarId_1136_){
_start:
{
uint8_t v_res_1137_; lean_object* v_r_1138_; 
v_res_1137_ = l_Lean_LocalContext_contains(v_lctx_1135_, v_fvarId_1136_);
lean_dec(v_fvarId_1136_);
lean_dec_ref(v_lctx_1135_);
v_r_1138_ = lean_box(v_res_1137_);
return v_r_1138_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0(lean_object* v_00_u03b2_1139_, lean_object* v_x_1140_, lean_object* v_x_1141_){
_start:
{
uint8_t v___x_1142_; 
v___x_1142_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___redArg(v_x_1140_, v_x_1141_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0___boxed(lean_object* v_00_u03b2_1143_, lean_object* v_x_1144_, lean_object* v_x_1145_){
_start:
{
uint8_t v_res_1146_; lean_object* v_r_1147_; 
v_res_1146_ = l_Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0(v_00_u03b2_1143_, v_x_1144_, v_x_1145_);
lean_dec(v_x_1145_);
lean_dec_ref(v_x_1144_);
v_r_1147_ = lean_box(v_res_1146_);
return v_r_1147_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0(lean_object* v_00_u03b2_1148_, lean_object* v_x_1149_, size_t v_x_1150_, lean_object* v_x_1151_){
_start:
{
uint8_t v___x_1152_; 
v___x_1152_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___redArg(v_x_1149_, v_x_1150_, v_x_1151_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1153_, lean_object* v_x_1154_, lean_object* v_x_1155_, lean_object* v_x_1156_){
_start:
{
size_t v_x_182__boxed_1157_; uint8_t v_res_1158_; lean_object* v_r_1159_; 
v_x_182__boxed_1157_ = lean_unbox_usize(v_x_1155_);
lean_dec(v_x_1155_);
v_res_1158_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0(v_00_u03b2_1153_, v_x_1154_, v_x_182__boxed_1157_, v_x_1156_);
lean_dec(v_x_1156_);
lean_dec_ref(v_x_1154_);
v_r_1159_ = lean_box(v_res_1158_);
return v_r_1159_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1160_, lean_object* v_keys_1161_, lean_object* v_vals_1162_, lean_object* v_heq_1163_, lean_object* v_i_1164_, lean_object* v_k_1165_){
_start:
{
uint8_t v___x_1166_; 
v___x_1166_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___redArg(v_keys_1161_, v_i_1164_, v_k_1165_);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1167_, lean_object* v_keys_1168_, lean_object* v_vals_1169_, lean_object* v_heq_1170_, lean_object* v_i_1171_, lean_object* v_k_1172_){
_start:
{
uint8_t v_res_1173_; lean_object* v_r_1174_; 
v_res_1173_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_LocalContext_contains_spec__0_spec__0_spec__1(v_00_u03b2_1167_, v_keys_1168_, v_vals_1169_, v_heq_1170_, v_i_1171_, v_k_1172_);
lean_dec(v_k_1172_);
lean_dec_ref(v_vals_1169_);
lean_dec_ref(v_keys_1168_);
v_r_1174_ = lean_box(v_res_1173_);
return v_r_1174_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_containsFVar(lean_object* v_lctx_1175_, lean_object* v_e_1176_){
_start:
{
lean_object* v___x_1177_; uint8_t v___x_1178_; 
v___x_1177_ = l_Lean_Expr_fvarId_x21(v_e_1176_);
v___x_1178_ = l_Lean_LocalContext_contains(v_lctx_1175_, v___x_1177_);
lean_dec(v___x_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_containsFVar___boxed(lean_object* v_lctx_1179_, lean_object* v_e_1180_){
_start:
{
uint8_t v_res_1181_; lean_object* v_r_1182_; 
v_res_1181_ = l_Lean_LocalContext_containsFVar(v_lctx_1179_, v_e_1180_);
lean_dec_ref(v_e_1180_);
lean_dec_ref(v_lctx_1179_);
v_r_1182_ = lean_box(v_res_1181_);
return v_r_1182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(lean_object* v_as_1183_, size_t v_i_1184_, size_t v_stop_1185_, lean_object* v_b_1186_){
_start:
{
lean_object* v___y_1188_; uint8_t v___x_1192_; 
v___x_1192_ = lean_usize_dec_eq(v_i_1184_, v_stop_1185_);
if (v___x_1192_ == 0)
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_array_uget_borrowed(v_as_1183_, v_i_1184_);
if (lean_obj_tag(v___x_1193_) == 0)
{
v___y_1188_ = v_b_1186_;
goto v___jp_1187_;
}
else
{
lean_object* v_val_1194_; lean_object* v_fvarId_1195_; lean_object* v___x_1196_; 
v_val_1194_ = lean_ctor_get(v___x_1193_, 0);
v_fvarId_1195_ = lean_ctor_get(v_val_1194_, 1);
lean_inc(v_fvarId_1195_);
v___x_1196_ = lean_array_push(v_b_1186_, v_fvarId_1195_);
v___y_1188_ = v___x_1196_;
goto v___jp_1187_;
}
}
else
{
return v_b_1186_;
}
v___jp_1187_:
{
size_t v___x_1189_; size_t v___x_1190_; 
v___x_1189_ = ((size_t)1ULL);
v___x_1190_ = lean_usize_add(v_i_1184_, v___x_1189_);
v_i_1184_ = v___x_1190_;
v_b_1186_ = v___y_1188_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1___boxed(lean_object* v_as_1197_, lean_object* v_i_1198_, lean_object* v_stop_1199_, lean_object* v_b_1200_){
_start:
{
size_t v_i_boxed_1201_; size_t v_stop_boxed_1202_; lean_object* v_res_1203_; 
v_i_boxed_1201_ = lean_unbox_usize(v_i_1198_);
lean_dec(v_i_1198_);
v_stop_boxed_1202_ = lean_unbox_usize(v_stop_1199_);
lean_dec(v_stop_1199_);
v_res_1203_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_as_1197_, v_i_boxed_1201_, v_stop_boxed_1202_, v_b_1200_);
lean_dec_ref(v_as_1197_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(lean_object* v_x_1204_, lean_object* v_x_1205_){
_start:
{
if (lean_obj_tag(v_x_1204_) == 0)
{
lean_object* v_cs_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; uint8_t v___x_1209_; 
v_cs_1206_ = lean_ctor_get(v_x_1204_, 0);
v___x_1207_ = lean_unsigned_to_nat(0u);
v___x_1208_ = lean_array_get_size(v_cs_1206_);
v___x_1209_ = lean_nat_dec_lt(v___x_1207_, v___x_1208_);
if (v___x_1209_ == 0)
{
return v_x_1205_;
}
else
{
size_t v___x_1210_; size_t v___x_1211_; lean_object* v___x_1212_; 
v___x_1210_ = ((size_t)0ULL);
v___x_1211_ = lean_usize_of_nat(v___x_1208_);
v___x_1212_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_cs_1206_, v___x_1210_, v___x_1211_, v_x_1205_);
return v___x_1212_;
}
}
else
{
lean_object* v_vs_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; 
v_vs_1213_ = lean_ctor_get(v_x_1204_, 0);
v___x_1214_ = lean_unsigned_to_nat(0u);
v___x_1215_ = lean_array_get_size(v_vs_1213_);
v___x_1216_ = lean_nat_dec_lt(v___x_1214_, v___x_1215_);
if (v___x_1216_ == 0)
{
return v_x_1205_;
}
else
{
size_t v___x_1217_; size_t v___x_1218_; lean_object* v___x_1219_; 
v___x_1217_ = ((size_t)0ULL);
v___x_1218_ = lean_usize_of_nat(v___x_1215_);
v___x_1219_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_vs_1213_, v___x_1217_, v___x_1218_, v_x_1205_);
return v___x_1219_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(lean_object* v_as_1220_, size_t v_i_1221_, size_t v_stop_1222_, lean_object* v_b_1223_){
_start:
{
uint8_t v___x_1224_; 
v___x_1224_ = lean_usize_dec_eq(v_i_1221_, v_stop_1222_);
if (v___x_1224_ == 0)
{
lean_object* v___x_1225_; lean_object* v___x_1226_; size_t v___x_1227_; size_t v___x_1228_; 
v___x_1225_ = lean_array_uget_borrowed(v_as_1220_, v_i_1221_);
v___x_1226_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v___x_1225_, v_b_1223_);
v___x_1227_ = ((size_t)1ULL);
v___x_1228_ = lean_usize_add(v_i_1221_, v___x_1227_);
v_i_1221_ = v___x_1228_;
v_b_1223_ = v___x_1226_;
goto _start;
}
else
{
return v_b_1223_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1___boxed(lean_object* v_as_1230_, lean_object* v_i_1231_, lean_object* v_stop_1232_, lean_object* v_b_1233_){
_start:
{
size_t v_i_boxed_1234_; size_t v_stop_boxed_1235_; lean_object* v_res_1236_; 
v_i_boxed_1234_ = lean_unbox_usize(v_i_1231_);
lean_dec(v_i_1231_);
v_stop_boxed_1235_ = lean_unbox_usize(v_stop_1232_);
lean_dec(v_stop_1232_);
v_res_1236_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_as_1230_, v_i_boxed_1234_, v_stop_boxed_1235_, v_b_1233_);
lean_dec_ref(v_as_1230_);
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2___boxed(lean_object* v_x_1237_, lean_object* v_x_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v_x_1237_, v_x_1238_);
lean_dec_ref(v_x_1237_);
return v_res_1239_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(lean_object* v_x_1241_, size_t v_x_1242_, size_t v_x_1243_, lean_object* v_x_1244_){
_start:
{
if (lean_obj_tag(v_x_1241_) == 0)
{
lean_object* v_cs_1245_; lean_object* v___x_1246_; size_t v___x_1247_; lean_object* v_j_1248_; lean_object* v___x_1249_; size_t v___x_1250_; size_t v___x_1251_; size_t v___x_1252_; size_t v___x_1253_; size_t v___x_1254_; size_t v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; uint8_t v___x_1260_; 
v_cs_1245_ = lean_ctor_get(v_x_1241_, 0);
v___x_1246_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_1247_ = lean_usize_shift_right(v_x_1242_, v_x_1243_);
v_j_1248_ = lean_usize_to_nat(v___x_1247_);
v___x_1249_ = lean_array_get_borrowed(v___x_1246_, v_cs_1245_, v_j_1248_);
v___x_1250_ = ((size_t)1ULL);
v___x_1251_ = lean_usize_shift_left(v___x_1250_, v_x_1243_);
v___x_1252_ = lean_usize_sub(v___x_1251_, v___x_1250_);
v___x_1253_ = lean_usize_land(v_x_1242_, v___x_1252_);
v___x_1254_ = ((size_t)5ULL);
v___x_1255_ = lean_usize_sub(v_x_1243_, v___x_1254_);
v___x_1256_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v___x_1249_, v___x_1253_, v___x_1255_, v_x_1244_);
v___x_1257_ = lean_unsigned_to_nat(1u);
v___x_1258_ = lean_nat_add(v_j_1248_, v___x_1257_);
lean_dec(v_j_1248_);
v___x_1259_ = lean_array_get_size(v_cs_1245_);
v___x_1260_ = lean_nat_dec_lt(v___x_1258_, v___x_1259_);
if (v___x_1260_ == 0)
{
lean_dec(v___x_1258_);
return v___x_1256_;
}
else
{
size_t v___x_1261_; size_t v___x_1262_; lean_object* v___x_1263_; 
v___x_1261_ = lean_usize_of_nat(v___x_1258_);
lean_dec(v___x_1258_);
v___x_1262_ = lean_usize_of_nat(v___x_1259_);
v___x_1263_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0_spec__1(v_cs_1245_, v___x_1261_, v___x_1262_, v___x_1256_);
return v___x_1263_;
}
}
else
{
lean_object* v_vs_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; uint8_t v___x_1267_; 
v_vs_1264_ = lean_ctor_get(v_x_1241_, 0);
v___x_1265_ = lean_usize_to_nat(v_x_1242_);
v___x_1266_ = lean_array_get_size(v_vs_1264_);
v___x_1267_ = lean_nat_dec_lt(v___x_1265_, v___x_1266_);
if (v___x_1267_ == 0)
{
lean_dec(v___x_1265_);
return v_x_1244_;
}
else
{
size_t v___x_1268_; size_t v___x_1269_; lean_object* v___x_1270_; 
v___x_1268_ = lean_usize_of_nat(v___x_1265_);
lean_dec(v___x_1265_);
v___x_1269_ = lean_usize_of_nat(v___x_1266_);
v___x_1270_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_vs_1264_, v___x_1268_, v___x_1269_, v_x_1244_);
return v___x_1270_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___boxed(lean_object* v_x_1271_, lean_object* v_x_1272_, lean_object* v_x_1273_, lean_object* v_x_1274_){
_start:
{
size_t v_x_1260__boxed_1275_; size_t v_x_1261__boxed_1276_; lean_object* v_res_1277_; 
v_x_1260__boxed_1275_ = lean_unbox_usize(v_x_1272_);
lean_dec(v_x_1272_);
v_x_1261__boxed_1276_ = lean_unbox_usize(v_x_1273_);
lean_dec(v_x_1273_);
v_res_1277_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v_x_1271_, v_x_1260__boxed_1275_, v_x_1261__boxed_1276_, v_x_1274_);
lean_dec_ref(v_x_1271_);
return v_res_1277_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(lean_object* v_t_1278_, lean_object* v_init_1279_, lean_object* v_start_1280_){
_start:
{
lean_object* v___x_1281_; uint8_t v___x_1282_; 
v___x_1281_ = lean_unsigned_to_nat(0u);
v___x_1282_ = lean_nat_dec_eq(v_start_1280_, v___x_1281_);
if (v___x_1282_ == 0)
{
lean_object* v_root_1283_; lean_object* v_tail_1284_; size_t v_shift_1285_; lean_object* v_tailOff_1286_; uint8_t v___x_1287_; 
v_root_1283_ = lean_ctor_get(v_t_1278_, 0);
v_tail_1284_ = lean_ctor_get(v_t_1278_, 1);
v_shift_1285_ = lean_ctor_get_usize(v_t_1278_, 4);
v_tailOff_1286_ = lean_ctor_get(v_t_1278_, 3);
v___x_1287_ = lean_nat_dec_le(v_tailOff_1286_, v_start_1280_);
if (v___x_1287_ == 0)
{
size_t v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; uint8_t v___x_1291_; 
v___x_1288_ = lean_usize_of_nat(v_start_1280_);
v___x_1289_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0(v_root_1283_, v___x_1288_, v_shift_1285_, v_init_1279_);
v___x_1290_ = lean_array_get_size(v_tail_1284_);
v___x_1291_ = lean_nat_dec_lt(v___x_1281_, v___x_1290_);
if (v___x_1291_ == 0)
{
return v___x_1289_;
}
else
{
size_t v___x_1292_; size_t v___x_1293_; lean_object* v___x_1294_; 
v___x_1292_ = ((size_t)0ULL);
v___x_1293_ = lean_usize_of_nat(v___x_1290_);
v___x_1294_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1284_, v___x_1292_, v___x_1293_, v___x_1289_);
return v___x_1294_;
}
}
else
{
lean_object* v___x_1295_; lean_object* v___x_1296_; uint8_t v___x_1297_; 
v___x_1295_ = lean_nat_sub(v_start_1280_, v_tailOff_1286_);
v___x_1296_ = lean_array_get_size(v_tail_1284_);
v___x_1297_ = lean_nat_dec_lt(v___x_1295_, v___x_1296_);
if (v___x_1297_ == 0)
{
lean_dec(v___x_1295_);
return v_init_1279_;
}
else
{
size_t v___x_1298_; size_t v___x_1299_; lean_object* v___x_1300_; 
v___x_1298_ = lean_usize_of_nat(v___x_1295_);
lean_dec(v___x_1295_);
v___x_1299_ = lean_usize_of_nat(v___x_1296_);
v___x_1300_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1284_, v___x_1298_, v___x_1299_, v_init_1279_);
return v___x_1300_;
}
}
}
else
{
lean_object* v_root_1301_; lean_object* v_tail_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; uint8_t v___x_1305_; 
v_root_1301_ = lean_ctor_get(v_t_1278_, 0);
v_tail_1302_ = lean_ctor_get(v_t_1278_, 1);
v___x_1303_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__2(v_root_1301_, v_init_1279_);
v___x_1304_ = lean_array_get_size(v_tail_1302_);
v___x_1305_ = lean_nat_dec_lt(v___x_1281_, v___x_1304_);
if (v___x_1305_ == 0)
{
return v___x_1303_;
}
else
{
size_t v___x_1306_; size_t v___x_1307_; lean_object* v___x_1308_; 
v___x_1306_ = ((size_t)0ULL);
v___x_1307_ = lean_usize_of_nat(v___x_1304_);
v___x_1308_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__1(v_tail_1302_, v___x_1306_, v___x_1307_, v___x_1303_);
return v___x_1308_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0___boxed(lean_object* v_t_1309_, lean_object* v_init_1310_, lean_object* v_start_1311_){
_start:
{
lean_object* v_res_1312_; 
v_res_1312_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(v_t_1309_, v_init_1310_, v_start_1311_);
lean_dec(v_start_1311_);
lean_dec_ref(v_t_1309_);
return v_res_1312_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVarIds(lean_object* v_lctx_1315_){
_start:
{
lean_object* v_decls_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v_decls_1316_ = lean_ctor_get(v_lctx_1315_, 1);
v___x_1317_ = lean_unsigned_to_nat(0u);
v___x_1318_ = ((lean_object*)(l_Lean_LocalContext_getFVarIds___closed__0));
v___x_1319_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0(v_decls_1316_, v___x_1318_, v___x_1317_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVarIds___boxed(lean_object* v_lctx_1320_){
_start:
{
lean_object* v_res_1321_; 
v_res_1321_ = l_Lean_LocalContext_getFVarIds(v_lctx_1320_);
lean_dec_ref(v_lctx_1320_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(size_t v_sz_1322_, size_t v_i_1323_, lean_object* v_bs_1324_){
_start:
{
uint8_t v___x_1325_; 
v___x_1325_ = lean_usize_dec_lt(v_i_1323_, v_sz_1322_);
if (v___x_1325_ == 0)
{
return v_bs_1324_;
}
else
{
lean_object* v_v_1326_; lean_object* v___x_1327_; lean_object* v_bs_x27_1328_; lean_object* v___x_1329_; size_t v___x_1330_; size_t v___x_1331_; lean_object* v___x_1332_; 
v_v_1326_ = lean_array_uget(v_bs_1324_, v_i_1323_);
v___x_1327_ = lean_unsigned_to_nat(0u);
v_bs_x27_1328_ = lean_array_uset(v_bs_1324_, v_i_1323_, v___x_1327_);
v___x_1329_ = l_Lean_mkFVar(v_v_1326_);
v___x_1330_ = ((size_t)1ULL);
v___x_1331_ = lean_usize_add(v_i_1323_, v___x_1330_);
v___x_1332_ = lean_array_uset(v_bs_x27_1328_, v_i_1323_, v___x_1329_);
v_i_1323_ = v___x_1331_;
v_bs_1324_ = v___x_1332_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0___boxed(lean_object* v_sz_1334_, lean_object* v_i_1335_, lean_object* v_bs_1336_){
_start:
{
size_t v_sz_boxed_1337_; size_t v_i_boxed_1338_; lean_object* v_res_1339_; 
v_sz_boxed_1337_ = lean_unbox_usize(v_sz_1334_);
lean_dec(v_sz_1334_);
v_i_boxed_1338_ = lean_unbox_usize(v_i_1335_);
lean_dec(v_i_1335_);
v_res_1339_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(v_sz_boxed_1337_, v_i_boxed_1338_, v_bs_1336_);
return v_res_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVars(lean_object* v_lctx_1340_){
_start:
{
lean_object* v___x_1341_; size_t v_sz_1342_; size_t v___x_1343_; lean_object* v___x_1344_; 
v___x_1341_ = l_Lean_LocalContext_getFVarIds(v_lctx_1340_);
v_sz_1342_ = lean_array_size(v___x_1341_);
v___x_1343_ = ((size_t)0ULL);
v___x_1344_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_getFVars_spec__0(v_sz_1342_, v___x_1343_, v___x_1341_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFVars___boxed(lean_object* v_lctx_1345_){
_start:
{
lean_object* v_res_1346_; 
v_res_1346_ = l_Lean_LocalContext_getFVars(v_lctx_1345_);
lean_dec_ref(v_lctx_1345_);
return v_res_1346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(lean_object* v_a_1347_){
_start:
{
lean_object* v_size_1348_; lean_object* v___x_1349_; uint8_t v___x_1350_; 
v_size_1348_ = lean_ctor_get(v_a_1347_, 2);
v___x_1349_ = lean_unsigned_to_nat(0u);
v___x_1350_ = lean_nat_dec_eq(v_size_1348_, v___x_1349_);
if (v___x_1350_ == 0)
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1351_ = lean_box(0);
v___x_1352_ = lean_unsigned_to_nat(1u);
v___x_1353_ = lean_nat_sub(v_size_1348_, v___x_1352_);
v___x_1354_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1351_, v_a_1347_, v___x_1353_);
lean_dec(v___x_1353_);
if (lean_obj_tag(v___x_1354_) == 0)
{
lean_object* v___x_1355_; 
v___x_1355_ = l_Lean_PersistentArray_pop___redArg(v_a_1347_);
v_a_1347_ = v___x_1355_;
goto _start;
}
else
{
lean_dec_ref_known(v___x_1354_, 1);
return v_a_1347_;
}
}
else
{
return v_a_1347_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(lean_object* v_k_1357_, lean_object* v_t_1358_){
_start:
{
if (lean_obj_tag(v_t_1358_) == 0)
{
lean_object* v_k_1359_; lean_object* v_v_1360_; lean_object* v_l_1361_; lean_object* v_r_1362_; lean_object* v___x_1364_; uint8_t v_isShared_1365_; uint8_t v_isSharedCheck_2016_; 
v_k_1359_ = lean_ctor_get(v_t_1358_, 1);
v_v_1360_ = lean_ctor_get(v_t_1358_, 2);
v_l_1361_ = lean_ctor_get(v_t_1358_, 3);
v_r_1362_ = lean_ctor_get(v_t_1358_, 4);
v_isSharedCheck_2016_ = !lean_is_exclusive(v_t_1358_);
if (v_isSharedCheck_2016_ == 0)
{
lean_object* v_unused_2017_; 
v_unused_2017_ = lean_ctor_get(v_t_1358_, 0);
lean_dec(v_unused_2017_);
v___x_1364_ = v_t_1358_;
v_isShared_1365_ = v_isSharedCheck_2016_;
goto v_resetjp_1363_;
}
else
{
lean_inc(v_r_1362_);
lean_inc(v_l_1361_);
lean_inc(v_v_1360_);
lean_inc(v_k_1359_);
lean_dec(v_t_1358_);
v___x_1364_ = lean_box(0);
v_isShared_1365_ = v_isSharedCheck_2016_;
goto v_resetjp_1363_;
}
v_resetjp_1363_:
{
uint8_t v___x_1366_; 
v___x_1366_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1357_, v_k_1359_);
switch(v___x_1366_)
{
case 0:
{
lean_object* v_impl_1367_; lean_object* v___x_1368_; 
v_impl_1367_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_1357_, v_l_1361_);
v___x_1368_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_1367_) == 0)
{
if (lean_obj_tag(v_r_1362_) == 0)
{
lean_object* v_size_1369_; lean_object* v_size_1370_; lean_object* v_k_1371_; lean_object* v_v_1372_; lean_object* v_l_1373_; lean_object* v_r_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; uint8_t v___x_1377_; 
v_size_1369_ = lean_ctor_get(v_impl_1367_, 0);
v_size_1370_ = lean_ctor_get(v_r_1362_, 0);
v_k_1371_ = lean_ctor_get(v_r_1362_, 1);
v_v_1372_ = lean_ctor_get(v_r_1362_, 2);
v_l_1373_ = lean_ctor_get(v_r_1362_, 3);
lean_inc(v_l_1373_);
v_r_1374_ = lean_ctor_get(v_r_1362_, 4);
v___x_1375_ = lean_unsigned_to_nat(3u);
v___x_1376_ = lean_nat_mul(v___x_1375_, v_size_1369_);
v___x_1377_ = lean_nat_dec_lt(v___x_1376_, v_size_1370_);
lean_dec(v___x_1376_);
if (v___x_1377_ == 0)
{
lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1381_; 
lean_dec(v_l_1373_);
v___x_1378_ = lean_nat_add(v___x_1368_, v_size_1369_);
v___x_1379_ = lean_nat_add(v___x_1378_, v_size_1370_);
lean_dec(v___x_1378_);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 3, v_impl_1367_);
lean_ctor_set(v___x_1364_, 0, v___x_1379_);
v___x_1381_ = v___x_1364_;
goto v_reusejp_1380_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v___x_1379_);
lean_ctor_set(v_reuseFailAlloc_1382_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1382_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1382_, 3, v_impl_1367_);
lean_ctor_set(v_reuseFailAlloc_1382_, 4, v_r_1362_);
v___x_1381_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1380_;
}
v_reusejp_1380_:
{
return v___x_1381_;
}
}
else
{
lean_object* v___x_1384_; uint8_t v_isShared_1385_; uint8_t v_isSharedCheck_1446_; 
lean_inc(v_r_1374_);
lean_inc(v_v_1372_);
lean_inc(v_k_1371_);
lean_inc(v_size_1370_);
v_isSharedCheck_1446_ = !lean_is_exclusive(v_r_1362_);
if (v_isSharedCheck_1446_ == 0)
{
lean_object* v_unused_1447_; lean_object* v_unused_1448_; lean_object* v_unused_1449_; lean_object* v_unused_1450_; lean_object* v_unused_1451_; 
v_unused_1447_ = lean_ctor_get(v_r_1362_, 4);
lean_dec(v_unused_1447_);
v_unused_1448_ = lean_ctor_get(v_r_1362_, 3);
lean_dec(v_unused_1448_);
v_unused_1449_ = lean_ctor_get(v_r_1362_, 2);
lean_dec(v_unused_1449_);
v_unused_1450_ = lean_ctor_get(v_r_1362_, 1);
lean_dec(v_unused_1450_);
v_unused_1451_ = lean_ctor_get(v_r_1362_, 0);
lean_dec(v_unused_1451_);
v___x_1384_ = v_r_1362_;
v_isShared_1385_ = v_isSharedCheck_1446_;
goto v_resetjp_1383_;
}
else
{
lean_dec(v_r_1362_);
v___x_1384_ = lean_box(0);
v_isShared_1385_ = v_isSharedCheck_1446_;
goto v_resetjp_1383_;
}
v_resetjp_1383_:
{
lean_object* v_size_1386_; lean_object* v_k_1387_; lean_object* v_v_1388_; lean_object* v_l_1389_; lean_object* v_r_1390_; lean_object* v_size_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; uint8_t v___x_1394_; 
v_size_1386_ = lean_ctor_get(v_l_1373_, 0);
v_k_1387_ = lean_ctor_get(v_l_1373_, 1);
v_v_1388_ = lean_ctor_get(v_l_1373_, 2);
v_l_1389_ = lean_ctor_get(v_l_1373_, 3);
v_r_1390_ = lean_ctor_get(v_l_1373_, 4);
v_size_1391_ = lean_ctor_get(v_r_1374_, 0);
v___x_1392_ = lean_unsigned_to_nat(2u);
v___x_1393_ = lean_nat_mul(v___x_1392_, v_size_1391_);
v___x_1394_ = lean_nat_dec_lt(v_size_1386_, v___x_1393_);
lean_dec(v___x_1393_);
if (v___x_1394_ == 0)
{
lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1422_; 
lean_inc(v_r_1390_);
lean_inc(v_l_1389_);
lean_inc(v_v_1388_);
lean_inc(v_k_1387_);
v_isSharedCheck_1422_ = !lean_is_exclusive(v_l_1373_);
if (v_isSharedCheck_1422_ == 0)
{
lean_object* v_unused_1423_; lean_object* v_unused_1424_; lean_object* v_unused_1425_; lean_object* v_unused_1426_; lean_object* v_unused_1427_; 
v_unused_1423_ = lean_ctor_get(v_l_1373_, 4);
lean_dec(v_unused_1423_);
v_unused_1424_ = lean_ctor_get(v_l_1373_, 3);
lean_dec(v_unused_1424_);
v_unused_1425_ = lean_ctor_get(v_l_1373_, 2);
lean_dec(v_unused_1425_);
v_unused_1426_ = lean_ctor_get(v_l_1373_, 1);
lean_dec(v_unused_1426_);
v_unused_1427_ = lean_ctor_get(v_l_1373_, 0);
lean_dec(v_unused_1427_);
v___x_1396_ = v_l_1373_;
v_isShared_1397_ = v_isSharedCheck_1422_;
goto v_resetjp_1395_;
}
else
{
lean_dec(v_l_1373_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1422_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1412_; 
v___x_1398_ = lean_nat_add(v___x_1368_, v_size_1369_);
v___x_1399_ = lean_nat_add(v___x_1398_, v_size_1370_);
lean_dec(v_size_1370_);
if (lean_obj_tag(v_l_1389_) == 0)
{
lean_object* v_size_1420_; 
v_size_1420_ = lean_ctor_get(v_l_1389_, 0);
lean_inc(v_size_1420_);
v___y_1412_ = v_size_1420_;
goto v___jp_1411_;
}
else
{
lean_object* v___x_1421_; 
v___x_1421_ = lean_unsigned_to_nat(0u);
v___y_1412_ = v___x_1421_;
goto v___jp_1411_;
}
v___jp_1400_:
{
lean_object* v___x_1404_; lean_object* v___x_1406_; 
v___x_1404_ = lean_nat_add(v___y_1402_, v___y_1403_);
lean_dec(v___y_1403_);
lean_dec(v___y_1402_);
if (v_isShared_1397_ == 0)
{
lean_ctor_set(v___x_1396_, 4, v_r_1374_);
lean_ctor_set(v___x_1396_, 3, v_r_1390_);
lean_ctor_set(v___x_1396_, 2, v_v_1372_);
lean_ctor_set(v___x_1396_, 1, v_k_1371_);
lean_ctor_set(v___x_1396_, 0, v___x_1404_);
v___x_1406_ = v___x_1396_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1410_; 
v_reuseFailAlloc_1410_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1410_, 0, v___x_1404_);
lean_ctor_set(v_reuseFailAlloc_1410_, 1, v_k_1371_);
lean_ctor_set(v_reuseFailAlloc_1410_, 2, v_v_1372_);
lean_ctor_set(v_reuseFailAlloc_1410_, 3, v_r_1390_);
lean_ctor_set(v_reuseFailAlloc_1410_, 4, v_r_1374_);
v___x_1406_ = v_reuseFailAlloc_1410_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
lean_object* v___x_1408_; 
if (v_isShared_1385_ == 0)
{
lean_ctor_set(v___x_1384_, 4, v___x_1406_);
lean_ctor_set(v___x_1384_, 3, v___y_1401_);
lean_ctor_set(v___x_1384_, 2, v_v_1388_);
lean_ctor_set(v___x_1384_, 1, v_k_1387_);
lean_ctor_set(v___x_1384_, 0, v___x_1399_);
v___x_1408_ = v___x_1384_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v___x_1399_);
lean_ctor_set(v_reuseFailAlloc_1409_, 1, v_k_1387_);
lean_ctor_set(v_reuseFailAlloc_1409_, 2, v_v_1388_);
lean_ctor_set(v_reuseFailAlloc_1409_, 3, v___y_1401_);
lean_ctor_set(v_reuseFailAlloc_1409_, 4, v___x_1406_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
return v___x_1408_;
}
}
}
v___jp_1411_:
{
lean_object* v___x_1413_; lean_object* v___x_1415_; 
v___x_1413_ = lean_nat_add(v___x_1398_, v___y_1412_);
lean_dec(v___y_1412_);
lean_dec(v___x_1398_);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v_l_1389_);
lean_ctor_set(v___x_1364_, 3, v_impl_1367_);
lean_ctor_set(v___x_1364_, 0, v___x_1413_);
v___x_1415_ = v___x_1364_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v___x_1413_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1419_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1419_, 3, v_impl_1367_);
lean_ctor_set(v_reuseFailAlloc_1419_, 4, v_l_1389_);
v___x_1415_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1414_;
}
v_reusejp_1414_:
{
lean_object* v___x_1416_; 
v___x_1416_ = lean_nat_add(v___x_1368_, v_size_1391_);
if (lean_obj_tag(v_r_1390_) == 0)
{
lean_object* v_size_1417_; 
v_size_1417_ = lean_ctor_get(v_r_1390_, 0);
lean_inc(v_size_1417_);
v___y_1401_ = v___x_1415_;
v___y_1402_ = v___x_1416_;
v___y_1403_ = v_size_1417_;
goto v___jp_1400_;
}
else
{
lean_object* v___x_1418_; 
v___x_1418_ = lean_unsigned_to_nat(0u);
v___y_1401_ = v___x_1415_;
v___y_1402_ = v___x_1416_;
v___y_1403_ = v___x_1418_;
goto v___jp_1400_;
}
}
}
}
}
else
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1432_; 
lean_del_object(v___x_1364_);
v___x_1428_ = lean_nat_add(v___x_1368_, v_size_1369_);
v___x_1429_ = lean_nat_add(v___x_1428_, v_size_1370_);
lean_dec(v_size_1370_);
v___x_1430_ = lean_nat_add(v___x_1428_, v_size_1386_);
lean_dec(v___x_1428_);
lean_inc_ref(v_impl_1367_);
if (v_isShared_1385_ == 0)
{
lean_ctor_set(v___x_1384_, 4, v_l_1373_);
lean_ctor_set(v___x_1384_, 3, v_impl_1367_);
lean_ctor_set(v___x_1384_, 2, v_v_1360_);
lean_ctor_set(v___x_1384_, 1, v_k_1359_);
lean_ctor_set(v___x_1384_, 0, v___x_1430_);
v___x_1432_ = v___x_1384_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v___x_1430_);
lean_ctor_set(v_reuseFailAlloc_1445_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1445_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1445_, 3, v_impl_1367_);
lean_ctor_set(v_reuseFailAlloc_1445_, 4, v_l_1373_);
v___x_1432_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1439_; 
v_isSharedCheck_1439_ = !lean_is_exclusive(v_impl_1367_);
if (v_isSharedCheck_1439_ == 0)
{
lean_object* v_unused_1440_; lean_object* v_unused_1441_; lean_object* v_unused_1442_; lean_object* v_unused_1443_; lean_object* v_unused_1444_; 
v_unused_1440_ = lean_ctor_get(v_impl_1367_, 4);
lean_dec(v_unused_1440_);
v_unused_1441_ = lean_ctor_get(v_impl_1367_, 3);
lean_dec(v_unused_1441_);
v_unused_1442_ = lean_ctor_get(v_impl_1367_, 2);
lean_dec(v_unused_1442_);
v_unused_1443_ = lean_ctor_get(v_impl_1367_, 1);
lean_dec(v_unused_1443_);
v_unused_1444_ = lean_ctor_get(v_impl_1367_, 0);
lean_dec(v_unused_1444_);
v___x_1434_ = v_impl_1367_;
v_isShared_1435_ = v_isSharedCheck_1439_;
goto v_resetjp_1433_;
}
else
{
lean_dec(v_impl_1367_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1439_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v___x_1437_; 
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 4, v_r_1374_);
lean_ctor_set(v___x_1434_, 3, v___x_1432_);
lean_ctor_set(v___x_1434_, 2, v_v_1372_);
lean_ctor_set(v___x_1434_, 1, v_k_1371_);
lean_ctor_set(v___x_1434_, 0, v___x_1429_);
v___x_1437_ = v___x_1434_;
goto v_reusejp_1436_;
}
else
{
lean_object* v_reuseFailAlloc_1438_; 
v_reuseFailAlloc_1438_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1438_, 0, v___x_1429_);
lean_ctor_set(v_reuseFailAlloc_1438_, 1, v_k_1371_);
lean_ctor_set(v_reuseFailAlloc_1438_, 2, v_v_1372_);
lean_ctor_set(v_reuseFailAlloc_1438_, 3, v___x_1432_);
lean_ctor_set(v_reuseFailAlloc_1438_, 4, v_r_1374_);
v___x_1437_ = v_reuseFailAlloc_1438_;
goto v_reusejp_1436_;
}
v_reusejp_1436_:
{
return v___x_1437_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1452_; lean_object* v___x_1453_; lean_object* v___x_1455_; 
v_size_1452_ = lean_ctor_get(v_impl_1367_, 0);
v___x_1453_ = lean_nat_add(v___x_1368_, v_size_1452_);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 3, v_impl_1367_);
lean_ctor_set(v___x_1364_, 0, v___x_1453_);
v___x_1455_ = v___x_1364_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v___x_1453_);
lean_ctor_set(v_reuseFailAlloc_1456_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1456_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1456_, 3, v_impl_1367_);
lean_ctor_set(v_reuseFailAlloc_1456_, 4, v_r_1362_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
else
{
if (lean_obj_tag(v_r_1362_) == 0)
{
lean_object* v_l_1457_; 
v_l_1457_ = lean_ctor_get(v_r_1362_, 3);
lean_inc(v_l_1457_);
if (lean_obj_tag(v_l_1457_) == 0)
{
lean_object* v_r_1458_; 
v_r_1458_ = lean_ctor_get(v_r_1362_, 4);
lean_inc(v_r_1458_);
if (lean_obj_tag(v_r_1458_) == 0)
{
lean_object* v_size_1459_; lean_object* v_k_1460_; lean_object* v_v_1461_; lean_object* v___x_1463_; uint8_t v_isShared_1464_; uint8_t v_isSharedCheck_1474_; 
v_size_1459_ = lean_ctor_get(v_r_1362_, 0);
v_k_1460_ = lean_ctor_get(v_r_1362_, 1);
v_v_1461_ = lean_ctor_get(v_r_1362_, 2);
v_isSharedCheck_1474_ = !lean_is_exclusive(v_r_1362_);
if (v_isSharedCheck_1474_ == 0)
{
lean_object* v_unused_1475_; lean_object* v_unused_1476_; 
v_unused_1475_ = lean_ctor_get(v_r_1362_, 4);
lean_dec(v_unused_1475_);
v_unused_1476_ = lean_ctor_get(v_r_1362_, 3);
lean_dec(v_unused_1476_);
v___x_1463_ = v_r_1362_;
v_isShared_1464_ = v_isSharedCheck_1474_;
goto v_resetjp_1462_;
}
else
{
lean_inc(v_v_1461_);
lean_inc(v_k_1460_);
lean_inc(v_size_1459_);
lean_dec(v_r_1362_);
v___x_1463_ = lean_box(0);
v_isShared_1464_ = v_isSharedCheck_1474_;
goto v_resetjp_1462_;
}
v_resetjp_1462_:
{
lean_object* v_size_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1469_; 
v_size_1465_ = lean_ctor_get(v_l_1457_, 0);
v___x_1466_ = lean_nat_add(v___x_1368_, v_size_1459_);
lean_dec(v_size_1459_);
v___x_1467_ = lean_nat_add(v___x_1368_, v_size_1465_);
if (v_isShared_1464_ == 0)
{
lean_ctor_set(v___x_1463_, 4, v_l_1457_);
lean_ctor_set(v___x_1463_, 3, v_impl_1367_);
lean_ctor_set(v___x_1463_, 2, v_v_1360_);
lean_ctor_set(v___x_1463_, 1, v_k_1359_);
lean_ctor_set(v___x_1463_, 0, v___x_1467_);
v___x_1469_ = v___x_1463_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v___x_1467_);
lean_ctor_set(v_reuseFailAlloc_1473_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1473_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1473_, 3, v_impl_1367_);
lean_ctor_set(v_reuseFailAlloc_1473_, 4, v_l_1457_);
v___x_1469_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
lean_object* v___x_1471_; 
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v_r_1458_);
lean_ctor_set(v___x_1364_, 3, v___x_1469_);
lean_ctor_set(v___x_1364_, 2, v_v_1461_);
lean_ctor_set(v___x_1364_, 1, v_k_1460_);
lean_ctor_set(v___x_1364_, 0, v___x_1466_);
v___x_1471_ = v___x_1364_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v___x_1466_);
lean_ctor_set(v_reuseFailAlloc_1472_, 1, v_k_1460_);
lean_ctor_set(v_reuseFailAlloc_1472_, 2, v_v_1461_);
lean_ctor_set(v_reuseFailAlloc_1472_, 3, v___x_1469_);
lean_ctor_set(v_reuseFailAlloc_1472_, 4, v_r_1458_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
return v___x_1471_;
}
}
}
}
else
{
lean_object* v_k_1477_; lean_object* v_v_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1501_; 
v_k_1477_ = lean_ctor_get(v_r_1362_, 1);
v_v_1478_ = lean_ctor_get(v_r_1362_, 2);
v_isSharedCheck_1501_ = !lean_is_exclusive(v_r_1362_);
if (v_isSharedCheck_1501_ == 0)
{
lean_object* v_unused_1502_; lean_object* v_unused_1503_; lean_object* v_unused_1504_; 
v_unused_1502_ = lean_ctor_get(v_r_1362_, 4);
lean_dec(v_unused_1502_);
v_unused_1503_ = lean_ctor_get(v_r_1362_, 3);
lean_dec(v_unused_1503_);
v_unused_1504_ = lean_ctor_get(v_r_1362_, 0);
lean_dec(v_unused_1504_);
v___x_1480_ = v_r_1362_;
v_isShared_1481_ = v_isSharedCheck_1501_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_v_1478_);
lean_inc(v_k_1477_);
lean_dec(v_r_1362_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1501_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
lean_object* v_k_1482_; lean_object* v_v_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1497_; 
v_k_1482_ = lean_ctor_get(v_l_1457_, 1);
v_v_1483_ = lean_ctor_get(v_l_1457_, 2);
v_isSharedCheck_1497_ = !lean_is_exclusive(v_l_1457_);
if (v_isSharedCheck_1497_ == 0)
{
lean_object* v_unused_1498_; lean_object* v_unused_1499_; lean_object* v_unused_1500_; 
v_unused_1498_ = lean_ctor_get(v_l_1457_, 4);
lean_dec(v_unused_1498_);
v_unused_1499_ = lean_ctor_get(v_l_1457_, 3);
lean_dec(v_unused_1499_);
v_unused_1500_ = lean_ctor_get(v_l_1457_, 0);
lean_dec(v_unused_1500_);
v___x_1485_ = v_l_1457_;
v_isShared_1486_ = v_isSharedCheck_1497_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_v_1483_);
lean_inc(v_k_1482_);
lean_dec(v_l_1457_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1497_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v___x_1487_; lean_object* v___x_1489_; 
v___x_1487_ = lean_unsigned_to_nat(3u);
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 4, v_r_1458_);
lean_ctor_set(v___x_1485_, 3, v_r_1458_);
lean_ctor_set(v___x_1485_, 2, v_v_1360_);
lean_ctor_set(v___x_1485_, 1, v_k_1359_);
lean_ctor_set(v___x_1485_, 0, v___x_1368_);
v___x_1489_ = v___x_1485_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v___x_1368_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1496_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1496_, 3, v_r_1458_);
lean_ctor_set(v_reuseFailAlloc_1496_, 4, v_r_1458_);
v___x_1489_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
lean_object* v___x_1491_; 
if (v_isShared_1481_ == 0)
{
lean_ctor_set(v___x_1480_, 3, v_r_1458_);
lean_ctor_set(v___x_1480_, 0, v___x_1368_);
v___x_1491_ = v___x_1480_;
goto v_reusejp_1490_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v___x_1368_);
lean_ctor_set(v_reuseFailAlloc_1495_, 1, v_k_1477_);
lean_ctor_set(v_reuseFailAlloc_1495_, 2, v_v_1478_);
lean_ctor_set(v_reuseFailAlloc_1495_, 3, v_r_1458_);
lean_ctor_set(v_reuseFailAlloc_1495_, 4, v_r_1458_);
v___x_1491_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1490_;
}
v_reusejp_1490_:
{
lean_object* v___x_1493_; 
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v___x_1491_);
lean_ctor_set(v___x_1364_, 3, v___x_1489_);
lean_ctor_set(v___x_1364_, 2, v_v_1483_);
lean_ctor_set(v___x_1364_, 1, v_k_1482_);
lean_ctor_set(v___x_1364_, 0, v___x_1487_);
v___x_1493_ = v___x_1364_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v___x_1487_);
lean_ctor_set(v_reuseFailAlloc_1494_, 1, v_k_1482_);
lean_ctor_set(v_reuseFailAlloc_1494_, 2, v_v_1483_);
lean_ctor_set(v_reuseFailAlloc_1494_, 3, v___x_1489_);
lean_ctor_set(v_reuseFailAlloc_1494_, 4, v___x_1491_);
v___x_1493_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
return v___x_1493_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_1505_; 
v_r_1505_ = lean_ctor_get(v_r_1362_, 4);
lean_inc(v_r_1505_);
if (lean_obj_tag(v_r_1505_) == 0)
{
lean_object* v_k_1506_; lean_object* v_v_1507_; lean_object* v___x_1509_; uint8_t v_isShared_1510_; uint8_t v_isSharedCheck_1518_; 
v_k_1506_ = lean_ctor_get(v_r_1362_, 1);
v_v_1507_ = lean_ctor_get(v_r_1362_, 2);
v_isSharedCheck_1518_ = !lean_is_exclusive(v_r_1362_);
if (v_isSharedCheck_1518_ == 0)
{
lean_object* v_unused_1519_; lean_object* v_unused_1520_; lean_object* v_unused_1521_; 
v_unused_1519_ = lean_ctor_get(v_r_1362_, 4);
lean_dec(v_unused_1519_);
v_unused_1520_ = lean_ctor_get(v_r_1362_, 3);
lean_dec(v_unused_1520_);
v_unused_1521_ = lean_ctor_get(v_r_1362_, 0);
lean_dec(v_unused_1521_);
v___x_1509_ = v_r_1362_;
v_isShared_1510_ = v_isSharedCheck_1518_;
goto v_resetjp_1508_;
}
else
{
lean_inc(v_v_1507_);
lean_inc(v_k_1506_);
lean_dec(v_r_1362_);
v___x_1509_ = lean_box(0);
v_isShared_1510_ = v_isSharedCheck_1518_;
goto v_resetjp_1508_;
}
v_resetjp_1508_:
{
lean_object* v___x_1511_; lean_object* v___x_1513_; 
v___x_1511_ = lean_unsigned_to_nat(3u);
if (v_isShared_1510_ == 0)
{
lean_ctor_set(v___x_1509_, 4, v_l_1457_);
lean_ctor_set(v___x_1509_, 2, v_v_1360_);
lean_ctor_set(v___x_1509_, 1, v_k_1359_);
lean_ctor_set(v___x_1509_, 0, v___x_1368_);
v___x_1513_ = v___x_1509_;
goto v_reusejp_1512_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v___x_1368_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1517_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1517_, 3, v_l_1457_);
lean_ctor_set(v_reuseFailAlloc_1517_, 4, v_l_1457_);
v___x_1513_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1512_;
}
v_reusejp_1512_:
{
lean_object* v___x_1515_; 
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v_r_1505_);
lean_ctor_set(v___x_1364_, 3, v___x_1513_);
lean_ctor_set(v___x_1364_, 2, v_v_1507_);
lean_ctor_set(v___x_1364_, 1, v_k_1506_);
lean_ctor_set(v___x_1364_, 0, v___x_1511_);
v___x_1515_ = v___x_1364_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___x_1511_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v_k_1506_);
lean_ctor_set(v_reuseFailAlloc_1516_, 2, v_v_1507_);
lean_ctor_set(v_reuseFailAlloc_1516_, 3, v___x_1513_);
lean_ctor_set(v_reuseFailAlloc_1516_, 4, v_r_1505_);
v___x_1515_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
return v___x_1515_;
}
}
}
}
else
{
lean_object* v_size_1522_; lean_object* v_k_1523_; lean_object* v_v_1524_; lean_object* v___x_1526_; uint8_t v_isShared_1527_; uint8_t v_isSharedCheck_1535_; 
v_size_1522_ = lean_ctor_get(v_r_1362_, 0);
v_k_1523_ = lean_ctor_get(v_r_1362_, 1);
v_v_1524_ = lean_ctor_get(v_r_1362_, 2);
v_isSharedCheck_1535_ = !lean_is_exclusive(v_r_1362_);
if (v_isSharedCheck_1535_ == 0)
{
lean_object* v_unused_1536_; lean_object* v_unused_1537_; 
v_unused_1536_ = lean_ctor_get(v_r_1362_, 4);
lean_dec(v_unused_1536_);
v_unused_1537_ = lean_ctor_get(v_r_1362_, 3);
lean_dec(v_unused_1537_);
v___x_1526_ = v_r_1362_;
v_isShared_1527_ = v_isSharedCheck_1535_;
goto v_resetjp_1525_;
}
else
{
lean_inc(v_v_1524_);
lean_inc(v_k_1523_);
lean_inc(v_size_1522_);
lean_dec(v_r_1362_);
v___x_1526_ = lean_box(0);
v_isShared_1527_ = v_isSharedCheck_1535_;
goto v_resetjp_1525_;
}
v_resetjp_1525_:
{
lean_object* v___x_1529_; 
if (v_isShared_1527_ == 0)
{
lean_ctor_set(v___x_1526_, 3, v_r_1505_);
v___x_1529_ = v___x_1526_;
goto v_reusejp_1528_;
}
else
{
lean_object* v_reuseFailAlloc_1534_; 
v_reuseFailAlloc_1534_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1534_, 0, v_size_1522_);
lean_ctor_set(v_reuseFailAlloc_1534_, 1, v_k_1523_);
lean_ctor_set(v_reuseFailAlloc_1534_, 2, v_v_1524_);
lean_ctor_set(v_reuseFailAlloc_1534_, 3, v_r_1505_);
lean_ctor_set(v_reuseFailAlloc_1534_, 4, v_r_1505_);
v___x_1529_ = v_reuseFailAlloc_1534_;
goto v_reusejp_1528_;
}
v_reusejp_1528_:
{
lean_object* v___x_1530_; lean_object* v___x_1532_; 
v___x_1530_ = lean_unsigned_to_nat(2u);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v___x_1529_);
lean_ctor_set(v___x_1364_, 3, v_r_1505_);
lean_ctor_set(v___x_1364_, 0, v___x_1530_);
v___x_1532_ = v___x_1364_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v___x_1530_);
lean_ctor_set(v_reuseFailAlloc_1533_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1533_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1533_, 3, v_r_1505_);
lean_ctor_set(v_reuseFailAlloc_1533_, 4, v___x_1529_);
v___x_1532_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
return v___x_1532_;
}
}
}
}
}
}
else
{
lean_object* v___x_1539_; 
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 3, v_r_1362_);
lean_ctor_set(v___x_1364_, 0, v___x_1368_);
v___x_1539_ = v___x_1364_;
goto v_reusejp_1538_;
}
else
{
lean_object* v_reuseFailAlloc_1540_; 
v_reuseFailAlloc_1540_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1540_, 0, v___x_1368_);
lean_ctor_set(v_reuseFailAlloc_1540_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1540_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1540_, 3, v_r_1362_);
lean_ctor_set(v_reuseFailAlloc_1540_, 4, v_r_1362_);
v___x_1539_ = v_reuseFailAlloc_1540_;
goto v_reusejp_1538_;
}
v_reusejp_1538_:
{
return v___x_1539_;
}
}
}
}
case 1:
{
lean_del_object(v___x_1364_);
lean_dec(v_v_1360_);
lean_dec(v_k_1359_);
if (lean_obj_tag(v_l_1361_) == 0)
{
if (lean_obj_tag(v_r_1362_) == 0)
{
lean_object* v_size_1541_; lean_object* v_k_1542_; lean_object* v_v_1543_; lean_object* v_l_1544_; lean_object* v_r_1545_; lean_object* v_size_1546_; lean_object* v_k_1547_; lean_object* v_v_1548_; lean_object* v_l_1549_; lean_object* v_r_1550_; lean_object* v___x_1551_; uint8_t v___x_1552_; 
v_size_1541_ = lean_ctor_get(v_l_1361_, 0);
v_k_1542_ = lean_ctor_get(v_l_1361_, 1);
v_v_1543_ = lean_ctor_get(v_l_1361_, 2);
v_l_1544_ = lean_ctor_get(v_l_1361_, 3);
v_r_1545_ = lean_ctor_get(v_l_1361_, 4);
lean_inc(v_r_1545_);
v_size_1546_ = lean_ctor_get(v_r_1362_, 0);
v_k_1547_ = lean_ctor_get(v_r_1362_, 1);
v_v_1548_ = lean_ctor_get(v_r_1362_, 2);
v_l_1549_ = lean_ctor_get(v_r_1362_, 3);
lean_inc(v_l_1549_);
v_r_1550_ = lean_ctor_get(v_r_1362_, 4);
v___x_1551_ = lean_unsigned_to_nat(1u);
v___x_1552_ = lean_nat_dec_lt(v_size_1541_, v_size_1546_);
if (v___x_1552_ == 0)
{
lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1688_; 
lean_inc(v_l_1544_);
lean_inc(v_v_1543_);
lean_inc(v_k_1542_);
v_isSharedCheck_1688_ = !lean_is_exclusive(v_l_1361_);
if (v_isSharedCheck_1688_ == 0)
{
lean_object* v_unused_1689_; lean_object* v_unused_1690_; lean_object* v_unused_1691_; lean_object* v_unused_1692_; lean_object* v_unused_1693_; 
v_unused_1689_ = lean_ctor_get(v_l_1361_, 4);
lean_dec(v_unused_1689_);
v_unused_1690_ = lean_ctor_get(v_l_1361_, 3);
lean_dec(v_unused_1690_);
v_unused_1691_ = lean_ctor_get(v_l_1361_, 2);
lean_dec(v_unused_1691_);
v_unused_1692_ = lean_ctor_get(v_l_1361_, 1);
lean_dec(v_unused_1692_);
v_unused_1693_ = lean_ctor_get(v_l_1361_, 0);
lean_dec(v_unused_1693_);
v___x_1554_ = v_l_1361_;
v_isShared_1555_ = v_isSharedCheck_1688_;
goto v_resetjp_1553_;
}
else
{
lean_dec(v_l_1361_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1688_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1556_; lean_object* v_tree_1557_; 
v___x_1556_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_1542_, v_v_1543_, v_l_1544_, v_r_1545_);
v_tree_1557_ = lean_ctor_get(v___x_1556_, 2);
if (lean_obj_tag(v_tree_1557_) == 0)
{
lean_object* v_k_1558_; lean_object* v_v_1559_; lean_object* v_size_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; uint8_t v___x_1563_; 
lean_inc_ref(v_tree_1557_);
v_k_1558_ = lean_ctor_get(v___x_1556_, 0);
lean_inc(v_k_1558_);
v_v_1559_ = lean_ctor_get(v___x_1556_, 1);
lean_inc(v_v_1559_);
lean_dec_ref(v___x_1556_);
v_size_1560_ = lean_ctor_get(v_tree_1557_, 0);
v___x_1561_ = lean_unsigned_to_nat(3u);
v___x_1562_ = lean_nat_mul(v___x_1561_, v_size_1560_);
v___x_1563_ = lean_nat_dec_lt(v___x_1562_, v_size_1546_);
lean_dec(v___x_1562_);
if (v___x_1563_ == 0)
{
lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1567_; 
lean_dec(v_l_1549_);
v___x_1564_ = lean_nat_add(v___x_1551_, v_size_1560_);
v___x_1565_ = lean_nat_add(v___x_1564_, v_size_1546_);
lean_dec(v___x_1564_);
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 4, v_r_1362_);
lean_ctor_set(v___x_1554_, 3, v_tree_1557_);
lean_ctor_set(v___x_1554_, 2, v_v_1559_);
lean_ctor_set(v___x_1554_, 1, v_k_1558_);
lean_ctor_set(v___x_1554_, 0, v___x_1565_);
v___x_1567_ = v___x_1554_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v___x_1565_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v_k_1558_);
lean_ctor_set(v_reuseFailAlloc_1568_, 2, v_v_1559_);
lean_ctor_set(v_reuseFailAlloc_1568_, 3, v_tree_1557_);
lean_ctor_set(v_reuseFailAlloc_1568_, 4, v_r_1362_);
v___x_1567_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
return v___x_1567_;
}
}
else
{
lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1623_; 
lean_inc(v_r_1550_);
lean_inc(v_v_1548_);
lean_inc(v_k_1547_);
lean_inc(v_size_1546_);
v_isSharedCheck_1623_ = !lean_is_exclusive(v_r_1362_);
if (v_isSharedCheck_1623_ == 0)
{
lean_object* v_unused_1624_; lean_object* v_unused_1625_; lean_object* v_unused_1626_; lean_object* v_unused_1627_; lean_object* v_unused_1628_; 
v_unused_1624_ = lean_ctor_get(v_r_1362_, 4);
lean_dec(v_unused_1624_);
v_unused_1625_ = lean_ctor_get(v_r_1362_, 3);
lean_dec(v_unused_1625_);
v_unused_1626_ = lean_ctor_get(v_r_1362_, 2);
lean_dec(v_unused_1626_);
v_unused_1627_ = lean_ctor_get(v_r_1362_, 1);
lean_dec(v_unused_1627_);
v_unused_1628_ = lean_ctor_get(v_r_1362_, 0);
lean_dec(v_unused_1628_);
v___x_1570_ = v_r_1362_;
v_isShared_1571_ = v_isSharedCheck_1623_;
goto v_resetjp_1569_;
}
else
{
lean_dec(v_r_1362_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1623_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v_size_1572_; lean_object* v_k_1573_; lean_object* v_v_1574_; lean_object* v_l_1575_; lean_object* v_r_1576_; lean_object* v_size_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; uint8_t v___x_1580_; 
v_size_1572_ = lean_ctor_get(v_l_1549_, 0);
v_k_1573_ = lean_ctor_get(v_l_1549_, 1);
v_v_1574_ = lean_ctor_get(v_l_1549_, 2);
v_l_1575_ = lean_ctor_get(v_l_1549_, 3);
v_r_1576_ = lean_ctor_get(v_l_1549_, 4);
v_size_1577_ = lean_ctor_get(v_r_1550_, 0);
v___x_1578_ = lean_unsigned_to_nat(2u);
v___x_1579_ = lean_nat_mul(v___x_1578_, v_size_1577_);
v___x_1580_ = lean_nat_dec_lt(v_size_1572_, v___x_1579_);
lean_dec(v___x_1579_);
if (v___x_1580_ == 0)
{
lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1608_; 
lean_inc(v_r_1576_);
lean_inc(v_l_1575_);
lean_inc(v_v_1574_);
lean_inc(v_k_1573_);
v_isSharedCheck_1608_ = !lean_is_exclusive(v_l_1549_);
if (v_isSharedCheck_1608_ == 0)
{
lean_object* v_unused_1609_; lean_object* v_unused_1610_; lean_object* v_unused_1611_; lean_object* v_unused_1612_; lean_object* v_unused_1613_; 
v_unused_1609_ = lean_ctor_get(v_l_1549_, 4);
lean_dec(v_unused_1609_);
v_unused_1610_ = lean_ctor_get(v_l_1549_, 3);
lean_dec(v_unused_1610_);
v_unused_1611_ = lean_ctor_get(v_l_1549_, 2);
lean_dec(v_unused_1611_);
v_unused_1612_ = lean_ctor_get(v_l_1549_, 1);
lean_dec(v_unused_1612_);
v_unused_1613_ = lean_ctor_get(v_l_1549_, 0);
lean_dec(v_unused_1613_);
v___x_1582_ = v_l_1549_;
v_isShared_1583_ = v_isSharedCheck_1608_;
goto v_resetjp_1581_;
}
else
{
lean_dec(v_l_1549_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1608_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___y_1587_; lean_object* v___y_1588_; lean_object* v___y_1589_; lean_object* v___y_1598_; 
v___x_1584_ = lean_nat_add(v___x_1551_, v_size_1560_);
v___x_1585_ = lean_nat_add(v___x_1584_, v_size_1546_);
lean_dec(v_size_1546_);
if (lean_obj_tag(v_l_1575_) == 0)
{
lean_object* v_size_1606_; 
v_size_1606_ = lean_ctor_get(v_l_1575_, 0);
lean_inc(v_size_1606_);
v___y_1598_ = v_size_1606_;
goto v___jp_1597_;
}
else
{
lean_object* v___x_1607_; 
v___x_1607_ = lean_unsigned_to_nat(0u);
v___y_1598_ = v___x_1607_;
goto v___jp_1597_;
}
v___jp_1586_:
{
lean_object* v___x_1590_; lean_object* v___x_1592_; 
v___x_1590_ = lean_nat_add(v___y_1588_, v___y_1589_);
lean_dec(v___y_1589_);
lean_dec(v___y_1588_);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 4, v_r_1550_);
lean_ctor_set(v___x_1582_, 3, v_r_1576_);
lean_ctor_set(v___x_1582_, 2, v_v_1548_);
lean_ctor_set(v___x_1582_, 1, v_k_1547_);
lean_ctor_set(v___x_1582_, 0, v___x_1590_);
v___x_1592_ = v___x_1582_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v___x_1590_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v_k_1547_);
lean_ctor_set(v_reuseFailAlloc_1596_, 2, v_v_1548_);
lean_ctor_set(v_reuseFailAlloc_1596_, 3, v_r_1576_);
lean_ctor_set(v_reuseFailAlloc_1596_, 4, v_r_1550_);
v___x_1592_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
lean_object* v___x_1594_; 
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 4, v___x_1592_);
lean_ctor_set(v___x_1570_, 3, v___y_1587_);
lean_ctor_set(v___x_1570_, 2, v_v_1574_);
lean_ctor_set(v___x_1570_, 1, v_k_1573_);
lean_ctor_set(v___x_1570_, 0, v___x_1585_);
v___x_1594_ = v___x_1570_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v___x_1585_);
lean_ctor_set(v_reuseFailAlloc_1595_, 1, v_k_1573_);
lean_ctor_set(v_reuseFailAlloc_1595_, 2, v_v_1574_);
lean_ctor_set(v_reuseFailAlloc_1595_, 3, v___y_1587_);
lean_ctor_set(v_reuseFailAlloc_1595_, 4, v___x_1592_);
v___x_1594_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
return v___x_1594_;
}
}
}
v___jp_1597_:
{
lean_object* v___x_1599_; lean_object* v___x_1601_; 
v___x_1599_ = lean_nat_add(v___x_1584_, v___y_1598_);
lean_dec(v___y_1598_);
lean_dec(v___x_1584_);
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 4, v_l_1575_);
lean_ctor_set(v___x_1554_, 3, v_tree_1557_);
lean_ctor_set(v___x_1554_, 2, v_v_1559_);
lean_ctor_set(v___x_1554_, 1, v_k_1558_);
lean_ctor_set(v___x_1554_, 0, v___x_1599_);
v___x_1601_ = v___x_1554_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1605_; 
v_reuseFailAlloc_1605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1605_, 0, v___x_1599_);
lean_ctor_set(v_reuseFailAlloc_1605_, 1, v_k_1558_);
lean_ctor_set(v_reuseFailAlloc_1605_, 2, v_v_1559_);
lean_ctor_set(v_reuseFailAlloc_1605_, 3, v_tree_1557_);
lean_ctor_set(v_reuseFailAlloc_1605_, 4, v_l_1575_);
v___x_1601_ = v_reuseFailAlloc_1605_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
lean_object* v___x_1602_; 
v___x_1602_ = lean_nat_add(v___x_1551_, v_size_1577_);
if (lean_obj_tag(v_r_1576_) == 0)
{
lean_object* v_size_1603_; 
v_size_1603_ = lean_ctor_get(v_r_1576_, 0);
lean_inc(v_size_1603_);
v___y_1587_ = v___x_1601_;
v___y_1588_ = v___x_1602_;
v___y_1589_ = v_size_1603_;
goto v___jp_1586_;
}
else
{
lean_object* v___x_1604_; 
v___x_1604_ = lean_unsigned_to_nat(0u);
v___y_1587_ = v___x_1601_;
v___y_1588_ = v___x_1602_;
v___y_1589_ = v___x_1604_;
goto v___jp_1586_;
}
}
}
}
}
else
{
lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1618_; 
v___x_1614_ = lean_nat_add(v___x_1551_, v_size_1560_);
v___x_1615_ = lean_nat_add(v___x_1614_, v_size_1546_);
lean_dec(v_size_1546_);
v___x_1616_ = lean_nat_add(v___x_1614_, v_size_1572_);
lean_dec(v___x_1614_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 4, v_l_1549_);
lean_ctor_set(v___x_1570_, 3, v_tree_1557_);
lean_ctor_set(v___x_1570_, 2, v_v_1559_);
lean_ctor_set(v___x_1570_, 1, v_k_1558_);
lean_ctor_set(v___x_1570_, 0, v___x_1616_);
v___x_1618_ = v___x_1570_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v___x_1616_);
lean_ctor_set(v_reuseFailAlloc_1622_, 1, v_k_1558_);
lean_ctor_set(v_reuseFailAlloc_1622_, 2, v_v_1559_);
lean_ctor_set(v_reuseFailAlloc_1622_, 3, v_tree_1557_);
lean_ctor_set(v_reuseFailAlloc_1622_, 4, v_l_1549_);
v___x_1618_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
lean_object* v___x_1620_; 
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 4, v_r_1550_);
lean_ctor_set(v___x_1554_, 3, v___x_1618_);
lean_ctor_set(v___x_1554_, 2, v_v_1548_);
lean_ctor_set(v___x_1554_, 1, v_k_1547_);
lean_ctor_set(v___x_1554_, 0, v___x_1615_);
v___x_1620_ = v___x_1554_;
goto v_reusejp_1619_;
}
else
{
lean_object* v_reuseFailAlloc_1621_; 
v_reuseFailAlloc_1621_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1621_, 0, v___x_1615_);
lean_ctor_set(v_reuseFailAlloc_1621_, 1, v_k_1547_);
lean_ctor_set(v_reuseFailAlloc_1621_, 2, v_v_1548_);
lean_ctor_set(v_reuseFailAlloc_1621_, 3, v___x_1618_);
lean_ctor_set(v_reuseFailAlloc_1621_, 4, v_r_1550_);
v___x_1620_ = v_reuseFailAlloc_1621_;
goto v_reusejp_1619_;
}
v_reusejp_1619_:
{
return v___x_1620_;
}
}
}
}
}
}
else
{
lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1682_; 
lean_inc(v_r_1550_);
lean_inc(v_v_1548_);
lean_inc(v_k_1547_);
lean_inc(v_size_1546_);
v_isSharedCheck_1682_ = !lean_is_exclusive(v_r_1362_);
if (v_isSharedCheck_1682_ == 0)
{
lean_object* v_unused_1683_; lean_object* v_unused_1684_; lean_object* v_unused_1685_; lean_object* v_unused_1686_; lean_object* v_unused_1687_; 
v_unused_1683_ = lean_ctor_get(v_r_1362_, 4);
lean_dec(v_unused_1683_);
v_unused_1684_ = lean_ctor_get(v_r_1362_, 3);
lean_dec(v_unused_1684_);
v_unused_1685_ = lean_ctor_get(v_r_1362_, 2);
lean_dec(v_unused_1685_);
v_unused_1686_ = lean_ctor_get(v_r_1362_, 1);
lean_dec(v_unused_1686_);
v_unused_1687_ = lean_ctor_get(v_r_1362_, 0);
lean_dec(v_unused_1687_);
v___x_1630_ = v_r_1362_;
v_isShared_1631_ = v_isSharedCheck_1682_;
goto v_resetjp_1629_;
}
else
{
lean_dec(v_r_1362_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1682_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
if (lean_obj_tag(v_l_1549_) == 0)
{
if (lean_obj_tag(v_r_1550_) == 0)
{
lean_object* v_k_1632_; lean_object* v_v_1633_; lean_object* v_size_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1638_; 
lean_inc(v_tree_1557_);
v_k_1632_ = lean_ctor_get(v___x_1556_, 0);
lean_inc(v_k_1632_);
v_v_1633_ = lean_ctor_get(v___x_1556_, 1);
lean_inc(v_v_1633_);
lean_dec_ref(v___x_1556_);
v_size_1634_ = lean_ctor_get(v_l_1549_, 0);
v___x_1635_ = lean_nat_add(v___x_1551_, v_size_1546_);
lean_dec(v_size_1546_);
v___x_1636_ = lean_nat_add(v___x_1551_, v_size_1634_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 4, v_l_1549_);
lean_ctor_set(v___x_1630_, 3, v_tree_1557_);
lean_ctor_set(v___x_1630_, 2, v_v_1633_);
lean_ctor_set(v___x_1630_, 1, v_k_1632_);
lean_ctor_set(v___x_1630_, 0, v___x_1636_);
v___x_1638_ = v___x_1630_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v___x_1636_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v_k_1632_);
lean_ctor_set(v_reuseFailAlloc_1642_, 2, v_v_1633_);
lean_ctor_set(v_reuseFailAlloc_1642_, 3, v_tree_1557_);
lean_ctor_set(v_reuseFailAlloc_1642_, 4, v_l_1549_);
v___x_1638_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
lean_object* v___x_1640_; 
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 4, v_r_1550_);
lean_ctor_set(v___x_1554_, 3, v___x_1638_);
lean_ctor_set(v___x_1554_, 2, v_v_1548_);
lean_ctor_set(v___x_1554_, 1, v_k_1547_);
lean_ctor_set(v___x_1554_, 0, v___x_1635_);
v___x_1640_ = v___x_1554_;
goto v_reusejp_1639_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v___x_1635_);
lean_ctor_set(v_reuseFailAlloc_1641_, 1, v_k_1547_);
lean_ctor_set(v_reuseFailAlloc_1641_, 2, v_v_1548_);
lean_ctor_set(v_reuseFailAlloc_1641_, 3, v___x_1638_);
lean_ctor_set(v_reuseFailAlloc_1641_, 4, v_r_1550_);
v___x_1640_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1639_;
}
v_reusejp_1639_:
{
return v___x_1640_;
}
}
}
else
{
lean_object* v_k_1643_; lean_object* v_v_1644_; lean_object* v_k_1645_; lean_object* v_v_1646_; lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1660_; 
lean_dec(v_size_1546_);
v_k_1643_ = lean_ctor_get(v___x_1556_, 0);
lean_inc(v_k_1643_);
v_v_1644_ = lean_ctor_get(v___x_1556_, 1);
lean_inc(v_v_1644_);
lean_dec_ref(v___x_1556_);
v_k_1645_ = lean_ctor_get(v_l_1549_, 1);
v_v_1646_ = lean_ctor_get(v_l_1549_, 2);
v_isSharedCheck_1660_ = !lean_is_exclusive(v_l_1549_);
if (v_isSharedCheck_1660_ == 0)
{
lean_object* v_unused_1661_; lean_object* v_unused_1662_; lean_object* v_unused_1663_; 
v_unused_1661_ = lean_ctor_get(v_l_1549_, 4);
lean_dec(v_unused_1661_);
v_unused_1662_ = lean_ctor_get(v_l_1549_, 3);
lean_dec(v_unused_1662_);
v_unused_1663_ = lean_ctor_get(v_l_1549_, 0);
lean_dec(v_unused_1663_);
v___x_1648_ = v_l_1549_;
v_isShared_1649_ = v_isSharedCheck_1660_;
goto v_resetjp_1647_;
}
else
{
lean_inc(v_v_1646_);
lean_inc(v_k_1645_);
lean_dec(v_l_1549_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1660_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v___x_1650_; lean_object* v___x_1652_; 
v___x_1650_ = lean_unsigned_to_nat(3u);
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 4, v_r_1550_);
lean_ctor_set(v___x_1648_, 3, v_r_1550_);
lean_ctor_set(v___x_1648_, 2, v_v_1644_);
lean_ctor_set(v___x_1648_, 1, v_k_1643_);
lean_ctor_set(v___x_1648_, 0, v___x_1551_);
v___x_1652_ = v___x_1648_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v___x_1551_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v_k_1643_);
lean_ctor_set(v_reuseFailAlloc_1659_, 2, v_v_1644_);
lean_ctor_set(v_reuseFailAlloc_1659_, 3, v_r_1550_);
lean_ctor_set(v_reuseFailAlloc_1659_, 4, v_r_1550_);
v___x_1652_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
lean_object* v___x_1654_; 
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 3, v_r_1550_);
lean_ctor_set(v___x_1630_, 0, v___x_1551_);
v___x_1654_ = v___x_1630_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v___x_1551_);
lean_ctor_set(v_reuseFailAlloc_1658_, 1, v_k_1547_);
lean_ctor_set(v_reuseFailAlloc_1658_, 2, v_v_1548_);
lean_ctor_set(v_reuseFailAlloc_1658_, 3, v_r_1550_);
lean_ctor_set(v_reuseFailAlloc_1658_, 4, v_r_1550_);
v___x_1654_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1653_;
}
v_reusejp_1653_:
{
lean_object* v___x_1656_; 
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 4, v___x_1654_);
lean_ctor_set(v___x_1554_, 3, v___x_1652_);
lean_ctor_set(v___x_1554_, 2, v_v_1646_);
lean_ctor_set(v___x_1554_, 1, v_k_1645_);
lean_ctor_set(v___x_1554_, 0, v___x_1650_);
v___x_1656_ = v___x_1554_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v___x_1650_);
lean_ctor_set(v_reuseFailAlloc_1657_, 1, v_k_1645_);
lean_ctor_set(v_reuseFailAlloc_1657_, 2, v_v_1646_);
lean_ctor_set(v_reuseFailAlloc_1657_, 3, v___x_1652_);
lean_ctor_set(v_reuseFailAlloc_1657_, 4, v___x_1654_);
v___x_1656_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
return v___x_1656_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_1550_) == 0)
{
lean_object* v_k_1664_; lean_object* v_v_1665_; lean_object* v___x_1666_; lean_object* v___x_1668_; 
lean_dec(v_size_1546_);
v_k_1664_ = lean_ctor_get(v___x_1556_, 0);
lean_inc(v_k_1664_);
v_v_1665_ = lean_ctor_get(v___x_1556_, 1);
lean_inc(v_v_1665_);
lean_dec_ref(v___x_1556_);
v___x_1666_ = lean_unsigned_to_nat(3u);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 4, v_l_1549_);
lean_ctor_set(v___x_1630_, 2, v_v_1665_);
lean_ctor_set(v___x_1630_, 1, v_k_1664_);
lean_ctor_set(v___x_1630_, 0, v___x_1551_);
v___x_1668_ = v___x_1630_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v___x_1551_);
lean_ctor_set(v_reuseFailAlloc_1672_, 1, v_k_1664_);
lean_ctor_set(v_reuseFailAlloc_1672_, 2, v_v_1665_);
lean_ctor_set(v_reuseFailAlloc_1672_, 3, v_l_1549_);
lean_ctor_set(v_reuseFailAlloc_1672_, 4, v_l_1549_);
v___x_1668_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
lean_object* v___x_1670_; 
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 4, v_r_1550_);
lean_ctor_set(v___x_1554_, 3, v___x_1668_);
lean_ctor_set(v___x_1554_, 2, v_v_1548_);
lean_ctor_set(v___x_1554_, 1, v_k_1547_);
lean_ctor_set(v___x_1554_, 0, v___x_1666_);
v___x_1670_ = v___x_1554_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1666_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_k_1547_);
lean_ctor_set(v_reuseFailAlloc_1671_, 2, v_v_1548_);
lean_ctor_set(v_reuseFailAlloc_1671_, 3, v___x_1668_);
lean_ctor_set(v_reuseFailAlloc_1671_, 4, v_r_1550_);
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
lean_object* v_k_1673_; lean_object* v_v_1674_; lean_object* v___x_1676_; 
v_k_1673_ = lean_ctor_get(v___x_1556_, 0);
lean_inc(v_k_1673_);
v_v_1674_ = lean_ctor_get(v___x_1556_, 1);
lean_inc(v_v_1674_);
lean_dec_ref(v___x_1556_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 3, v_r_1550_);
v___x_1676_ = v___x_1630_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v_size_1546_);
lean_ctor_set(v_reuseFailAlloc_1681_, 1, v_k_1547_);
lean_ctor_set(v_reuseFailAlloc_1681_, 2, v_v_1548_);
lean_ctor_set(v_reuseFailAlloc_1681_, 3, v_r_1550_);
lean_ctor_set(v_reuseFailAlloc_1681_, 4, v_r_1550_);
v___x_1676_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
lean_object* v___x_1677_; lean_object* v___x_1679_; 
v___x_1677_ = lean_unsigned_to_nat(2u);
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 4, v___x_1676_);
lean_ctor_set(v___x_1554_, 3, v_r_1550_);
lean_ctor_set(v___x_1554_, 2, v_v_1674_);
lean_ctor_set(v___x_1554_, 1, v_k_1673_);
lean_ctor_set(v___x_1554_, 0, v___x_1677_);
v___x_1679_ = v___x_1554_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v___x_1677_);
lean_ctor_set(v_reuseFailAlloc_1680_, 1, v_k_1673_);
lean_ctor_set(v_reuseFailAlloc_1680_, 2, v_v_1674_);
lean_ctor_set(v_reuseFailAlloc_1680_, 3, v_r_1550_);
lean_ctor_set(v_reuseFailAlloc_1680_, 4, v___x_1676_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
return v___x_1679_;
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
lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1846_; 
lean_inc(v_r_1550_);
lean_inc(v_v_1548_);
lean_inc(v_k_1547_);
v_isSharedCheck_1846_ = !lean_is_exclusive(v_r_1362_);
if (v_isSharedCheck_1846_ == 0)
{
lean_object* v_unused_1847_; lean_object* v_unused_1848_; lean_object* v_unused_1849_; lean_object* v_unused_1850_; lean_object* v_unused_1851_; 
v_unused_1847_ = lean_ctor_get(v_r_1362_, 4);
lean_dec(v_unused_1847_);
v_unused_1848_ = lean_ctor_get(v_r_1362_, 3);
lean_dec(v_unused_1848_);
v_unused_1849_ = lean_ctor_get(v_r_1362_, 2);
lean_dec(v_unused_1849_);
v_unused_1850_ = lean_ctor_get(v_r_1362_, 1);
lean_dec(v_unused_1850_);
v_unused_1851_ = lean_ctor_get(v_r_1362_, 0);
lean_dec(v_unused_1851_);
v___x_1695_ = v_r_1362_;
v_isShared_1696_ = v_isSharedCheck_1846_;
goto v_resetjp_1694_;
}
else
{
lean_dec(v_r_1362_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1846_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v___x_1697_; lean_object* v_tree_1698_; 
v___x_1697_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_1547_, v_v_1548_, v_l_1549_, v_r_1550_);
v_tree_1698_ = lean_ctor_get(v___x_1697_, 2);
lean_inc(v_tree_1698_);
if (lean_obj_tag(v_tree_1698_) == 0)
{
lean_object* v_k_1699_; lean_object* v_v_1700_; lean_object* v_size_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v_k_1699_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_k_1699_);
v_v_1700_ = lean_ctor_get(v___x_1697_, 1);
lean_inc(v_v_1700_);
lean_dec_ref(v___x_1697_);
v_size_1701_ = lean_ctor_get(v_tree_1698_, 0);
v___x_1702_ = lean_unsigned_to_nat(3u);
v___x_1703_ = lean_nat_mul(v___x_1702_, v_size_1701_);
v___x_1704_ = lean_nat_dec_lt(v___x_1703_, v_size_1541_);
lean_dec(v___x_1703_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1708_; 
lean_dec(v_r_1545_);
v___x_1705_ = lean_nat_add(v___x_1551_, v_size_1541_);
v___x_1706_ = lean_nat_add(v___x_1705_, v_size_1701_);
lean_dec(v___x_1705_);
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 4, v_tree_1698_);
lean_ctor_set(v___x_1695_, 3, v_l_1361_);
lean_ctor_set(v___x_1695_, 2, v_v_1700_);
lean_ctor_set(v___x_1695_, 1, v_k_1699_);
lean_ctor_set(v___x_1695_, 0, v___x_1706_);
v___x_1708_ = v___x_1695_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v___x_1706_);
lean_ctor_set(v_reuseFailAlloc_1709_, 1, v_k_1699_);
lean_ctor_set(v_reuseFailAlloc_1709_, 2, v_v_1700_);
lean_ctor_set(v_reuseFailAlloc_1709_, 3, v_l_1361_);
lean_ctor_set(v_reuseFailAlloc_1709_, 4, v_tree_1698_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
else
{
lean_object* v___x_1711_; uint8_t v_isShared_1712_; uint8_t v_isSharedCheck_1775_; 
lean_inc(v_l_1544_);
lean_inc(v_v_1543_);
lean_inc(v_k_1542_);
lean_inc(v_size_1541_);
v_isSharedCheck_1775_ = !lean_is_exclusive(v_l_1361_);
if (v_isSharedCheck_1775_ == 0)
{
lean_object* v_unused_1776_; lean_object* v_unused_1777_; lean_object* v_unused_1778_; lean_object* v_unused_1779_; lean_object* v_unused_1780_; 
v_unused_1776_ = lean_ctor_get(v_l_1361_, 4);
lean_dec(v_unused_1776_);
v_unused_1777_ = lean_ctor_get(v_l_1361_, 3);
lean_dec(v_unused_1777_);
v_unused_1778_ = lean_ctor_get(v_l_1361_, 2);
lean_dec(v_unused_1778_);
v_unused_1779_ = lean_ctor_get(v_l_1361_, 1);
lean_dec(v_unused_1779_);
v_unused_1780_ = lean_ctor_get(v_l_1361_, 0);
lean_dec(v_unused_1780_);
v___x_1711_ = v_l_1361_;
v_isShared_1712_ = v_isSharedCheck_1775_;
goto v_resetjp_1710_;
}
else
{
lean_dec(v_l_1361_);
v___x_1711_ = lean_box(0);
v_isShared_1712_ = v_isSharedCheck_1775_;
goto v_resetjp_1710_;
}
v_resetjp_1710_:
{
lean_object* v_size_1713_; lean_object* v_size_1714_; lean_object* v_k_1715_; lean_object* v_v_1716_; lean_object* v_l_1717_; lean_object* v_r_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; uint8_t v___x_1721_; 
v_size_1713_ = lean_ctor_get(v_l_1544_, 0);
v_size_1714_ = lean_ctor_get(v_r_1545_, 0);
v_k_1715_ = lean_ctor_get(v_r_1545_, 1);
v_v_1716_ = lean_ctor_get(v_r_1545_, 2);
v_l_1717_ = lean_ctor_get(v_r_1545_, 3);
v_r_1718_ = lean_ctor_get(v_r_1545_, 4);
v___x_1719_ = lean_unsigned_to_nat(2u);
v___x_1720_ = lean_nat_mul(v___x_1719_, v_size_1713_);
v___x_1721_ = lean_nat_dec_lt(v_size_1714_, v___x_1720_);
lean_dec(v___x_1720_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1759_; 
lean_inc(v_r_1718_);
lean_inc(v_l_1717_);
lean_inc(v_v_1716_);
lean_inc(v_k_1715_);
lean_del_object(v___x_1711_);
v_isSharedCheck_1759_ = !lean_is_exclusive(v_r_1545_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; lean_object* v_unused_1761_; lean_object* v_unused_1762_; lean_object* v_unused_1763_; lean_object* v_unused_1764_; 
v_unused_1760_ = lean_ctor_get(v_r_1545_, 4);
lean_dec(v_unused_1760_);
v_unused_1761_ = lean_ctor_get(v_r_1545_, 3);
lean_dec(v_unused_1761_);
v_unused_1762_ = lean_ctor_get(v_r_1545_, 2);
lean_dec(v_unused_1762_);
v_unused_1763_ = lean_ctor_get(v_r_1545_, 1);
lean_dec(v_unused_1763_);
v_unused_1764_ = lean_ctor_get(v_r_1545_, 0);
lean_dec(v_unused_1764_);
v___x_1723_ = v_r_1545_;
v_isShared_1724_ = v_isSharedCheck_1759_;
goto v_resetjp_1722_;
}
else
{
lean_dec(v_r_1545_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1759_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___y_1728_; lean_object* v___y_1729_; lean_object* v___y_1730_; lean_object* v___x_1747_; lean_object* v___y_1749_; 
v___x_1725_ = lean_nat_add(v___x_1551_, v_size_1541_);
lean_dec(v_size_1541_);
v___x_1726_ = lean_nat_add(v___x_1725_, v_size_1701_);
lean_dec(v___x_1725_);
v___x_1747_ = lean_nat_add(v___x_1551_, v_size_1713_);
if (lean_obj_tag(v_l_1717_) == 0)
{
lean_object* v_size_1757_; 
v_size_1757_ = lean_ctor_get(v_l_1717_, 0);
lean_inc(v_size_1757_);
v___y_1749_ = v_size_1757_;
goto v___jp_1748_;
}
else
{
lean_object* v___x_1758_; 
v___x_1758_ = lean_unsigned_to_nat(0u);
v___y_1749_ = v___x_1758_;
goto v___jp_1748_;
}
v___jp_1727_:
{
lean_object* v___x_1731_; lean_object* v___x_1733_; 
v___x_1731_ = lean_nat_add(v___y_1729_, v___y_1730_);
lean_dec(v___y_1730_);
lean_dec(v___y_1729_);
lean_inc_ref(v_tree_1698_);
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 4, v_tree_1698_);
lean_ctor_set(v___x_1723_, 3, v_r_1718_);
lean_ctor_set(v___x_1723_, 2, v_v_1700_);
lean_ctor_set(v___x_1723_, 1, v_k_1699_);
lean_ctor_set(v___x_1723_, 0, v___x_1731_);
v___x_1733_ = v___x_1723_;
goto v_reusejp_1732_;
}
else
{
lean_object* v_reuseFailAlloc_1746_; 
v_reuseFailAlloc_1746_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1746_, 0, v___x_1731_);
lean_ctor_set(v_reuseFailAlloc_1746_, 1, v_k_1699_);
lean_ctor_set(v_reuseFailAlloc_1746_, 2, v_v_1700_);
lean_ctor_set(v_reuseFailAlloc_1746_, 3, v_r_1718_);
lean_ctor_set(v_reuseFailAlloc_1746_, 4, v_tree_1698_);
v___x_1733_ = v_reuseFailAlloc_1746_;
goto v_reusejp_1732_;
}
v_reusejp_1732_:
{
lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1740_; 
v_isSharedCheck_1740_ = !lean_is_exclusive(v_tree_1698_);
if (v_isSharedCheck_1740_ == 0)
{
lean_object* v_unused_1741_; lean_object* v_unused_1742_; lean_object* v_unused_1743_; lean_object* v_unused_1744_; lean_object* v_unused_1745_; 
v_unused_1741_ = lean_ctor_get(v_tree_1698_, 4);
lean_dec(v_unused_1741_);
v_unused_1742_ = lean_ctor_get(v_tree_1698_, 3);
lean_dec(v_unused_1742_);
v_unused_1743_ = lean_ctor_get(v_tree_1698_, 2);
lean_dec(v_unused_1743_);
v_unused_1744_ = lean_ctor_get(v_tree_1698_, 1);
lean_dec(v_unused_1744_);
v_unused_1745_ = lean_ctor_get(v_tree_1698_, 0);
lean_dec(v_unused_1745_);
v___x_1735_ = v_tree_1698_;
v_isShared_1736_ = v_isSharedCheck_1740_;
goto v_resetjp_1734_;
}
else
{
lean_dec(v_tree_1698_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1740_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v___x_1738_; 
if (v_isShared_1736_ == 0)
{
lean_ctor_set(v___x_1735_, 4, v___x_1733_);
lean_ctor_set(v___x_1735_, 3, v___y_1728_);
lean_ctor_set(v___x_1735_, 2, v_v_1716_);
lean_ctor_set(v___x_1735_, 1, v_k_1715_);
lean_ctor_set(v___x_1735_, 0, v___x_1726_);
v___x_1738_ = v___x_1735_;
goto v_reusejp_1737_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v___x_1726_);
lean_ctor_set(v_reuseFailAlloc_1739_, 1, v_k_1715_);
lean_ctor_set(v_reuseFailAlloc_1739_, 2, v_v_1716_);
lean_ctor_set(v_reuseFailAlloc_1739_, 3, v___y_1728_);
lean_ctor_set(v_reuseFailAlloc_1739_, 4, v___x_1733_);
v___x_1738_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1737_;
}
v_reusejp_1737_:
{
return v___x_1738_;
}
}
}
}
v___jp_1748_:
{
lean_object* v___x_1750_; lean_object* v___x_1752_; 
v___x_1750_ = lean_nat_add(v___x_1747_, v___y_1749_);
lean_dec(v___y_1749_);
lean_dec(v___x_1747_);
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 4, v_l_1717_);
lean_ctor_set(v___x_1695_, 3, v_l_1544_);
lean_ctor_set(v___x_1695_, 2, v_v_1543_);
lean_ctor_set(v___x_1695_, 1, v_k_1542_);
lean_ctor_set(v___x_1695_, 0, v___x_1750_);
v___x_1752_ = v___x_1695_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1750_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v_k_1542_);
lean_ctor_set(v_reuseFailAlloc_1756_, 2, v_v_1543_);
lean_ctor_set(v_reuseFailAlloc_1756_, 3, v_l_1544_);
lean_ctor_set(v_reuseFailAlloc_1756_, 4, v_l_1717_);
v___x_1752_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
lean_object* v___x_1753_; 
v___x_1753_ = lean_nat_add(v___x_1551_, v_size_1701_);
if (lean_obj_tag(v_r_1718_) == 0)
{
lean_object* v_size_1754_; 
v_size_1754_ = lean_ctor_get(v_r_1718_, 0);
lean_inc(v_size_1754_);
v___y_1728_ = v___x_1752_;
v___y_1729_ = v___x_1753_;
v___y_1730_ = v_size_1754_;
goto v___jp_1727_;
}
else
{
lean_object* v___x_1755_; 
v___x_1755_ = lean_unsigned_to_nat(0u);
v___y_1728_ = v___x_1752_;
v___y_1729_ = v___x_1753_;
v___y_1730_ = v___x_1755_;
goto v___jp_1727_;
}
}
}
}
}
else
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1770_; 
v___x_1765_ = lean_nat_add(v___x_1551_, v_size_1541_);
lean_dec(v_size_1541_);
v___x_1766_ = lean_nat_add(v___x_1765_, v_size_1701_);
lean_dec(v___x_1765_);
v___x_1767_ = lean_nat_add(v___x_1551_, v_size_1701_);
v___x_1768_ = lean_nat_add(v___x_1767_, v_size_1714_);
lean_dec(v___x_1767_);
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 4, v_tree_1698_);
lean_ctor_set(v___x_1695_, 3, v_r_1545_);
lean_ctor_set(v___x_1695_, 2, v_v_1700_);
lean_ctor_set(v___x_1695_, 1, v_k_1699_);
lean_ctor_set(v___x_1695_, 0, v___x_1768_);
v___x_1770_ = v___x_1695_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v___x_1768_);
lean_ctor_set(v_reuseFailAlloc_1774_, 1, v_k_1699_);
lean_ctor_set(v_reuseFailAlloc_1774_, 2, v_v_1700_);
lean_ctor_set(v_reuseFailAlloc_1774_, 3, v_r_1545_);
lean_ctor_set(v_reuseFailAlloc_1774_, 4, v_tree_1698_);
v___x_1770_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
lean_object* v___x_1772_; 
if (v_isShared_1712_ == 0)
{
lean_ctor_set(v___x_1711_, 4, v___x_1770_);
lean_ctor_set(v___x_1711_, 0, v___x_1766_);
v___x_1772_ = v___x_1711_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v___x_1766_);
lean_ctor_set(v_reuseFailAlloc_1773_, 1, v_k_1542_);
lean_ctor_set(v_reuseFailAlloc_1773_, 2, v_v_1543_);
lean_ctor_set(v_reuseFailAlloc_1773_, 3, v_l_1544_);
lean_ctor_set(v_reuseFailAlloc_1773_, 4, v___x_1770_);
v___x_1772_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
return v___x_1772_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_1544_) == 0)
{
lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1804_; 
lean_inc_ref(v_l_1544_);
lean_inc(v_v_1543_);
lean_inc(v_k_1542_);
lean_inc(v_size_1541_);
v_isSharedCheck_1804_ = !lean_is_exclusive(v_l_1361_);
if (v_isSharedCheck_1804_ == 0)
{
lean_object* v_unused_1805_; lean_object* v_unused_1806_; lean_object* v_unused_1807_; lean_object* v_unused_1808_; lean_object* v_unused_1809_; 
v_unused_1805_ = lean_ctor_get(v_l_1361_, 4);
lean_dec(v_unused_1805_);
v_unused_1806_ = lean_ctor_get(v_l_1361_, 3);
lean_dec(v_unused_1806_);
v_unused_1807_ = lean_ctor_get(v_l_1361_, 2);
lean_dec(v_unused_1807_);
v_unused_1808_ = lean_ctor_get(v_l_1361_, 1);
lean_dec(v_unused_1808_);
v_unused_1809_ = lean_ctor_get(v_l_1361_, 0);
lean_dec(v_unused_1809_);
v___x_1782_ = v_l_1361_;
v_isShared_1783_ = v_isSharedCheck_1804_;
goto v_resetjp_1781_;
}
else
{
lean_dec(v_l_1361_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1804_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
if (lean_obj_tag(v_r_1545_) == 0)
{
lean_object* v_k_1784_; lean_object* v_v_1785_; lean_object* v_size_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1790_; 
v_k_1784_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_k_1784_);
v_v_1785_ = lean_ctor_get(v___x_1697_, 1);
lean_inc(v_v_1785_);
lean_dec_ref(v___x_1697_);
v_size_1786_ = lean_ctor_get(v_r_1545_, 0);
v___x_1787_ = lean_nat_add(v___x_1551_, v_size_1541_);
lean_dec(v_size_1541_);
v___x_1788_ = lean_nat_add(v___x_1551_, v_size_1786_);
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 4, v_tree_1698_);
lean_ctor_set(v___x_1695_, 3, v_r_1545_);
lean_ctor_set(v___x_1695_, 2, v_v_1785_);
lean_ctor_set(v___x_1695_, 1, v_k_1784_);
lean_ctor_set(v___x_1695_, 0, v___x_1788_);
v___x_1790_ = v___x_1695_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v___x_1788_);
lean_ctor_set(v_reuseFailAlloc_1794_, 1, v_k_1784_);
lean_ctor_set(v_reuseFailAlloc_1794_, 2, v_v_1785_);
lean_ctor_set(v_reuseFailAlloc_1794_, 3, v_r_1545_);
lean_ctor_set(v_reuseFailAlloc_1794_, 4, v_tree_1698_);
v___x_1790_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
lean_object* v___x_1792_; 
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 4, v___x_1790_);
lean_ctor_set(v___x_1782_, 0, v___x_1787_);
v___x_1792_ = v___x_1782_;
goto v_reusejp_1791_;
}
else
{
lean_object* v_reuseFailAlloc_1793_; 
v_reuseFailAlloc_1793_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1793_, 0, v___x_1787_);
lean_ctor_set(v_reuseFailAlloc_1793_, 1, v_k_1542_);
lean_ctor_set(v_reuseFailAlloc_1793_, 2, v_v_1543_);
lean_ctor_set(v_reuseFailAlloc_1793_, 3, v_l_1544_);
lean_ctor_set(v_reuseFailAlloc_1793_, 4, v___x_1790_);
v___x_1792_ = v_reuseFailAlloc_1793_;
goto v_reusejp_1791_;
}
v_reusejp_1791_:
{
return v___x_1792_;
}
}
}
else
{
lean_object* v_k_1795_; lean_object* v_v_1796_; lean_object* v___x_1797_; lean_object* v___x_1799_; 
lean_dec(v_size_1541_);
v_k_1795_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_k_1795_);
v_v_1796_ = lean_ctor_get(v___x_1697_, 1);
lean_inc(v_v_1796_);
lean_dec_ref(v___x_1697_);
v___x_1797_ = lean_unsigned_to_nat(3u);
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 4, v_r_1545_);
lean_ctor_set(v___x_1695_, 3, v_r_1545_);
lean_ctor_set(v___x_1695_, 2, v_v_1796_);
lean_ctor_set(v___x_1695_, 1, v_k_1795_);
lean_ctor_set(v___x_1695_, 0, v___x_1551_);
v___x_1799_ = v___x_1695_;
goto v_reusejp_1798_;
}
else
{
lean_object* v_reuseFailAlloc_1803_; 
v_reuseFailAlloc_1803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1803_, 0, v___x_1551_);
lean_ctor_set(v_reuseFailAlloc_1803_, 1, v_k_1795_);
lean_ctor_set(v_reuseFailAlloc_1803_, 2, v_v_1796_);
lean_ctor_set(v_reuseFailAlloc_1803_, 3, v_r_1545_);
lean_ctor_set(v_reuseFailAlloc_1803_, 4, v_r_1545_);
v___x_1799_ = v_reuseFailAlloc_1803_;
goto v_reusejp_1798_;
}
v_reusejp_1798_:
{
lean_object* v___x_1801_; 
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 4, v___x_1799_);
lean_ctor_set(v___x_1782_, 0, v___x_1797_);
v___x_1801_ = v___x_1782_;
goto v_reusejp_1800_;
}
else
{
lean_object* v_reuseFailAlloc_1802_; 
v_reuseFailAlloc_1802_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1802_, 0, v___x_1797_);
lean_ctor_set(v_reuseFailAlloc_1802_, 1, v_k_1542_);
lean_ctor_set(v_reuseFailAlloc_1802_, 2, v_v_1543_);
lean_ctor_set(v_reuseFailAlloc_1802_, 3, v_l_1544_);
lean_ctor_set(v_reuseFailAlloc_1802_, 4, v___x_1799_);
v___x_1801_ = v_reuseFailAlloc_1802_;
goto v_reusejp_1800_;
}
v_reusejp_1800_:
{
return v___x_1801_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_1545_) == 0)
{
lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1834_; 
lean_inc(v_l_1544_);
lean_inc(v_v_1543_);
lean_inc(v_k_1542_);
v_isSharedCheck_1834_ = !lean_is_exclusive(v_l_1361_);
if (v_isSharedCheck_1834_ == 0)
{
lean_object* v_unused_1835_; lean_object* v_unused_1836_; lean_object* v_unused_1837_; lean_object* v_unused_1838_; lean_object* v_unused_1839_; 
v_unused_1835_ = lean_ctor_get(v_l_1361_, 4);
lean_dec(v_unused_1835_);
v_unused_1836_ = lean_ctor_get(v_l_1361_, 3);
lean_dec(v_unused_1836_);
v_unused_1837_ = lean_ctor_get(v_l_1361_, 2);
lean_dec(v_unused_1837_);
v_unused_1838_ = lean_ctor_get(v_l_1361_, 1);
lean_dec(v_unused_1838_);
v_unused_1839_ = lean_ctor_get(v_l_1361_, 0);
lean_dec(v_unused_1839_);
v___x_1811_ = v_l_1361_;
v_isShared_1812_ = v_isSharedCheck_1834_;
goto v_resetjp_1810_;
}
else
{
lean_dec(v_l_1361_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1834_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v_k_1813_; lean_object* v_v_1814_; lean_object* v_k_1815_; lean_object* v_v_1816_; lean_object* v___x_1818_; uint8_t v_isShared_1819_; uint8_t v_isSharedCheck_1830_; 
v_k_1813_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_k_1813_);
v_v_1814_ = lean_ctor_get(v___x_1697_, 1);
lean_inc(v_v_1814_);
lean_dec_ref(v___x_1697_);
v_k_1815_ = lean_ctor_get(v_r_1545_, 1);
v_v_1816_ = lean_ctor_get(v_r_1545_, 2);
v_isSharedCheck_1830_ = !lean_is_exclusive(v_r_1545_);
if (v_isSharedCheck_1830_ == 0)
{
lean_object* v_unused_1831_; lean_object* v_unused_1832_; lean_object* v_unused_1833_; 
v_unused_1831_ = lean_ctor_get(v_r_1545_, 4);
lean_dec(v_unused_1831_);
v_unused_1832_ = lean_ctor_get(v_r_1545_, 3);
lean_dec(v_unused_1832_);
v_unused_1833_ = lean_ctor_get(v_r_1545_, 0);
lean_dec(v_unused_1833_);
v___x_1818_ = v_r_1545_;
v_isShared_1819_ = v_isSharedCheck_1830_;
goto v_resetjp_1817_;
}
else
{
lean_inc(v_v_1816_);
lean_inc(v_k_1815_);
lean_dec(v_r_1545_);
v___x_1818_ = lean_box(0);
v_isShared_1819_ = v_isSharedCheck_1830_;
goto v_resetjp_1817_;
}
v_resetjp_1817_:
{
lean_object* v___x_1820_; lean_object* v___x_1822_; 
v___x_1820_ = lean_unsigned_to_nat(3u);
if (v_isShared_1819_ == 0)
{
lean_ctor_set(v___x_1818_, 4, v_l_1544_);
lean_ctor_set(v___x_1818_, 3, v_l_1544_);
lean_ctor_set(v___x_1818_, 2, v_v_1543_);
lean_ctor_set(v___x_1818_, 1, v_k_1542_);
lean_ctor_set(v___x_1818_, 0, v___x_1551_);
v___x_1822_ = v___x_1818_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v___x_1551_);
lean_ctor_set(v_reuseFailAlloc_1829_, 1, v_k_1542_);
lean_ctor_set(v_reuseFailAlloc_1829_, 2, v_v_1543_);
lean_ctor_set(v_reuseFailAlloc_1829_, 3, v_l_1544_);
lean_ctor_set(v_reuseFailAlloc_1829_, 4, v_l_1544_);
v___x_1822_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
lean_object* v___x_1824_; 
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 4, v_l_1544_);
lean_ctor_set(v___x_1695_, 3, v_l_1544_);
lean_ctor_set(v___x_1695_, 2, v_v_1814_);
lean_ctor_set(v___x_1695_, 1, v_k_1813_);
lean_ctor_set(v___x_1695_, 0, v___x_1551_);
v___x_1824_ = v___x_1695_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v___x_1551_);
lean_ctor_set(v_reuseFailAlloc_1828_, 1, v_k_1813_);
lean_ctor_set(v_reuseFailAlloc_1828_, 2, v_v_1814_);
lean_ctor_set(v_reuseFailAlloc_1828_, 3, v_l_1544_);
lean_ctor_set(v_reuseFailAlloc_1828_, 4, v_l_1544_);
v___x_1824_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
lean_object* v___x_1826_; 
if (v_isShared_1812_ == 0)
{
lean_ctor_set(v___x_1811_, 4, v___x_1824_);
lean_ctor_set(v___x_1811_, 3, v___x_1822_);
lean_ctor_set(v___x_1811_, 2, v_v_1816_);
lean_ctor_set(v___x_1811_, 1, v_k_1815_);
lean_ctor_set(v___x_1811_, 0, v___x_1820_);
v___x_1826_ = v___x_1811_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1827_; 
v_reuseFailAlloc_1827_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1827_, 0, v___x_1820_);
lean_ctor_set(v_reuseFailAlloc_1827_, 1, v_k_1815_);
lean_ctor_set(v_reuseFailAlloc_1827_, 2, v_v_1816_);
lean_ctor_set(v_reuseFailAlloc_1827_, 3, v___x_1822_);
lean_ctor_set(v_reuseFailAlloc_1827_, 4, v___x_1824_);
v___x_1826_ = v_reuseFailAlloc_1827_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
return v___x_1826_;
}
}
}
}
}
}
else
{
lean_object* v_k_1840_; lean_object* v_v_1841_; lean_object* v___x_1842_; lean_object* v___x_1844_; 
v_k_1840_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_k_1840_);
v_v_1841_ = lean_ctor_get(v___x_1697_, 1);
lean_inc(v_v_1841_);
lean_dec_ref(v___x_1697_);
v___x_1842_ = lean_unsigned_to_nat(2u);
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 4, v_r_1545_);
lean_ctor_set(v___x_1695_, 3, v_l_1361_);
lean_ctor_set(v___x_1695_, 2, v_v_1841_);
lean_ctor_set(v___x_1695_, 1, v_k_1840_);
lean_ctor_set(v___x_1695_, 0, v___x_1842_);
v___x_1844_ = v___x_1695_;
goto v_reusejp_1843_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v___x_1842_);
lean_ctor_set(v_reuseFailAlloc_1845_, 1, v_k_1840_);
lean_ctor_set(v_reuseFailAlloc_1845_, 2, v_v_1841_);
lean_ctor_set(v_reuseFailAlloc_1845_, 3, v_l_1361_);
lean_ctor_set(v_reuseFailAlloc_1845_, 4, v_r_1545_);
v___x_1844_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1843_;
}
v_reusejp_1843_:
{
return v___x_1844_;
}
}
}
}
}
}
}
else
{
return v_l_1361_;
}
}
else
{
return v_r_1362_;
}
}
default: 
{
lean_object* v_impl_1852_; lean_object* v___x_1853_; 
v_impl_1852_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_1357_, v_r_1362_);
v___x_1853_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_1852_) == 0)
{
if (lean_obj_tag(v_l_1361_) == 0)
{
lean_object* v_size_1854_; lean_object* v_size_1855_; lean_object* v_k_1856_; lean_object* v_v_1857_; lean_object* v_l_1858_; lean_object* v_r_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; uint8_t v___x_1862_; 
v_size_1854_ = lean_ctor_get(v_impl_1852_, 0);
v_size_1855_ = lean_ctor_get(v_l_1361_, 0);
v_k_1856_ = lean_ctor_get(v_l_1361_, 1);
v_v_1857_ = lean_ctor_get(v_l_1361_, 2);
v_l_1858_ = lean_ctor_get(v_l_1361_, 3);
v_r_1859_ = lean_ctor_get(v_l_1361_, 4);
lean_inc(v_r_1859_);
v___x_1860_ = lean_unsigned_to_nat(3u);
v___x_1861_ = lean_nat_mul(v___x_1860_, v_size_1854_);
v___x_1862_ = lean_nat_dec_lt(v___x_1861_, v_size_1855_);
lean_dec(v___x_1861_);
if (v___x_1862_ == 0)
{
lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1866_; 
lean_dec(v_r_1859_);
v___x_1863_ = lean_nat_add(v___x_1853_, v_size_1855_);
v___x_1864_ = lean_nat_add(v___x_1863_, v_size_1854_);
lean_dec(v___x_1863_);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v_impl_1852_);
lean_ctor_set(v___x_1364_, 0, v___x_1864_);
v___x_1866_ = v___x_1364_;
goto v_reusejp_1865_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v___x_1864_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1867_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1867_, 3, v_l_1361_);
lean_ctor_set(v_reuseFailAlloc_1867_, 4, v_impl_1852_);
v___x_1866_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1865_;
}
v_reusejp_1865_:
{
return v___x_1866_;
}
}
else
{
lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1933_; 
lean_inc(v_l_1858_);
lean_inc(v_v_1857_);
lean_inc(v_k_1856_);
lean_inc(v_size_1855_);
v_isSharedCheck_1933_ = !lean_is_exclusive(v_l_1361_);
if (v_isSharedCheck_1933_ == 0)
{
lean_object* v_unused_1934_; lean_object* v_unused_1935_; lean_object* v_unused_1936_; lean_object* v_unused_1937_; lean_object* v_unused_1938_; 
v_unused_1934_ = lean_ctor_get(v_l_1361_, 4);
lean_dec(v_unused_1934_);
v_unused_1935_ = lean_ctor_get(v_l_1361_, 3);
lean_dec(v_unused_1935_);
v_unused_1936_ = lean_ctor_get(v_l_1361_, 2);
lean_dec(v_unused_1936_);
v_unused_1937_ = lean_ctor_get(v_l_1361_, 1);
lean_dec(v_unused_1937_);
v_unused_1938_ = lean_ctor_get(v_l_1361_, 0);
lean_dec(v_unused_1938_);
v___x_1869_ = v_l_1361_;
v_isShared_1870_ = v_isSharedCheck_1933_;
goto v_resetjp_1868_;
}
else
{
lean_dec(v_l_1361_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1933_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v_size_1871_; lean_object* v_size_1872_; lean_object* v_k_1873_; lean_object* v_v_1874_; lean_object* v_l_1875_; lean_object* v_r_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; uint8_t v___x_1879_; 
v_size_1871_ = lean_ctor_get(v_l_1858_, 0);
v_size_1872_ = lean_ctor_get(v_r_1859_, 0);
v_k_1873_ = lean_ctor_get(v_r_1859_, 1);
v_v_1874_ = lean_ctor_get(v_r_1859_, 2);
v_l_1875_ = lean_ctor_get(v_r_1859_, 3);
v_r_1876_ = lean_ctor_get(v_r_1859_, 4);
v___x_1877_ = lean_unsigned_to_nat(2u);
v___x_1878_ = lean_nat_mul(v___x_1877_, v_size_1871_);
v___x_1879_ = lean_nat_dec_lt(v_size_1872_, v___x_1878_);
lean_dec(v___x_1878_);
if (v___x_1879_ == 0)
{
lean_object* v___x_1881_; uint8_t v_isShared_1882_; uint8_t v_isSharedCheck_1908_; 
lean_inc(v_r_1876_);
lean_inc(v_l_1875_);
lean_inc(v_v_1874_);
lean_inc(v_k_1873_);
v_isSharedCheck_1908_ = !lean_is_exclusive(v_r_1859_);
if (v_isSharedCheck_1908_ == 0)
{
lean_object* v_unused_1909_; lean_object* v_unused_1910_; lean_object* v_unused_1911_; lean_object* v_unused_1912_; lean_object* v_unused_1913_; 
v_unused_1909_ = lean_ctor_get(v_r_1859_, 4);
lean_dec(v_unused_1909_);
v_unused_1910_ = lean_ctor_get(v_r_1859_, 3);
lean_dec(v_unused_1910_);
v_unused_1911_ = lean_ctor_get(v_r_1859_, 2);
lean_dec(v_unused_1911_);
v_unused_1912_ = lean_ctor_get(v_r_1859_, 1);
lean_dec(v_unused_1912_);
v_unused_1913_ = lean_ctor_get(v_r_1859_, 0);
lean_dec(v_unused_1913_);
v___x_1881_ = v_r_1859_;
v_isShared_1882_ = v_isSharedCheck_1908_;
goto v_resetjp_1880_;
}
else
{
lean_dec(v_r_1859_);
v___x_1881_ = lean_box(0);
v_isShared_1882_ = v_isSharedCheck_1908_;
goto v_resetjp_1880_;
}
v_resetjp_1880_:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___y_1886_; lean_object* v___y_1887_; lean_object* v___y_1888_; lean_object* v___x_1896_; lean_object* v___y_1898_; 
v___x_1883_ = lean_nat_add(v___x_1853_, v_size_1855_);
lean_dec(v_size_1855_);
v___x_1884_ = lean_nat_add(v___x_1883_, v_size_1854_);
lean_dec(v___x_1883_);
v___x_1896_ = lean_nat_add(v___x_1853_, v_size_1871_);
if (lean_obj_tag(v_l_1875_) == 0)
{
lean_object* v_size_1906_; 
v_size_1906_ = lean_ctor_get(v_l_1875_, 0);
lean_inc(v_size_1906_);
v___y_1898_ = v_size_1906_;
goto v___jp_1897_;
}
else
{
lean_object* v___x_1907_; 
v___x_1907_ = lean_unsigned_to_nat(0u);
v___y_1898_ = v___x_1907_;
goto v___jp_1897_;
}
v___jp_1885_:
{
lean_object* v___x_1889_; lean_object* v___x_1891_; 
v___x_1889_ = lean_nat_add(v___y_1887_, v___y_1888_);
lean_dec(v___y_1888_);
lean_dec(v___y_1887_);
if (v_isShared_1882_ == 0)
{
lean_ctor_set(v___x_1881_, 4, v_impl_1852_);
lean_ctor_set(v___x_1881_, 3, v_r_1876_);
lean_ctor_set(v___x_1881_, 2, v_v_1360_);
lean_ctor_set(v___x_1881_, 1, v_k_1359_);
lean_ctor_set(v___x_1881_, 0, v___x_1889_);
v___x_1891_ = v___x_1881_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v___x_1889_);
lean_ctor_set(v_reuseFailAlloc_1895_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1895_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1895_, 3, v_r_1876_);
lean_ctor_set(v_reuseFailAlloc_1895_, 4, v_impl_1852_);
v___x_1891_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
lean_object* v___x_1893_; 
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 4, v___x_1891_);
lean_ctor_set(v___x_1869_, 3, v___y_1886_);
lean_ctor_set(v___x_1869_, 2, v_v_1874_);
lean_ctor_set(v___x_1869_, 1, v_k_1873_);
lean_ctor_set(v___x_1869_, 0, v___x_1884_);
v___x_1893_ = v___x_1869_;
goto v_reusejp_1892_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v___x_1884_);
lean_ctor_set(v_reuseFailAlloc_1894_, 1, v_k_1873_);
lean_ctor_set(v_reuseFailAlloc_1894_, 2, v_v_1874_);
lean_ctor_set(v_reuseFailAlloc_1894_, 3, v___y_1886_);
lean_ctor_set(v_reuseFailAlloc_1894_, 4, v___x_1891_);
v___x_1893_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1892_;
}
v_reusejp_1892_:
{
return v___x_1893_;
}
}
}
v___jp_1897_:
{
lean_object* v___x_1899_; lean_object* v___x_1901_; 
v___x_1899_ = lean_nat_add(v___x_1896_, v___y_1898_);
lean_dec(v___y_1898_);
lean_dec(v___x_1896_);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v_l_1875_);
lean_ctor_set(v___x_1364_, 3, v_l_1858_);
lean_ctor_set(v___x_1364_, 2, v_v_1857_);
lean_ctor_set(v___x_1364_, 1, v_k_1856_);
lean_ctor_set(v___x_1364_, 0, v___x_1899_);
v___x_1901_ = v___x_1364_;
goto v_reusejp_1900_;
}
else
{
lean_object* v_reuseFailAlloc_1905_; 
v_reuseFailAlloc_1905_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1905_, 0, v___x_1899_);
lean_ctor_set(v_reuseFailAlloc_1905_, 1, v_k_1856_);
lean_ctor_set(v_reuseFailAlloc_1905_, 2, v_v_1857_);
lean_ctor_set(v_reuseFailAlloc_1905_, 3, v_l_1858_);
lean_ctor_set(v_reuseFailAlloc_1905_, 4, v_l_1875_);
v___x_1901_ = v_reuseFailAlloc_1905_;
goto v_reusejp_1900_;
}
v_reusejp_1900_:
{
lean_object* v___x_1902_; 
v___x_1902_ = lean_nat_add(v___x_1853_, v_size_1854_);
if (lean_obj_tag(v_r_1876_) == 0)
{
lean_object* v_size_1903_; 
v_size_1903_ = lean_ctor_get(v_r_1876_, 0);
lean_inc(v_size_1903_);
v___y_1886_ = v___x_1901_;
v___y_1887_ = v___x_1902_;
v___y_1888_ = v_size_1903_;
goto v___jp_1885_;
}
else
{
lean_object* v___x_1904_; 
v___x_1904_ = lean_unsigned_to_nat(0u);
v___y_1886_ = v___x_1901_;
v___y_1887_ = v___x_1902_;
v___y_1888_ = v___x_1904_;
goto v___jp_1885_;
}
}
}
}
}
else
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1919_; 
lean_del_object(v___x_1364_);
v___x_1914_ = lean_nat_add(v___x_1853_, v_size_1855_);
lean_dec(v_size_1855_);
v___x_1915_ = lean_nat_add(v___x_1914_, v_size_1854_);
lean_dec(v___x_1914_);
v___x_1916_ = lean_nat_add(v___x_1853_, v_size_1854_);
v___x_1917_ = lean_nat_add(v___x_1916_, v_size_1872_);
lean_dec(v___x_1916_);
lean_inc_ref(v_impl_1852_);
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 4, v_impl_1852_);
lean_ctor_set(v___x_1869_, 3, v_r_1859_);
lean_ctor_set(v___x_1869_, 2, v_v_1360_);
lean_ctor_set(v___x_1869_, 1, v_k_1359_);
lean_ctor_set(v___x_1869_, 0, v___x_1917_);
v___x_1919_ = v___x_1869_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v___x_1917_);
lean_ctor_set(v_reuseFailAlloc_1932_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1932_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1932_, 3, v_r_1859_);
lean_ctor_set(v_reuseFailAlloc_1932_, 4, v_impl_1852_);
v___x_1919_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
lean_object* v___x_1921_; uint8_t v_isShared_1922_; uint8_t v_isSharedCheck_1926_; 
v_isSharedCheck_1926_ = !lean_is_exclusive(v_impl_1852_);
if (v_isSharedCheck_1926_ == 0)
{
lean_object* v_unused_1927_; lean_object* v_unused_1928_; lean_object* v_unused_1929_; lean_object* v_unused_1930_; lean_object* v_unused_1931_; 
v_unused_1927_ = lean_ctor_get(v_impl_1852_, 4);
lean_dec(v_unused_1927_);
v_unused_1928_ = lean_ctor_get(v_impl_1852_, 3);
lean_dec(v_unused_1928_);
v_unused_1929_ = lean_ctor_get(v_impl_1852_, 2);
lean_dec(v_unused_1929_);
v_unused_1930_ = lean_ctor_get(v_impl_1852_, 1);
lean_dec(v_unused_1930_);
v_unused_1931_ = lean_ctor_get(v_impl_1852_, 0);
lean_dec(v_unused_1931_);
v___x_1921_ = v_impl_1852_;
v_isShared_1922_ = v_isSharedCheck_1926_;
goto v_resetjp_1920_;
}
else
{
lean_dec(v_impl_1852_);
v___x_1921_ = lean_box(0);
v_isShared_1922_ = v_isSharedCheck_1926_;
goto v_resetjp_1920_;
}
v_resetjp_1920_:
{
lean_object* v___x_1924_; 
if (v_isShared_1922_ == 0)
{
lean_ctor_set(v___x_1921_, 4, v___x_1919_);
lean_ctor_set(v___x_1921_, 3, v_l_1858_);
lean_ctor_set(v___x_1921_, 2, v_v_1857_);
lean_ctor_set(v___x_1921_, 1, v_k_1856_);
lean_ctor_set(v___x_1921_, 0, v___x_1915_);
v___x_1924_ = v___x_1921_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v___x_1915_);
lean_ctor_set(v_reuseFailAlloc_1925_, 1, v_k_1856_);
lean_ctor_set(v_reuseFailAlloc_1925_, 2, v_v_1857_);
lean_ctor_set(v_reuseFailAlloc_1925_, 3, v_l_1858_);
lean_ctor_set(v_reuseFailAlloc_1925_, 4, v___x_1919_);
v___x_1924_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
return v___x_1924_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_1939_; lean_object* v___x_1940_; lean_object* v___x_1942_; 
v_size_1939_ = lean_ctor_get(v_impl_1852_, 0);
v___x_1940_ = lean_nat_add(v___x_1853_, v_size_1939_);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v_impl_1852_);
lean_ctor_set(v___x_1364_, 0, v___x_1940_);
v___x_1942_ = v___x_1364_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v___x_1940_);
lean_ctor_set(v_reuseFailAlloc_1943_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1943_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1943_, 3, v_l_1361_);
lean_ctor_set(v_reuseFailAlloc_1943_, 4, v_impl_1852_);
v___x_1942_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
return v___x_1942_;
}
}
}
else
{
if (lean_obj_tag(v_l_1361_) == 0)
{
lean_object* v_l_1944_; 
v_l_1944_ = lean_ctor_get(v_l_1361_, 3);
if (lean_obj_tag(v_l_1944_) == 0)
{
lean_object* v_r_1945_; 
lean_inc_ref(v_l_1944_);
v_r_1945_ = lean_ctor_get(v_l_1361_, 4);
lean_inc(v_r_1945_);
if (lean_obj_tag(v_r_1945_) == 0)
{
lean_object* v_size_1946_; lean_object* v_k_1947_; lean_object* v_v_1948_; lean_object* v___x_1950_; uint8_t v_isShared_1951_; uint8_t v_isSharedCheck_1961_; 
v_size_1946_ = lean_ctor_get(v_l_1361_, 0);
v_k_1947_ = lean_ctor_get(v_l_1361_, 1);
v_v_1948_ = lean_ctor_get(v_l_1361_, 2);
v_isSharedCheck_1961_ = !lean_is_exclusive(v_l_1361_);
if (v_isSharedCheck_1961_ == 0)
{
lean_object* v_unused_1962_; lean_object* v_unused_1963_; 
v_unused_1962_ = lean_ctor_get(v_l_1361_, 4);
lean_dec(v_unused_1962_);
v_unused_1963_ = lean_ctor_get(v_l_1361_, 3);
lean_dec(v_unused_1963_);
v___x_1950_ = v_l_1361_;
v_isShared_1951_ = v_isSharedCheck_1961_;
goto v_resetjp_1949_;
}
else
{
lean_inc(v_v_1948_);
lean_inc(v_k_1947_);
lean_inc(v_size_1946_);
lean_dec(v_l_1361_);
v___x_1950_ = lean_box(0);
v_isShared_1951_ = v_isSharedCheck_1961_;
goto v_resetjp_1949_;
}
v_resetjp_1949_:
{
lean_object* v_size_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1956_; 
v_size_1952_ = lean_ctor_get(v_r_1945_, 0);
v___x_1953_ = lean_nat_add(v___x_1853_, v_size_1946_);
lean_dec(v_size_1946_);
v___x_1954_ = lean_nat_add(v___x_1853_, v_size_1952_);
if (v_isShared_1951_ == 0)
{
lean_ctor_set(v___x_1950_, 4, v_impl_1852_);
lean_ctor_set(v___x_1950_, 3, v_r_1945_);
lean_ctor_set(v___x_1950_, 2, v_v_1360_);
lean_ctor_set(v___x_1950_, 1, v_k_1359_);
lean_ctor_set(v___x_1950_, 0, v___x_1954_);
v___x_1956_ = v___x_1950_;
goto v_reusejp_1955_;
}
else
{
lean_object* v_reuseFailAlloc_1960_; 
v_reuseFailAlloc_1960_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1960_, 0, v___x_1954_);
lean_ctor_set(v_reuseFailAlloc_1960_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1960_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1960_, 3, v_r_1945_);
lean_ctor_set(v_reuseFailAlloc_1960_, 4, v_impl_1852_);
v___x_1956_ = v_reuseFailAlloc_1960_;
goto v_reusejp_1955_;
}
v_reusejp_1955_:
{
lean_object* v___x_1958_; 
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v___x_1956_);
lean_ctor_set(v___x_1364_, 3, v_l_1944_);
lean_ctor_set(v___x_1364_, 2, v_v_1948_);
lean_ctor_set(v___x_1364_, 1, v_k_1947_);
lean_ctor_set(v___x_1364_, 0, v___x_1953_);
v___x_1958_ = v___x_1364_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v___x_1953_);
lean_ctor_set(v_reuseFailAlloc_1959_, 1, v_k_1947_);
lean_ctor_set(v_reuseFailAlloc_1959_, 2, v_v_1948_);
lean_ctor_set(v_reuseFailAlloc_1959_, 3, v_l_1944_);
lean_ctor_set(v_reuseFailAlloc_1959_, 4, v___x_1956_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
return v___x_1958_;
}
}
}
}
else
{
lean_object* v_k_1964_; lean_object* v_v_1965_; lean_object* v___x_1967_; uint8_t v_isShared_1968_; uint8_t v_isSharedCheck_1976_; 
v_k_1964_ = lean_ctor_get(v_l_1361_, 1);
v_v_1965_ = lean_ctor_get(v_l_1361_, 2);
v_isSharedCheck_1976_ = !lean_is_exclusive(v_l_1361_);
if (v_isSharedCheck_1976_ == 0)
{
lean_object* v_unused_1977_; lean_object* v_unused_1978_; lean_object* v_unused_1979_; 
v_unused_1977_ = lean_ctor_get(v_l_1361_, 4);
lean_dec(v_unused_1977_);
v_unused_1978_ = lean_ctor_get(v_l_1361_, 3);
lean_dec(v_unused_1978_);
v_unused_1979_ = lean_ctor_get(v_l_1361_, 0);
lean_dec(v_unused_1979_);
v___x_1967_ = v_l_1361_;
v_isShared_1968_ = v_isSharedCheck_1976_;
goto v_resetjp_1966_;
}
else
{
lean_inc(v_v_1965_);
lean_inc(v_k_1964_);
lean_dec(v_l_1361_);
v___x_1967_ = lean_box(0);
v_isShared_1968_ = v_isSharedCheck_1976_;
goto v_resetjp_1966_;
}
v_resetjp_1966_:
{
lean_object* v___x_1969_; lean_object* v___x_1971_; 
v___x_1969_ = lean_unsigned_to_nat(3u);
if (v_isShared_1968_ == 0)
{
lean_ctor_set(v___x_1967_, 3, v_r_1945_);
lean_ctor_set(v___x_1967_, 2, v_v_1360_);
lean_ctor_set(v___x_1967_, 1, v_k_1359_);
lean_ctor_set(v___x_1967_, 0, v___x_1853_);
v___x_1971_ = v___x_1967_;
goto v_reusejp_1970_;
}
else
{
lean_object* v_reuseFailAlloc_1975_; 
v_reuseFailAlloc_1975_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1975_, 0, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_1975_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1975_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1975_, 3, v_r_1945_);
lean_ctor_set(v_reuseFailAlloc_1975_, 4, v_r_1945_);
v___x_1971_ = v_reuseFailAlloc_1975_;
goto v_reusejp_1970_;
}
v_reusejp_1970_:
{
lean_object* v___x_1973_; 
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v___x_1971_);
lean_ctor_set(v___x_1364_, 3, v_l_1944_);
lean_ctor_set(v___x_1364_, 2, v_v_1965_);
lean_ctor_set(v___x_1364_, 1, v_k_1964_);
lean_ctor_set(v___x_1364_, 0, v___x_1969_);
v___x_1973_ = v___x_1364_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v___x_1969_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v_k_1964_);
lean_ctor_set(v_reuseFailAlloc_1974_, 2, v_v_1965_);
lean_ctor_set(v_reuseFailAlloc_1974_, 3, v_l_1944_);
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
}
else
{
lean_object* v_r_1980_; 
v_r_1980_ = lean_ctor_get(v_l_1361_, 4);
lean_inc(v_r_1980_);
if (lean_obj_tag(v_r_1980_) == 0)
{
lean_object* v_k_1981_; lean_object* v_v_1982_; lean_object* v___x_1984_; uint8_t v_isShared_1985_; uint8_t v_isSharedCheck_2005_; 
lean_inc(v_l_1944_);
v_k_1981_ = lean_ctor_get(v_l_1361_, 1);
v_v_1982_ = lean_ctor_get(v_l_1361_, 2);
v_isSharedCheck_2005_ = !lean_is_exclusive(v_l_1361_);
if (v_isSharedCheck_2005_ == 0)
{
lean_object* v_unused_2006_; lean_object* v_unused_2007_; lean_object* v_unused_2008_; 
v_unused_2006_ = lean_ctor_get(v_l_1361_, 4);
lean_dec(v_unused_2006_);
v_unused_2007_ = lean_ctor_get(v_l_1361_, 3);
lean_dec(v_unused_2007_);
v_unused_2008_ = lean_ctor_get(v_l_1361_, 0);
lean_dec(v_unused_2008_);
v___x_1984_ = v_l_1361_;
v_isShared_1985_ = v_isSharedCheck_2005_;
goto v_resetjp_1983_;
}
else
{
lean_inc(v_v_1982_);
lean_inc(v_k_1981_);
lean_dec(v_l_1361_);
v___x_1984_ = lean_box(0);
v_isShared_1985_ = v_isSharedCheck_2005_;
goto v_resetjp_1983_;
}
v_resetjp_1983_:
{
lean_object* v_k_1986_; lean_object* v_v_1987_; lean_object* v___x_1989_; uint8_t v_isShared_1990_; uint8_t v_isSharedCheck_2001_; 
v_k_1986_ = lean_ctor_get(v_r_1980_, 1);
v_v_1987_ = lean_ctor_get(v_r_1980_, 2);
v_isSharedCheck_2001_ = !lean_is_exclusive(v_r_1980_);
if (v_isSharedCheck_2001_ == 0)
{
lean_object* v_unused_2002_; lean_object* v_unused_2003_; lean_object* v_unused_2004_; 
v_unused_2002_ = lean_ctor_get(v_r_1980_, 4);
lean_dec(v_unused_2002_);
v_unused_2003_ = lean_ctor_get(v_r_1980_, 3);
lean_dec(v_unused_2003_);
v_unused_2004_ = lean_ctor_get(v_r_1980_, 0);
lean_dec(v_unused_2004_);
v___x_1989_ = v_r_1980_;
v_isShared_1990_ = v_isSharedCheck_2001_;
goto v_resetjp_1988_;
}
else
{
lean_inc(v_v_1987_);
lean_inc(v_k_1986_);
lean_dec(v_r_1980_);
v___x_1989_ = lean_box(0);
v_isShared_1990_ = v_isSharedCheck_2001_;
goto v_resetjp_1988_;
}
v_resetjp_1988_:
{
lean_object* v___x_1991_; lean_object* v___x_1993_; 
v___x_1991_ = lean_unsigned_to_nat(3u);
if (v_isShared_1990_ == 0)
{
lean_ctor_set(v___x_1989_, 4, v_l_1944_);
lean_ctor_set(v___x_1989_, 3, v_l_1944_);
lean_ctor_set(v___x_1989_, 2, v_v_1982_);
lean_ctor_set(v___x_1989_, 1, v_k_1981_);
lean_ctor_set(v___x_1989_, 0, v___x_1853_);
v___x_1993_ = v___x_1989_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v_k_1981_);
lean_ctor_set(v_reuseFailAlloc_2000_, 2, v_v_1982_);
lean_ctor_set(v_reuseFailAlloc_2000_, 3, v_l_1944_);
lean_ctor_set(v_reuseFailAlloc_2000_, 4, v_l_1944_);
v___x_1993_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
lean_object* v___x_1995_; 
if (v_isShared_1985_ == 0)
{
lean_ctor_set(v___x_1984_, 4, v_l_1944_);
lean_ctor_set(v___x_1984_, 2, v_v_1360_);
lean_ctor_set(v___x_1984_, 1, v_k_1359_);
lean_ctor_set(v___x_1984_, 0, v___x_1853_);
v___x_1995_ = v___x_1984_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_1999_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_1999_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_1999_, 3, v_l_1944_);
lean_ctor_set(v_reuseFailAlloc_1999_, 4, v_l_1944_);
v___x_1995_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
lean_object* v___x_1997_; 
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v___x_1995_);
lean_ctor_set(v___x_1364_, 3, v___x_1993_);
lean_ctor_set(v___x_1364_, 2, v_v_1987_);
lean_ctor_set(v___x_1364_, 1, v_k_1986_);
lean_ctor_set(v___x_1364_, 0, v___x_1991_);
v___x_1997_ = v___x_1364_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v___x_1991_);
lean_ctor_set(v_reuseFailAlloc_1998_, 1, v_k_1986_);
lean_ctor_set(v_reuseFailAlloc_1998_, 2, v_v_1987_);
lean_ctor_set(v_reuseFailAlloc_1998_, 3, v___x_1993_);
lean_ctor_set(v_reuseFailAlloc_1998_, 4, v___x_1995_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
}
}
}
}
else
{
lean_object* v___x_2009_; lean_object* v___x_2011_; 
v___x_2009_ = lean_unsigned_to_nat(2u);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v_r_1980_);
lean_ctor_set(v___x_1364_, 0, v___x_2009_);
v___x_2011_ = v___x_1364_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v___x_2009_);
lean_ctor_set(v_reuseFailAlloc_2012_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_2012_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_2012_, 3, v_l_1361_);
lean_ctor_set(v_reuseFailAlloc_2012_, 4, v_r_1980_);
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
else
{
lean_object* v___x_2014_; 
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 4, v_l_1361_);
lean_ctor_set(v___x_1364_, 0, v___x_1853_);
v___x_2014_ = v___x_1364_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2015_; 
v_reuseFailAlloc_2015_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2015_, 0, v___x_1853_);
lean_ctor_set(v_reuseFailAlloc_2015_, 1, v_k_1359_);
lean_ctor_set(v_reuseFailAlloc_2015_, 2, v_v_1360_);
lean_ctor_set(v_reuseFailAlloc_2015_, 3, v_l_1361_);
lean_ctor_set(v_reuseFailAlloc_2015_, 4, v_l_1361_);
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
}
}
}
else
{
return v_t_1358_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg___boxed(lean_object* v_k_2018_, lean_object* v_t_2019_){
_start:
{
lean_object* v_res_2020_; 
v_res_2020_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_2018_, v_t_2019_);
lean_dec(v_k_2018_);
return v_res_2020_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(lean_object* v_xs_2021_, lean_object* v_v_2022_, lean_object* v_i_2023_){
_start:
{
lean_object* v___x_2024_; uint8_t v___x_2025_; 
v___x_2024_ = lean_array_get_size(v_xs_2021_);
v___x_2025_ = lean_nat_dec_lt(v_i_2023_, v___x_2024_);
if (v___x_2025_ == 0)
{
lean_object* v___x_2026_; 
lean_dec(v_i_2023_);
v___x_2026_ = lean_box(0);
return v___x_2026_;
}
else
{
lean_object* v___x_2027_; uint8_t v___x_2028_; 
v___x_2027_ = lean_array_fget_borrowed(v_xs_2021_, v_i_2023_);
v___x_2028_ = l_Lean_instBEqFVarId_beq(v___x_2027_, v_v_2022_);
if (v___x_2028_ == 0)
{
lean_object* v___x_2029_; lean_object* v___x_2030_; 
v___x_2029_ = lean_unsigned_to_nat(1u);
v___x_2030_ = lean_nat_add(v_i_2023_, v___x_2029_);
lean_dec(v_i_2023_);
v_i_2023_ = v___x_2030_;
goto _start;
}
else
{
lean_object* v___x_2032_; 
v___x_2032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2032_, 0, v_i_2023_);
return v___x_2032_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_xs_2033_, lean_object* v_v_2034_, lean_object* v_i_2035_){
_start:
{
lean_object* v_res_2036_; 
v_res_2036_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(v_xs_2033_, v_v_2034_, v_i_2035_);
lean_dec(v_v_2034_);
lean_dec_ref(v_xs_2033_);
return v_res_2036_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(lean_object* v_xs_2037_, lean_object* v_v_2038_){
_start:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; 
v___x_2039_ = lean_unsigned_to_nat(0u);
v___x_2040_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1_spec__3(v_xs_2037_, v_v_2038_, v___x_2039_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1___boxed(lean_object* v_xs_2041_, lean_object* v_v_2042_){
_start:
{
lean_object* v_res_2043_; 
v_res_2043_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(v_xs_2041_, v_v_2042_);
lean_dec(v_v_2042_);
lean_dec_ref(v_xs_2041_);
return v_res_2043_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(lean_object* v_x_2044_, size_t v_x_2045_, lean_object* v_x_2046_){
_start:
{
if (lean_obj_tag(v_x_2044_) == 0)
{
lean_object* v_es_2047_; lean_object* v___x_2048_; size_t v___x_2049_; size_t v___x_2050_; lean_object* v_j_2051_; lean_object* v_entry_2052_; 
v_es_2047_ = lean_ctor_get(v_x_2044_, 0);
v___x_2048_ = lean_box(2);
v___x_2049_ = ((size_t)31ULL);
v___x_2050_ = lean_usize_land(v_x_2045_, v___x_2049_);
v_j_2051_ = lean_usize_to_nat(v___x_2050_);
v_entry_2052_ = lean_array_get(v___x_2048_, v_es_2047_, v_j_2051_);
switch(lean_obj_tag(v_entry_2052_))
{
case 0:
{
lean_object* v_key_2053_; uint8_t v___x_2054_; 
v_key_2053_ = lean_ctor_get(v_entry_2052_, 0);
lean_inc(v_key_2053_);
lean_dec_ref_known(v_entry_2052_, 2);
v___x_2054_ = l_Lean_instBEqFVarId_beq(v_x_2046_, v_key_2053_);
lean_dec(v_key_2053_);
if (v___x_2054_ == 0)
{
lean_dec(v_j_2051_);
return v_x_2044_;
}
else
{
lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2062_; 
lean_inc_ref(v_es_2047_);
v_isSharedCheck_2062_ = !lean_is_exclusive(v_x_2044_);
if (v_isSharedCheck_2062_ == 0)
{
lean_object* v_unused_2063_; 
v_unused_2063_ = lean_ctor_get(v_x_2044_, 0);
lean_dec(v_unused_2063_);
v___x_2056_ = v_x_2044_;
v_isShared_2057_ = v_isSharedCheck_2062_;
goto v_resetjp_2055_;
}
else
{
lean_dec(v_x_2044_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2062_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
lean_object* v___x_2058_; lean_object* v___x_2060_; 
v___x_2058_ = lean_array_set(v_es_2047_, v_j_2051_, v___x_2048_);
lean_dec(v_j_2051_);
if (v_isShared_2057_ == 0)
{
lean_ctor_set(v___x_2056_, 0, v___x_2058_);
v___x_2060_ = v___x_2056_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v___x_2058_);
v___x_2060_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
return v___x_2060_;
}
}
}
}
case 1:
{
lean_object* v___x_2065_; uint8_t v_isShared_2066_; uint8_t v_isSharedCheck_2098_; 
lean_inc_ref(v_es_2047_);
v_isSharedCheck_2098_ = !lean_is_exclusive(v_x_2044_);
if (v_isSharedCheck_2098_ == 0)
{
lean_object* v_unused_2099_; 
v_unused_2099_ = lean_ctor_get(v_x_2044_, 0);
lean_dec(v_unused_2099_);
v___x_2065_ = v_x_2044_;
v_isShared_2066_ = v_isSharedCheck_2098_;
goto v_resetjp_2064_;
}
else
{
lean_dec(v_x_2044_);
v___x_2065_ = lean_box(0);
v_isShared_2066_ = v_isSharedCheck_2098_;
goto v_resetjp_2064_;
}
v_resetjp_2064_:
{
lean_object* v_node_2067_; lean_object* v___x_2069_; uint8_t v_isShared_2070_; uint8_t v_isSharedCheck_2097_; 
v_node_2067_ = lean_ctor_get(v_entry_2052_, 0);
v_isSharedCheck_2097_ = !lean_is_exclusive(v_entry_2052_);
if (v_isSharedCheck_2097_ == 0)
{
v___x_2069_ = v_entry_2052_;
v_isShared_2070_ = v_isSharedCheck_2097_;
goto v_resetjp_2068_;
}
else
{
lean_inc(v_node_2067_);
lean_dec(v_entry_2052_);
v___x_2069_ = lean_box(0);
v_isShared_2070_ = v_isSharedCheck_2097_;
goto v_resetjp_2068_;
}
v_resetjp_2068_:
{
size_t v___x_2071_; lean_object* v_entries_2072_; size_t v___x_2073_; lean_object* v_newNode_2074_; lean_object* v___x_2075_; 
v___x_2071_ = ((size_t)5ULL);
v_entries_2072_ = lean_array_set(v_es_2047_, v_j_2051_, v___x_2048_);
v___x_2073_ = lean_usize_shift_right(v_x_2045_, v___x_2071_);
v_newNode_2074_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_node_2067_, v___x_2073_, v_x_2046_);
lean_inc_ref(v_newNode_2074_);
v___x_2075_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_2074_);
if (lean_obj_tag(v___x_2075_) == 0)
{
lean_object* v___x_2077_; 
if (v_isShared_2070_ == 0)
{
lean_ctor_set(v___x_2069_, 0, v_newNode_2074_);
v___x_2077_ = v___x_2069_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v_newNode_2074_);
v___x_2077_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
lean_object* v___x_2078_; lean_object* v___x_2080_; 
v___x_2078_ = lean_array_set(v_entries_2072_, v_j_2051_, v___x_2077_);
lean_dec(v_j_2051_);
if (v_isShared_2066_ == 0)
{
lean_ctor_set(v___x_2065_, 0, v___x_2078_);
v___x_2080_ = v___x_2065_;
goto v_reusejp_2079_;
}
else
{
lean_object* v_reuseFailAlloc_2081_; 
v_reuseFailAlloc_2081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2081_, 0, v___x_2078_);
v___x_2080_ = v_reuseFailAlloc_2081_;
goto v_reusejp_2079_;
}
v_reusejp_2079_:
{
return v___x_2080_;
}
}
}
else
{
lean_object* v_val_2083_; lean_object* v_fst_2084_; lean_object* v_snd_2085_; lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2096_; 
lean_dec_ref(v_newNode_2074_);
lean_del_object(v___x_2069_);
v_val_2083_ = lean_ctor_get(v___x_2075_, 0);
lean_inc(v_val_2083_);
lean_dec_ref_known(v___x_2075_, 1);
v_fst_2084_ = lean_ctor_get(v_val_2083_, 0);
v_snd_2085_ = lean_ctor_get(v_val_2083_, 1);
v_isSharedCheck_2096_ = !lean_is_exclusive(v_val_2083_);
if (v_isSharedCheck_2096_ == 0)
{
v___x_2087_ = v_val_2083_;
v_isShared_2088_ = v_isSharedCheck_2096_;
goto v_resetjp_2086_;
}
else
{
lean_inc(v_snd_2085_);
lean_inc(v_fst_2084_);
lean_dec(v_val_2083_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2096_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v___x_2090_; 
if (v_isShared_2088_ == 0)
{
v___x_2090_ = v___x_2087_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v_fst_2084_);
lean_ctor_set(v_reuseFailAlloc_2095_, 1, v_snd_2085_);
v___x_2090_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
lean_object* v___x_2091_; lean_object* v___x_2093_; 
v___x_2091_ = lean_array_set(v_entries_2072_, v_j_2051_, v___x_2090_);
lean_dec(v_j_2051_);
if (v_isShared_2066_ == 0)
{
lean_ctor_set(v___x_2065_, 0, v___x_2091_);
v___x_2093_ = v___x_2065_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2094_; 
v_reuseFailAlloc_2094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2094_, 0, v___x_2091_);
v___x_2093_ = v_reuseFailAlloc_2094_;
goto v_reusejp_2092_;
}
v_reusejp_2092_:
{
return v___x_2093_;
}
}
}
}
}
}
}
default: 
{
lean_dec(v_j_2051_);
return v_x_2044_;
}
}
}
else
{
lean_object* v_ks_2100_; lean_object* v_vs_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2115_; 
v_ks_2100_ = lean_ctor_get(v_x_2044_, 0);
v_vs_2101_ = lean_ctor_get(v_x_2044_, 1);
v_isSharedCheck_2115_ = !lean_is_exclusive(v_x_2044_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_2103_ = v_x_2044_;
v_isShared_2104_ = v_isSharedCheck_2115_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_vs_2101_);
lean_inc(v_ks_2100_);
lean_dec(v_x_2044_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2115_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
lean_object* v___x_2105_; 
v___x_2105_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0_spec__1(v_ks_2100_, v_x_2046_);
if (lean_obj_tag(v___x_2105_) == 0)
{
lean_object* v___x_2107_; 
if (v_isShared_2104_ == 0)
{
v___x_2107_ = v___x_2103_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v_ks_2100_);
lean_ctor_set(v_reuseFailAlloc_2108_, 1, v_vs_2101_);
v___x_2107_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
return v___x_2107_;
}
}
else
{
lean_object* v_val_2109_; lean_object* v_keys_x27_2110_; lean_object* v_vals_x27_2111_; lean_object* v___x_2113_; 
v_val_2109_ = lean_ctor_get(v___x_2105_, 0);
lean_inc_n(v_val_2109_, 2);
lean_dec_ref_known(v___x_2105_, 1);
v_keys_x27_2110_ = l_Array_eraseIdx___redArg(v_ks_2100_, v_val_2109_);
v_vals_x27_2111_ = l_Array_eraseIdx___redArg(v_vs_2101_, v_val_2109_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 1, v_vals_x27_2111_);
lean_ctor_set(v___x_2103_, 0, v_keys_x27_2110_);
v___x_2113_ = v___x_2103_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v_keys_x27_2110_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_vals_x27_2111_);
v___x_2113_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
return v___x_2113_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg___boxed(lean_object* v_x_2116_, lean_object* v_x_2117_, lean_object* v_x_2118_){
_start:
{
size_t v_x_2640__boxed_2119_; lean_object* v_res_2120_; 
v_x_2640__boxed_2119_ = lean_unbox_usize(v_x_2117_);
lean_dec(v_x_2117_);
v_res_2120_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2116_, v_x_2640__boxed_2119_, v_x_2118_);
lean_dec(v_x_2118_);
return v_res_2120_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(lean_object* v_x_2121_, lean_object* v_x_2122_){
_start:
{
uint64_t v___x_2123_; size_t v_h_2124_; lean_object* v___x_2125_; 
v___x_2123_ = l_Lean_instHashableFVarId_hash(v_x_2122_);
v_h_2124_ = lean_uint64_to_usize(v___x_2123_);
v___x_2125_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2121_, v_h_2124_, v_x_2122_);
return v___x_2125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg___boxed(lean_object* v_x_2126_, lean_object* v_x_2127_){
_start:
{
lean_object* v_res_2128_; 
v_res_2128_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_x_2126_, v_x_2127_);
lean_dec(v_x_2127_);
return v_res_2128_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase(lean_object* v_lctx_2129_, lean_object* v_fvarId_2130_){
_start:
{
lean_object* v_fvarIdToDecl_2131_; lean_object* v_decls_2132_; lean_object* v_auxDeclToFullName_2133_; lean_object* v___x_2134_; 
v_fvarIdToDecl_2131_ = lean_ctor_get(v_lctx_2129_, 0);
v_decls_2132_ = lean_ctor_get(v_lctx_2129_, 1);
v_auxDeclToFullName_2133_ = lean_ctor_get(v_lctx_2129_, 2);
v___x_2134_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_2131_, v_fvarId_2130_);
if (lean_obj_tag(v___x_2134_) == 0)
{
return v_lctx_2129_;
}
else
{
lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2154_; 
lean_inc(v_auxDeclToFullName_2133_);
lean_inc_ref(v_decls_2132_);
lean_inc_ref(v_fvarIdToDecl_2131_);
v_isSharedCheck_2154_ = !lean_is_exclusive(v_lctx_2129_);
if (v_isSharedCheck_2154_ == 0)
{
lean_object* v_unused_2155_; lean_object* v_unused_2156_; lean_object* v_unused_2157_; 
v_unused_2155_ = lean_ctor_get(v_lctx_2129_, 2);
lean_dec(v_unused_2155_);
v_unused_2156_ = lean_ctor_get(v_lctx_2129_, 1);
lean_dec(v_unused_2156_);
v_unused_2157_ = lean_ctor_get(v_lctx_2129_, 0);
lean_dec(v_unused_2157_);
v___x_2136_ = v_lctx_2129_;
v_isShared_2137_ = v_isSharedCheck_2154_;
goto v_resetjp_2135_;
}
else
{
lean_dec(v_lctx_2129_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2154_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v_val_2138_; lean_object* v___x_2139_; lean_object* v___y_2141_; lean_object* v_index_2153_; 
v_val_2138_ = lean_ctor_get(v___x_2134_, 0);
lean_inc(v_val_2138_);
lean_dec_ref_known(v___x_2134_, 1);
v___x_2139_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_fvarIdToDecl_2131_, v_fvarId_2130_);
v_index_2153_ = lean_ctor_get(v_val_2138_, 0);
lean_inc(v_index_2153_);
v___y_2141_ = v_index_2153_;
goto v___jp_2140_;
v___jp_2140_:
{
lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; uint8_t v___x_2145_; 
v___x_2142_ = lean_box(0);
v___x_2143_ = l_Lean_PersistentArray_set___redArg(v_decls_2132_, v___y_2141_, v___x_2142_);
lean_dec(v___y_2141_);
v___x_2144_ = l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(v___x_2143_);
v___x_2145_ = l_Lean_LocalDecl_isAuxDecl(v_val_2138_);
lean_dec(v_val_2138_);
if (v___x_2145_ == 0)
{
lean_object* v___x_2147_; 
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 1, v___x_2144_);
lean_ctor_set(v___x_2136_, 0, v___x_2139_);
v___x_2147_ = v___x_2136_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2148_; 
v_reuseFailAlloc_2148_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2148_, 0, v___x_2139_);
lean_ctor_set(v_reuseFailAlloc_2148_, 1, v___x_2144_);
lean_ctor_set(v_reuseFailAlloc_2148_, 2, v_auxDeclToFullName_2133_);
v___x_2147_ = v_reuseFailAlloc_2148_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
return v___x_2147_;
}
}
else
{
lean_object* v___x_2149_; lean_object* v___x_2151_; 
v___x_2149_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_fvarId_2130_, v_auxDeclToFullName_2133_);
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 2, v___x_2149_);
lean_ctor_set(v___x_2136_, 1, v___x_2144_);
lean_ctor_set(v___x_2136_, 0, v___x_2139_);
v___x_2151_ = v___x_2136_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v___x_2139_);
lean_ctor_set(v_reuseFailAlloc_2152_, 1, v___x_2144_);
lean_ctor_set(v_reuseFailAlloc_2152_, 2, v___x_2149_);
v___x_2151_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
return v___x_2151_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_erase___boxed(lean_object* v_lctx_2158_, lean_object* v_fvarId_2159_){
_start:
{
lean_object* v_res_2160_; 
v_res_2160_ = l_Lean_LocalContext_erase(v_lctx_2158_, v_fvarId_2159_);
lean_dec(v_fvarId_2159_);
return v_res_2160_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(lean_object* v_00_u03b2_2161_, lean_object* v_x_2162_, lean_object* v_x_2163_){
_start:
{
lean_object* v___x_2164_; 
v___x_2164_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_x_2162_, v_x_2163_);
return v___x_2164_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___boxed(lean_object* v_00_u03b2_2165_, lean_object* v_x_2166_, lean_object* v_x_2167_){
_start:
{
lean_object* v_res_2168_; 
v_res_2168_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0(v_00_u03b2_2165_, v_x_2166_, v_x_2167_);
lean_dec(v_x_2167_);
return v_res_2168_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(lean_object* v_00_u03b2_2169_, lean_object* v_k_2170_, lean_object* v_t_2171_, lean_object* v_h_2172_){
_start:
{
lean_object* v___x_2173_; 
v___x_2173_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v_k_2170_, v_t_2171_);
return v___x_2173_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___boxed(lean_object* v_00_u03b2_2174_, lean_object* v_k_2175_, lean_object* v_t_2176_, lean_object* v_h_2177_){
_start:
{
lean_object* v_res_2178_; 
v_res_2178_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1(v_00_u03b2_2174_, v_k_2175_, v_t_2176_, v_h_2177_);
lean_dec(v_k_2175_);
return v_res_2178_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(lean_object* v_00_u03b2_2179_, lean_object* v_x_2180_, size_t v_x_2181_, lean_object* v_x_2182_){
_start:
{
lean_object* v___x_2183_; 
v___x_2183_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___redArg(v_x_2180_, v_x_2181_, v_x_2182_);
return v___x_2183_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2184_, lean_object* v_x_2185_, lean_object* v_x_2186_, lean_object* v_x_2187_){
_start:
{
size_t v_x_2862__boxed_2188_; lean_object* v_res_2189_; 
v_x_2862__boxed_2188_ = lean_unbox_usize(v_x_2186_);
lean_dec(v_x_2186_);
v_res_2189_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0_spec__0(v_00_u03b2_2184_, v_x_2185_, v_x_2862__boxed_2188_, v_x_2187_);
lean_dec(v_x_2187_);
return v_res_2189_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_pop(lean_object* v_lctx_2190_){
_start:
{
lean_object* v_decls_2191_; lean_object* v_fvarIdToDecl_2192_; lean_object* v_auxDeclToFullName_2193_; lean_object* v_size_2194_; lean_object* v___x_2195_; uint8_t v___x_2196_; 
v_decls_2191_ = lean_ctor_get(v_lctx_2190_, 1);
v_fvarIdToDecl_2192_ = lean_ctor_get(v_lctx_2190_, 0);
v_auxDeclToFullName_2193_ = lean_ctor_get(v_lctx_2190_, 2);
v_size_2194_ = lean_ctor_get(v_decls_2191_, 2);
v___x_2195_ = lean_unsigned_to_nat(0u);
v___x_2196_ = lean_nat_dec_eq(v_size_2194_, v___x_2195_);
if (v___x_2196_ == 0)
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v___x_2197_ = lean_box(0);
v___x_2198_ = lean_unsigned_to_nat(1u);
v___x_2199_ = lean_nat_sub(v_size_2194_, v___x_2198_);
v___x_2200_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2197_, v_decls_2191_, v___x_2199_);
lean_dec(v___x_2199_);
if (lean_obj_tag(v___x_2200_) == 0)
{
return v_lctx_2190_;
}
else
{
lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2219_; 
lean_inc(v_auxDeclToFullName_2193_);
lean_inc_ref(v_fvarIdToDecl_2192_);
lean_inc_ref(v_decls_2191_);
v_isSharedCheck_2219_ = !lean_is_exclusive(v_lctx_2190_);
if (v_isSharedCheck_2219_ == 0)
{
lean_object* v_unused_2220_; lean_object* v_unused_2221_; lean_object* v_unused_2222_; 
v_unused_2220_ = lean_ctor_get(v_lctx_2190_, 2);
lean_dec(v_unused_2220_);
v_unused_2221_ = lean_ctor_get(v_lctx_2190_, 1);
lean_dec(v_unused_2221_);
v_unused_2222_ = lean_ctor_get(v_lctx_2190_, 0);
lean_dec(v_unused_2222_);
v___x_2202_ = v_lctx_2190_;
v_isShared_2203_ = v_isSharedCheck_2219_;
goto v_resetjp_2201_;
}
else
{
lean_dec(v_lctx_2190_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2219_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
lean_object* v_val_2204_; lean_object* v___y_2206_; lean_object* v_fvarId_2218_; 
v_val_2204_ = lean_ctor_get(v___x_2200_, 0);
lean_inc(v_val_2204_);
lean_dec_ref_known(v___x_2200_, 1);
v_fvarId_2218_ = lean_ctor_get(v_val_2204_, 1);
lean_inc(v_fvarId_2218_);
v___y_2206_ = v_fvarId_2218_;
goto v___jp_2205_;
v___jp_2205_:
{
lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; uint8_t v___x_2210_; 
v___x_2207_ = l_Lean_PersistentHashMap_erase___at___00Lean_LocalContext_erase_spec__0___redArg(v_fvarIdToDecl_2192_, v___y_2206_);
v___x_2208_ = l_Lean_PersistentArray_pop___redArg(v_decls_2191_);
v___x_2209_ = l___private_Lean_LocalContext_0__Lean_LocalContext_popTailNoneAux(v___x_2208_);
v___x_2210_ = l_Lean_LocalDecl_isAuxDecl(v_val_2204_);
lean_dec(v_val_2204_);
if (v___x_2210_ == 0)
{
lean_object* v___x_2212_; 
lean_dec(v___y_2206_);
if (v_isShared_2203_ == 0)
{
lean_ctor_set(v___x_2202_, 1, v___x_2209_);
lean_ctor_set(v___x_2202_, 0, v___x_2207_);
v___x_2212_ = v___x_2202_;
goto v_reusejp_2211_;
}
else
{
lean_object* v_reuseFailAlloc_2213_; 
v_reuseFailAlloc_2213_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2213_, 0, v___x_2207_);
lean_ctor_set(v_reuseFailAlloc_2213_, 1, v___x_2209_);
lean_ctor_set(v_reuseFailAlloc_2213_, 2, v_auxDeclToFullName_2193_);
v___x_2212_ = v_reuseFailAlloc_2213_;
goto v_reusejp_2211_;
}
v_reusejp_2211_:
{
return v___x_2212_;
}
}
else
{
lean_object* v___x_2214_; lean_object* v___x_2216_; 
v___x_2214_ = l_Std_DTreeMap_Internal_Impl_erase___at___00Lean_LocalContext_erase_spec__1___redArg(v___y_2206_, v_auxDeclToFullName_2193_);
lean_dec(v___y_2206_);
if (v_isShared_2203_ == 0)
{
lean_ctor_set(v___x_2202_, 2, v___x_2214_);
lean_ctor_set(v___x_2202_, 1, v___x_2209_);
lean_ctor_set(v___x_2202_, 0, v___x_2207_);
v___x_2216_ = v___x_2202_;
goto v_reusejp_2215_;
}
else
{
lean_object* v_reuseFailAlloc_2217_; 
v_reuseFailAlloc_2217_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2217_, 0, v___x_2207_);
lean_ctor_set(v_reuseFailAlloc_2217_, 1, v___x_2209_);
lean_ctor_set(v_reuseFailAlloc_2217_, 2, v___x_2214_);
v___x_2216_ = v_reuseFailAlloc_2217_;
goto v_reusejp_2215_;
}
v_reusejp_2215_:
{
return v___x_2216_;
}
}
}
}
}
}
else
{
return v_lctx_2190_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(lean_object* v_userName_2223_, lean_object* v_as_2224_, lean_object* v_i_2225_){
_start:
{
lean_object* v_zero_2226_; uint8_t v_isZero_2227_; 
v_zero_2226_ = lean_unsigned_to_nat(0u);
v_isZero_2227_ = lean_nat_dec_eq(v_i_2225_, v_zero_2226_);
if (v_isZero_2227_ == 1)
{
lean_object* v___x_2228_; 
lean_dec(v_i_2225_);
v___x_2228_ = lean_box(0);
return v___x_2228_;
}
else
{
lean_object* v_one_2229_; lean_object* v_n_2230_; lean_object* v___x_2231_; lean_object* v___y_2233_; 
v_one_2229_ = lean_unsigned_to_nat(1u);
v_n_2230_ = lean_nat_sub(v_i_2225_, v_one_2229_);
lean_dec(v_i_2225_);
v___x_2231_ = lean_array_fget_borrowed(v_as_2224_, v_n_2230_);
if (lean_obj_tag(v___x_2231_) == 0)
{
v_i_2225_ = v_n_2230_;
goto _start;
}
else
{
lean_object* v_val_2237_; lean_object* v_userName_2238_; 
v_val_2237_ = lean_ctor_get(v___x_2231_, 0);
v_userName_2238_ = lean_ctor_get(v_val_2237_, 2);
v___y_2233_ = v_userName_2238_;
goto v___jp_2232_;
}
v___jp_2232_:
{
uint8_t v___x_2234_; 
v___x_2234_ = lean_name_eq(v___y_2233_, v_userName_2223_);
if (v___x_2234_ == 0)
{
v_i_2225_ = v_n_2230_;
goto _start;
}
else
{
lean_dec(v_n_2230_);
lean_inc(v___x_2231_);
return v___x_2231_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_userName_2239_, lean_object* v_as_2240_, lean_object* v_i_2241_){
_start:
{
lean_object* v_res_2242_; 
v_res_2242_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2239_, v_as_2240_, v_i_2241_);
lean_dec_ref(v_as_2240_);
lean_dec(v_userName_2239_);
return v_res_2242_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(lean_object* v_userName_2243_, lean_object* v_as_2244_, lean_object* v_i_2245_){
_start:
{
lean_object* v_zero_2246_; uint8_t v_isZero_2247_; 
v_zero_2246_ = lean_unsigned_to_nat(0u);
v_isZero_2247_ = lean_nat_dec_eq(v_i_2245_, v_zero_2246_);
if (v_isZero_2247_ == 1)
{
lean_object* v___x_2248_; 
lean_dec(v_i_2245_);
v___x_2248_ = lean_box(0);
return v___x_2248_;
}
else
{
lean_object* v_one_2249_; lean_object* v_n_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; 
v_one_2249_ = lean_unsigned_to_nat(1u);
v_n_2250_ = lean_nat_sub(v_i_2245_, v_one_2249_);
lean_dec(v_i_2245_);
v___x_2251_ = lean_array_fget_borrowed(v_as_2244_, v_n_2250_);
v___x_2252_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2243_, v___x_2251_);
if (lean_obj_tag(v___x_2252_) == 0)
{
v_i_2245_ = v_n_2250_;
goto _start;
}
else
{
lean_dec(v_n_2250_);
return v___x_2252_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(lean_object* v_userName_2254_, lean_object* v_x_2255_){
_start:
{
if (lean_obj_tag(v_x_2255_) == 0)
{
lean_object* v_cs_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v_cs_2256_ = lean_ctor_get(v_x_2255_, 0);
v___x_2257_ = lean_array_get_size(v_cs_2256_);
v___x_2258_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2254_, v_cs_2256_, v___x_2257_);
return v___x_2258_;
}
else
{
lean_object* v_vs_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v_vs_2259_ = lean_ctor_get(v_x_2255_, 0);
v___x_2260_ = lean_array_get_size(v_vs_2259_);
v___x_2261_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2254_, v_vs_2259_, v___x_2260_);
return v___x_2261_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1___boxed(lean_object* v_userName_2262_, lean_object* v_x_2263_){
_start:
{
lean_object* v_res_2264_; 
v_res_2264_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2262_, v_x_2263_);
lean_dec_ref(v_x_2263_);
lean_dec(v_userName_2262_);
return v_res_2264_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_userName_2265_, lean_object* v_as_2266_, lean_object* v_i_2267_){
_start:
{
lean_object* v_res_2268_; 
v_res_2268_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2265_, v_as_2266_, v_i_2267_);
lean_dec_ref(v_as_2266_);
lean_dec(v_userName_2265_);
return v_res_2268_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(lean_object* v_userName_2269_, lean_object* v_t_2270_){
_start:
{
lean_object* v_root_2271_; lean_object* v_tail_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
v_root_2271_ = lean_ctor_get(v_t_2270_, 0);
v_tail_2272_ = lean_ctor_get(v_t_2270_, 1);
v___x_2273_ = lean_array_get_size(v_tail_2272_);
v___x_2274_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2269_, v_tail_2272_, v___x_2273_);
if (lean_obj_tag(v___x_2274_) == 0)
{
lean_object* v___x_2275_; 
v___x_2275_ = l_Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1(v_userName_2269_, v_root_2271_);
return v___x_2275_;
}
else
{
return v___x_2274_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0___boxed(lean_object* v_userName_2276_, lean_object* v_t_2277_){
_start:
{
lean_object* v_res_2278_; 
v_res_2278_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(v_userName_2276_, v_t_2277_);
lean_dec_ref(v_t_2277_);
lean_dec(v_userName_2276_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f(lean_object* v_lctx_2279_, lean_object* v_userName_2280_){
_start:
{
lean_object* v_decls_2281_; lean_object* v___x_2282_; 
v_decls_2281_ = lean_ctor_get(v_lctx_2279_, 1);
v___x_2282_ = l_Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0(v_userName_2280_, v_decls_2281_);
return v___x_2282_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserName_x3f___boxed(lean_object* v_lctx_2283_, lean_object* v_userName_2284_){
_start:
{
lean_object* v_res_2285_; 
v_res_2285_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2283_, v_userName_2284_);
lean_dec(v_userName_2284_);
lean_dec_ref(v_lctx_2283_);
return v_res_2285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(lean_object* v_userName_2286_, lean_object* v_as_2287_, lean_object* v_i_2288_, lean_object* v_a_2289_){
_start:
{
lean_object* v___x_2290_; 
v___x_2290_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___redArg(v_userName_2286_, v_as_2287_, v_i_2288_);
return v___x_2290_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0___boxed(lean_object* v_userName_2291_, lean_object* v_as_2292_, lean_object* v_i_2293_, lean_object* v_a_2294_){
_start:
{
lean_object* v_res_2295_; 
v_res_2295_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__0(v_userName_2291_, v_as_2292_, v_i_2293_, v_a_2294_);
lean_dec_ref(v_as_2292_);
lean_dec(v_userName_2291_);
return v_res_2295_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(lean_object* v_userName_2296_, lean_object* v_as_2297_, lean_object* v_i_2298_, lean_object* v_a_2299_){
_start:
{
lean_object* v___x_2300_; 
v___x_2300_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___redArg(v_userName_2296_, v_as_2297_, v_i_2298_);
return v___x_2300_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2___boxed(lean_object* v_userName_2301_, lean_object* v_as_2302_, lean_object* v_i_2303_, lean_object* v_a_2304_){
_start:
{
lean_object* v_res_2305_; 
v_res_2305_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lean_PersistentArray_findSomeRevMAux___at___00Lean_PersistentArray_findSomeRevM_x3f___at___00Lean_LocalContext_findFromUserName_x3f_spec__0_spec__1_spec__2(v_userName_2301_, v_as_2302_, v_i_2303_, v_a_2304_);
lean_dec_ref(v_as_2302_);
lean_dec(v_userName_2301_);
return v_res_2305_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21(lean_object* v_lctx_2309_, lean_object* v_userName_2310_){
_start:
{
lean_object* v___x_2311_; 
v___x_2311_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2309_, v_userName_2310_);
if (lean_obj_tag(v___x_2311_) == 0)
{
lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; uint8_t v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; 
v___x_2312_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_2313_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__0));
v___x_2314_ = lean_unsigned_to_nat(414u);
v___x_2315_ = lean_unsigned_to_nat(17u);
v___x_2316_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__1));
v___x_2317_ = 1;
v___x_2318_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_userName_2310_, v___x_2317_);
v___x_2319_ = lean_string_append(v___x_2316_, v___x_2318_);
lean_dec_ref(v___x_2318_);
v___x_2320_ = ((lean_object*)(l_Lean_LocalContext_getFromUserName_x21___closed__2));
v___x_2321_ = lean_string_append(v___x_2319_, v___x_2320_);
v___x_2322_ = l_mkPanicMessageWithDecl(v___x_2312_, v___x_2313_, v___x_2314_, v___x_2315_, v___x_2321_);
lean_dec_ref(v___x_2321_);
v___x_2323_ = l_panic___at___00Lean_LocalDecl_setBinderInfo_spec__0(v___x_2322_);
return v___x_2323_;
}
else
{
lean_object* v_val_2324_; 
lean_dec(v_userName_2310_);
v_val_2324_ = lean_ctor_get(v___x_2311_, 0);
lean_inc(v_val_2324_);
lean_dec_ref_known(v___x_2311_, 1);
return v_val_2324_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getFromUserName_x21___boxed(lean_object* v_lctx_2325_, lean_object* v_userName_2326_){
_start:
{
lean_object* v_res_2327_; 
v_res_2327_ = l_Lean_LocalContext_getFromUserName_x21(v_lctx_2325_, v_userName_2326_);
lean_dec_ref(v_lctx_2325_);
return v_res_2327_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_usesUserName(lean_object* v_lctx_2328_, lean_object* v_userName_2329_){
_start:
{
lean_object* v___x_2330_; 
v___x_2330_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2328_, v_userName_2329_);
if (lean_obj_tag(v___x_2330_) == 0)
{
uint8_t v___x_2331_; 
v___x_2331_ = 0;
return v___x_2331_;
}
else
{
uint8_t v___x_2332_; 
lean_dec_ref_known(v___x_2330_, 1);
v___x_2332_ = 1;
return v___x_2332_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_usesUserName___boxed(lean_object* v_lctx_2333_, lean_object* v_userName_2334_){
_start:
{
uint8_t v_res_2335_; lean_object* v_r_2336_; 
v_res_2335_ = l_Lean_LocalContext_usesUserName(v_lctx_2333_, v_userName_2334_);
lean_dec(v_userName_2334_);
lean_dec_ref(v_lctx_2333_);
v_r_2336_ = lean_box(v_res_2335_);
return v_r_2336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(lean_object* v_lctx_2337_, lean_object* v_suggestion_2338_, lean_object* v_i_2339_){
_start:
{
lean_object* v_curr_2340_; uint8_t v___x_2341_; 
lean_inc(v_i_2339_);
lean_inc(v_suggestion_2338_);
v_curr_2340_ = lean_name_append_index_after(v_suggestion_2338_, v_i_2339_);
v___x_2341_ = l_Lean_LocalContext_usesUserName(v_lctx_2337_, v_curr_2340_);
if (v___x_2341_ == 0)
{
lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; 
lean_dec(v_suggestion_2338_);
v___x_2342_ = lean_unsigned_to_nat(1u);
v___x_2343_ = lean_nat_add(v_i_2339_, v___x_2342_);
lean_dec(v_i_2339_);
v___x_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2344_, 0, v_curr_2340_);
lean_ctor_set(v___x_2344_, 1, v___x_2343_);
return v___x_2344_;
}
else
{
lean_object* v___x_2345_; lean_object* v___x_2346_; 
lean_dec(v_curr_2340_);
v___x_2345_ = lean_unsigned_to_nat(1u);
v___x_2346_ = lean_nat_add(v_i_2339_, v___x_2345_);
lean_dec(v_i_2339_);
v_i_2339_ = v___x_2346_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux___boxed(lean_object* v_lctx_2348_, lean_object* v_suggestion_2349_, lean_object* v_i_2350_){
_start:
{
lean_object* v_res_2351_; 
v_res_2351_ = l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(v_lctx_2348_, v_suggestion_2349_, v_i_2350_);
lean_dec_ref(v_lctx_2348_);
return v_res_2351_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName(lean_object* v_lctx_2352_, lean_object* v_suggestion_2353_){
_start:
{
lean_object* v_suggestion_2354_; uint8_t v___x_2355_; 
v_suggestion_2354_ = l_Lean_Name_eraseMacroScopes(v_suggestion_2353_);
v___x_2355_ = l_Lean_LocalContext_usesUserName(v_lctx_2352_, v_suggestion_2354_);
if (v___x_2355_ == 0)
{
return v_suggestion_2354_;
}
else
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v_fst_2358_; 
v___x_2356_ = lean_unsigned_to_nat(1u);
v___x_2357_ = l___private_Lean_LocalContext_0__Lean_LocalContext_getUnusedNameAux(v_lctx_2352_, v_suggestion_2354_, v___x_2356_);
v_fst_2358_ = lean_ctor_get(v___x_2357_, 0);
lean_inc(v_fst_2358_);
lean_dec_ref(v___x_2357_);
return v_fst_2358_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getUnusedName___boxed(lean_object* v_lctx_2359_, lean_object* v_suggestion_2360_){
_start:
{
lean_object* v_res_2361_; 
v_res_2361_ = l_Lean_LocalContext_getUnusedName(v_lctx_2359_, v_suggestion_2360_);
lean_dec(v_suggestion_2360_);
lean_dec_ref(v_lctx_2359_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl(lean_object* v_lctx_2362_){
_start:
{
lean_object* v_decls_2363_; lean_object* v_size_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; uint8_t v___x_2368_; 
v_decls_2363_ = lean_ctor_get(v_lctx_2362_, 1);
v_size_2364_ = lean_ctor_get(v_decls_2363_, 2);
v___x_2365_ = lean_box(0);
v___x_2366_ = lean_unsigned_to_nat(1u);
v___x_2367_ = lean_nat_sub(v_size_2364_, v___x_2366_);
v___x_2368_ = lean_nat_dec_lt(v___x_2367_, v_size_2364_);
if (v___x_2368_ == 0)
{
lean_object* v___x_2369_; 
lean_dec(v___x_2367_);
v___x_2369_ = l_outOfBounds___redArg(v___x_2365_);
return v___x_2369_;
}
else
{
lean_object* v___x_2370_; 
v___x_2370_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2365_, v_decls_2363_, v___x_2367_);
lean_dec(v___x_2367_);
return v___x_2370_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_lastDecl___boxed(lean_object* v_lctx_2371_){
_start:
{
lean_object* v_res_2372_; 
v_res_2372_ = l_Lean_LocalContext_lastDecl(v_lctx_2371_);
lean_dec_ref(v_lctx_2371_);
return v_res_2372_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName(lean_object* v_lctx_2373_, lean_object* v_fvarId_2374_, lean_object* v_userName_2375_){
_start:
{
lean_object* v_fvarIdToDecl_2376_; lean_object* v_decls_2377_; lean_object* v_auxDeclToFullName_2378_; lean_object* v_decl_2379_; lean_object* v___x_2381_; uint8_t v_isShared_2382_; uint8_t v_isSharedCheck_2397_; 
v_fvarIdToDecl_2376_ = lean_ctor_get(v_lctx_2373_, 0);
lean_inc_ref(v_fvarIdToDecl_2376_);
v_decls_2377_ = lean_ctor_get(v_lctx_2373_, 1);
lean_inc_ref(v_decls_2377_);
v_auxDeclToFullName_2378_ = lean_ctor_get(v_lctx_2373_, 2);
lean_inc(v_auxDeclToFullName_2378_);
v_decl_2379_ = l_Lean_LocalContext_get_x21(v_lctx_2373_, v_fvarId_2374_);
v_isSharedCheck_2397_ = !lean_is_exclusive(v_lctx_2373_);
if (v_isSharedCheck_2397_ == 0)
{
lean_object* v_unused_2398_; lean_object* v_unused_2399_; lean_object* v_unused_2400_; 
v_unused_2398_ = lean_ctor_get(v_lctx_2373_, 2);
lean_dec(v_unused_2398_);
v_unused_2399_ = lean_ctor_get(v_lctx_2373_, 1);
lean_dec(v_unused_2399_);
v_unused_2400_ = lean_ctor_get(v_lctx_2373_, 0);
lean_dec(v_unused_2400_);
v___x_2381_ = v_lctx_2373_;
v_isShared_2382_ = v_isSharedCheck_2397_;
goto v_resetjp_2380_;
}
else
{
lean_dec(v_lctx_2373_);
v___x_2381_ = lean_box(0);
v_isShared_2382_ = v_isSharedCheck_2397_;
goto v_resetjp_2380_;
}
v_resetjp_2380_:
{
lean_object* v_decl_2383_; lean_object* v___y_2385_; lean_object* v___y_2386_; lean_object* v___y_2393_; lean_object* v_fvarId_2396_; 
v_decl_2383_ = l_Lean_LocalDecl_setUserName(v_decl_2379_, v_userName_2375_);
v_fvarId_2396_ = lean_ctor_get(v_decl_2383_, 1);
lean_inc(v_fvarId_2396_);
v___y_2393_ = v_fvarId_2396_;
goto v___jp_2392_;
v___jp_2384_:
{
lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2390_; 
v___x_2387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2387_, 0, v_decl_2383_);
v___x_2388_ = l_Lean_PersistentArray_set___redArg(v_decls_2377_, v___y_2386_, v___x_2387_);
lean_dec(v___y_2386_);
if (v_isShared_2382_ == 0)
{
lean_ctor_set(v___x_2381_, 1, v___x_2388_);
lean_ctor_set(v___x_2381_, 0, v___y_2385_);
v___x_2390_ = v___x_2381_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2391_; 
v_reuseFailAlloc_2391_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2391_, 0, v___y_2385_);
lean_ctor_set(v_reuseFailAlloc_2391_, 1, v___x_2388_);
lean_ctor_set(v_reuseFailAlloc_2391_, 2, v_auxDeclToFullName_2378_);
v___x_2390_ = v_reuseFailAlloc_2391_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
return v___x_2390_;
}
}
v___jp_2392_:
{
lean_object* v___x_2394_; lean_object* v_index_2395_; 
lean_inc_ref(v_decl_2383_);
v___x_2394_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2376_, v___y_2393_, v_decl_2383_);
v_index_2395_ = lean_ctor_get(v_decl_2383_, 0);
lean_inc(v_index_2395_);
v___y_2385_ = v___x_2394_;
v___y_2386_ = v_index_2395_;
goto v___jp_2384_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setUserName___boxed(lean_object* v_lctx_2401_, lean_object* v_fvarId_2402_, lean_object* v_userName_2403_){
_start:
{
lean_object* v_res_2404_; 
v_res_2404_ = l_Lean_LocalContext_setUserName(v_lctx_2401_, v_fvarId_2402_, v_userName_2403_);
lean_dec(v_fvarId_2402_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName(lean_object* v_lctx_2405_, lean_object* v_fromName_2406_, lean_object* v_toName_2407_){
_start:
{
lean_object* v_fvarIdToDecl_2408_; lean_object* v_decls_2409_; lean_object* v_auxDeclToFullName_2410_; lean_object* v___x_2411_; 
v_fvarIdToDecl_2408_ = lean_ctor_get(v_lctx_2405_, 0);
v_decls_2409_ = lean_ctor_get(v_lctx_2405_, 1);
v_auxDeclToFullName_2410_ = lean_ctor_get(v_lctx_2405_, 2);
v___x_2411_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_2405_, v_fromName_2406_);
if (lean_obj_tag(v___x_2411_) == 0)
{
lean_dec(v_toName_2407_);
return v_lctx_2405_;
}
else
{
lean_object* v___x_2413_; uint8_t v_isShared_2414_; uint8_t v_isSharedCheck_2436_; 
lean_inc(v_auxDeclToFullName_2410_);
lean_inc_ref(v_decls_2409_);
lean_inc_ref(v_fvarIdToDecl_2408_);
v_isSharedCheck_2436_ = !lean_is_exclusive(v_lctx_2405_);
if (v_isSharedCheck_2436_ == 0)
{
lean_object* v_unused_2437_; lean_object* v_unused_2438_; lean_object* v_unused_2439_; 
v_unused_2437_ = lean_ctor_get(v_lctx_2405_, 2);
lean_dec(v_unused_2437_);
v_unused_2438_ = lean_ctor_get(v_lctx_2405_, 1);
lean_dec(v_unused_2438_);
v_unused_2439_ = lean_ctor_get(v_lctx_2405_, 0);
lean_dec(v_unused_2439_);
v___x_2413_ = v_lctx_2405_;
v_isShared_2414_ = v_isSharedCheck_2436_;
goto v_resetjp_2412_;
}
else
{
lean_dec(v_lctx_2405_);
v___x_2413_ = lean_box(0);
v_isShared_2414_ = v_isSharedCheck_2436_;
goto v_resetjp_2412_;
}
v_resetjp_2412_:
{
lean_object* v_val_2415_; lean_object* v___x_2417_; uint8_t v_isShared_2418_; uint8_t v_isSharedCheck_2435_; 
v_val_2415_ = lean_ctor_get(v___x_2411_, 0);
v_isSharedCheck_2435_ = !lean_is_exclusive(v___x_2411_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2417_ = v___x_2411_;
v_isShared_2418_ = v_isSharedCheck_2435_;
goto v_resetjp_2416_;
}
else
{
lean_inc(v_val_2415_);
lean_dec(v___x_2411_);
v___x_2417_ = lean_box(0);
v_isShared_2418_ = v_isSharedCheck_2435_;
goto v_resetjp_2416_;
}
v_resetjp_2416_:
{
lean_object* v_decl_2419_; lean_object* v___y_2421_; lean_object* v___y_2422_; lean_object* v___y_2431_; lean_object* v_fvarId_2434_; 
v_decl_2419_ = l_Lean_LocalDecl_setUserName(v_val_2415_, v_toName_2407_);
v_fvarId_2434_ = lean_ctor_get(v_decl_2419_, 1);
lean_inc(v_fvarId_2434_);
v___y_2431_ = v_fvarId_2434_;
goto v___jp_2430_;
v___jp_2420_:
{
lean_object* v___x_2424_; 
if (v_isShared_2418_ == 0)
{
lean_ctor_set(v___x_2417_, 0, v_decl_2419_);
v___x_2424_ = v___x_2417_;
goto v_reusejp_2423_;
}
else
{
lean_object* v_reuseFailAlloc_2429_; 
v_reuseFailAlloc_2429_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2429_, 0, v_decl_2419_);
v___x_2424_ = v_reuseFailAlloc_2429_;
goto v_reusejp_2423_;
}
v_reusejp_2423_:
{
lean_object* v___x_2425_; lean_object* v___x_2427_; 
v___x_2425_ = l_Lean_PersistentArray_set___redArg(v_decls_2409_, v___y_2422_, v___x_2424_);
lean_dec(v___y_2422_);
if (v_isShared_2414_ == 0)
{
lean_ctor_set(v___x_2413_, 1, v___x_2425_);
lean_ctor_set(v___x_2413_, 0, v___y_2421_);
v___x_2427_ = v___x_2413_;
goto v_reusejp_2426_;
}
else
{
lean_object* v_reuseFailAlloc_2428_; 
v_reuseFailAlloc_2428_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2428_, 0, v___y_2421_);
lean_ctor_set(v_reuseFailAlloc_2428_, 1, v___x_2425_);
lean_ctor_set(v_reuseFailAlloc_2428_, 2, v_auxDeclToFullName_2410_);
v___x_2427_ = v_reuseFailAlloc_2428_;
goto v_reusejp_2426_;
}
v_reusejp_2426_:
{
return v___x_2427_;
}
}
}
v___jp_2430_:
{
lean_object* v___x_2432_; lean_object* v_index_2433_; 
lean_inc_ref(v_decl_2419_);
v___x_2432_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2408_, v___y_2431_, v_decl_2419_);
v_index_2433_ = lean_ctor_get(v_decl_2419_, 0);
lean_inc(v_index_2433_);
v___y_2421_ = v___x_2432_;
v___y_2422_ = v_index_2433_;
goto v___jp_2420_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_renameUserName___boxed(lean_object* v_lctx_2440_, lean_object* v_fromName_2441_, lean_object* v_toName_2442_){
_start:
{
lean_object* v_res_2443_; 
v_res_2443_ = l_Lean_LocalContext_renameUserName(v_lctx_2440_, v_fromName_2441_, v_toName_2442_);
lean_dec(v_fromName_2441_);
return v_res_2443_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl(lean_object* v_lctx_2446_, lean_object* v_fvarId_2447_, lean_object* v_f_2448_){
_start:
{
lean_object* v_fvarIdToDecl_2449_; lean_object* v_decls_2450_; lean_object* v_auxDeclToFullName_2451_; lean_object* v___x_2452_; 
v_fvarIdToDecl_2449_ = lean_ctor_get(v_lctx_2446_, 0);
v_decls_2450_ = lean_ctor_get(v_lctx_2446_, 1);
v_auxDeclToFullName_2451_ = lean_ctor_get(v_lctx_2446_, 2);
v___x_2452_ = lean_local_ctx_find(v_lctx_2446_, v_fvarId_2447_);
if (lean_obj_tag(v___x_2452_) == 0)
{
lean_dec_ref(v_f_2448_);
return v_lctx_2446_;
}
else
{
lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2479_; 
lean_inc(v_auxDeclToFullName_2451_);
lean_inc_ref(v_decls_2450_);
lean_inc_ref(v_fvarIdToDecl_2449_);
v_isSharedCheck_2479_ = !lean_is_exclusive(v_lctx_2446_);
if (v_isSharedCheck_2479_ == 0)
{
lean_object* v_unused_2480_; lean_object* v_unused_2481_; lean_object* v_unused_2482_; 
v_unused_2480_ = lean_ctor_get(v_lctx_2446_, 2);
lean_dec(v_unused_2480_);
v_unused_2481_ = lean_ctor_get(v_lctx_2446_, 1);
lean_dec(v_unused_2481_);
v_unused_2482_ = lean_ctor_get(v_lctx_2446_, 0);
lean_dec(v_unused_2482_);
v___x_2454_ = v_lctx_2446_;
v_isShared_2455_ = v_isSharedCheck_2479_;
goto v_resetjp_2453_;
}
else
{
lean_dec(v_lctx_2446_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2479_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
lean_object* v_val_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2478_; 
v_val_2456_ = lean_ctor_get(v___x_2452_, 0);
v_isSharedCheck_2478_ = !lean_is_exclusive(v___x_2452_);
if (v_isSharedCheck_2478_ == 0)
{
v___x_2458_ = v___x_2452_;
v_isShared_2459_ = v_isSharedCheck_2478_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_val_2456_);
lean_dec(v___x_2452_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2478_;
goto v_resetjp_2457_;
}
v_resetjp_2457_:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v_decl_2462_; lean_object* v___y_2464_; lean_object* v___y_2465_; lean_object* v___y_2474_; lean_object* v_fvarId_2477_; 
v___x_2460_ = ((lean_object*)(l_Lean_LocalContext_modifyLocalDecl___closed__0));
v___x_2461_ = ((lean_object*)(l_Lean_LocalContext_modifyLocalDecl___closed__1));
v_decl_2462_ = lean_apply_1(v_f_2448_, v_val_2456_);
v_fvarId_2477_ = lean_ctor_get(v_decl_2462_, 1);
lean_inc(v_fvarId_2477_);
v___y_2474_ = v_fvarId_2477_;
goto v___jp_2473_;
v___jp_2463_:
{
lean_object* v___x_2467_; 
if (v_isShared_2459_ == 0)
{
lean_ctor_set(v___x_2458_, 0, v_decl_2462_);
v___x_2467_ = v___x_2458_;
goto v_reusejp_2466_;
}
else
{
lean_object* v_reuseFailAlloc_2472_; 
v_reuseFailAlloc_2472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2472_, 0, v_decl_2462_);
v___x_2467_ = v_reuseFailAlloc_2472_;
goto v_reusejp_2466_;
}
v_reusejp_2466_:
{
lean_object* v___x_2468_; lean_object* v___x_2470_; 
v___x_2468_ = l_Lean_PersistentArray_set___redArg(v_decls_2450_, v___y_2465_, v___x_2467_);
lean_dec(v___y_2465_);
if (v_isShared_2455_ == 0)
{
lean_ctor_set(v___x_2454_, 1, v___x_2468_);
lean_ctor_set(v___x_2454_, 0, v___y_2464_);
v___x_2470_ = v___x_2454_;
goto v_reusejp_2469_;
}
else
{
lean_object* v_reuseFailAlloc_2471_; 
v_reuseFailAlloc_2471_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2471_, 0, v___y_2464_);
lean_ctor_set(v_reuseFailAlloc_2471_, 1, v___x_2468_);
lean_ctor_set(v_reuseFailAlloc_2471_, 2, v_auxDeclToFullName_2451_);
v___x_2470_ = v_reuseFailAlloc_2471_;
goto v_reusejp_2469_;
}
v_reusejp_2469_:
{
return v___x_2470_;
}
}
}
v___jp_2473_:
{
lean_object* v___x_2475_; lean_object* v_index_2476_; 
lean_inc_ref(v_decl_2462_);
v___x_2475_ = l_Lean_PersistentHashMap_insert___redArg(v___x_2460_, v___x_2461_, v_fvarIdToDecl_2449_, v___y_2474_, v_decl_2462_);
v_index_2476_ = lean_ctor_get(v_decl_2462_, 0);
lean_inc(v_index_2476_);
v___y_2464_ = v___x_2475_;
v___y_2465_ = v_index_2476_;
goto v___jp_2463_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecl___boxed(lean_object* v_lctx_2483_, lean_object* v_fvarId_2484_, lean_object* v_f_2485_){
_start:
{
lean_object* v_res_2486_; 
v_res_2486_ = l_Lean_LocalContext_modifyLocalDecl(v_lctx_2483_, v_fvarId_2484_, v_f_2485_);
lean_dec(v_fvarId_2484_);
return v_res_2486_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(lean_object* v_f_2487_, lean_object* v_as_2488_, size_t v_i_2489_, size_t v_stop_2490_, lean_object* v_b_2491_){
_start:
{
lean_object* v___y_2493_; uint8_t v___x_2497_; 
v___x_2497_ = lean_usize_dec_eq(v_i_2489_, v_stop_2490_);
if (v___x_2497_ == 0)
{
lean_object* v___x_2498_; 
v___x_2498_ = lean_array_uget(v_as_2488_, v_i_2489_);
if (lean_obj_tag(v___x_2498_) == 0)
{
v___y_2493_ = v_b_2491_;
goto v___jp_2492_;
}
else
{
lean_object* v_val_2499_; lean_object* v___x_2501_; uint8_t v_isShared_2502_; uint8_t v_isSharedCheck_2526_; 
v_val_2499_ = lean_ctor_get(v___x_2498_, 0);
v_isSharedCheck_2526_ = !lean_is_exclusive(v___x_2498_);
if (v_isSharedCheck_2526_ == 0)
{
v___x_2501_ = v___x_2498_;
v_isShared_2502_ = v_isSharedCheck_2526_;
goto v_resetjp_2500_;
}
else
{
lean_inc(v_val_2499_);
lean_dec(v___x_2498_);
v___x_2501_ = lean_box(0);
v_isShared_2502_ = v_isSharedCheck_2526_;
goto v_resetjp_2500_;
}
v_resetjp_2500_:
{
lean_object* v_fvarIdToDecl_2503_; lean_object* v_decls_2504_; lean_object* v_auxDeclToFullName_2505_; lean_object* v___x_2507_; uint8_t v_isShared_2508_; uint8_t v_isSharedCheck_2525_; 
v_fvarIdToDecl_2503_ = lean_ctor_get(v_b_2491_, 0);
v_decls_2504_ = lean_ctor_get(v_b_2491_, 1);
v_auxDeclToFullName_2505_ = lean_ctor_get(v_b_2491_, 2);
v_isSharedCheck_2525_ = !lean_is_exclusive(v_b_2491_);
if (v_isSharedCheck_2525_ == 0)
{
v___x_2507_ = v_b_2491_;
v_isShared_2508_ = v_isSharedCheck_2525_;
goto v_resetjp_2506_;
}
else
{
lean_inc(v_auxDeclToFullName_2505_);
lean_inc(v_decls_2504_);
lean_inc(v_fvarIdToDecl_2503_);
lean_dec(v_b_2491_);
v___x_2507_ = lean_box(0);
v_isShared_2508_ = v_isSharedCheck_2525_;
goto v_resetjp_2506_;
}
v_resetjp_2506_:
{
lean_object* v_decl_2509_; lean_object* v___y_2511_; lean_object* v___y_2512_; lean_object* v___y_2521_; lean_object* v_fvarId_2524_; 
lean_inc_ref(v_f_2487_);
v_decl_2509_ = lean_apply_1(v_f_2487_, v_val_2499_);
v_fvarId_2524_ = lean_ctor_get(v_decl_2509_, 1);
lean_inc(v_fvarId_2524_);
v___y_2521_ = v_fvarId_2524_;
goto v___jp_2520_;
v___jp_2510_:
{
lean_object* v___x_2514_; 
if (v_isShared_2502_ == 0)
{
lean_ctor_set(v___x_2501_, 0, v_decl_2509_);
v___x_2514_ = v___x_2501_;
goto v_reusejp_2513_;
}
else
{
lean_object* v_reuseFailAlloc_2519_; 
v_reuseFailAlloc_2519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2519_, 0, v_decl_2509_);
v___x_2514_ = v_reuseFailAlloc_2519_;
goto v_reusejp_2513_;
}
v_reusejp_2513_:
{
lean_object* v___x_2515_; lean_object* v___x_2517_; 
v___x_2515_ = l_Lean_PersistentArray_set___redArg(v_decls_2504_, v___y_2512_, v___x_2514_);
lean_dec(v___y_2512_);
if (v_isShared_2508_ == 0)
{
lean_ctor_set(v___x_2507_, 1, v___x_2515_);
lean_ctor_set(v___x_2507_, 0, v___y_2511_);
v___x_2517_ = v___x_2507_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2518_; 
v_reuseFailAlloc_2518_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2518_, 0, v___y_2511_);
lean_ctor_set(v_reuseFailAlloc_2518_, 1, v___x_2515_);
lean_ctor_set(v_reuseFailAlloc_2518_, 2, v_auxDeclToFullName_2505_);
v___x_2517_ = v_reuseFailAlloc_2518_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
v___y_2493_ = v___x_2517_;
goto v___jp_2492_;
}
}
}
v___jp_2520_:
{
lean_object* v___x_2522_; lean_object* v_index_2523_; 
lean_inc_ref(v_decl_2509_);
v___x_2522_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2503_, v___y_2521_, v_decl_2509_);
v_index_2523_ = lean_ctor_get(v_decl_2509_, 0);
lean_inc(v_index_2523_);
v___y_2511_ = v___x_2522_;
v___y_2512_ = v_index_2523_;
goto v___jp_2510_;
}
}
}
}
}
else
{
lean_dec_ref(v_f_2487_);
return v_b_2491_;
}
v___jp_2492_:
{
size_t v___x_2494_; size_t v___x_2495_; 
v___x_2494_ = ((size_t)1ULL);
v___x_2495_ = lean_usize_add(v_i_2489_, v___x_2494_);
v_i_2489_ = v___x_2495_;
v_b_2491_ = v___y_2493_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1___boxed(lean_object* v_f_2527_, lean_object* v_as_2528_, lean_object* v_i_2529_, lean_object* v_stop_2530_, lean_object* v_b_2531_){
_start:
{
size_t v_i_boxed_2532_; size_t v_stop_boxed_2533_; lean_object* v_res_2534_; 
v_i_boxed_2532_ = lean_unbox_usize(v_i_2529_);
lean_dec(v_i_2529_);
v_stop_boxed_2533_ = lean_unbox_usize(v_stop_2530_);
lean_dec(v_stop_2530_);
v_res_2534_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2527_, v_as_2528_, v_i_boxed_2532_, v_stop_boxed_2533_, v_b_2531_);
lean_dec_ref(v_as_2528_);
return v_res_2534_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(lean_object* v_f_2535_, lean_object* v_x_2536_, lean_object* v_x_2537_){
_start:
{
if (lean_obj_tag(v_x_2536_) == 0)
{
lean_object* v_cs_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; uint8_t v___x_2541_; 
v_cs_2538_ = lean_ctor_get(v_x_2536_, 0);
v___x_2539_ = lean_unsigned_to_nat(0u);
v___x_2540_ = lean_array_get_size(v_cs_2538_);
v___x_2541_ = lean_nat_dec_lt(v___x_2539_, v___x_2540_);
if (v___x_2541_ == 0)
{
lean_dec_ref(v_f_2535_);
return v_x_2537_;
}
else
{
size_t v___x_2542_; size_t v___x_2543_; lean_object* v___x_2544_; 
v___x_2542_ = ((size_t)0ULL);
v___x_2543_ = lean_usize_of_nat(v___x_2540_);
v___x_2544_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2535_, v_cs_2538_, v___x_2542_, v___x_2543_, v_x_2537_);
return v___x_2544_;
}
}
else
{
lean_object* v_vs_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; uint8_t v___x_2548_; 
v_vs_2545_ = lean_ctor_get(v_x_2536_, 0);
v___x_2546_ = lean_unsigned_to_nat(0u);
v___x_2547_ = lean_array_get_size(v_vs_2545_);
v___x_2548_ = lean_nat_dec_lt(v___x_2546_, v___x_2547_);
if (v___x_2548_ == 0)
{
lean_dec_ref(v_f_2535_);
return v_x_2537_;
}
else
{
size_t v___x_2549_; size_t v___x_2550_; lean_object* v___x_2551_; 
v___x_2549_ = ((size_t)0ULL);
v___x_2550_ = lean_usize_of_nat(v___x_2547_);
v___x_2551_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2535_, v_vs_2545_, v___x_2549_, v___x_2550_, v_x_2537_);
return v___x_2551_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(lean_object* v_f_2552_, lean_object* v_as_2553_, size_t v_i_2554_, size_t v_stop_2555_, lean_object* v_b_2556_){
_start:
{
uint8_t v___x_2557_; 
v___x_2557_ = lean_usize_dec_eq(v_i_2554_, v_stop_2555_);
if (v___x_2557_ == 0)
{
lean_object* v___x_2558_; lean_object* v___x_2559_; size_t v___x_2560_; size_t v___x_2561_; 
v___x_2558_ = lean_array_uget_borrowed(v_as_2553_, v_i_2554_);
lean_inc_ref(v_f_2552_);
v___x_2559_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2552_, v___x_2558_, v_b_2556_);
v___x_2560_ = ((size_t)1ULL);
v___x_2561_ = lean_usize_add(v_i_2554_, v___x_2560_);
v_i_2554_ = v___x_2561_;
v_b_2556_ = v___x_2559_;
goto _start;
}
else
{
lean_dec_ref(v_f_2552_);
return v_b_2556_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1___boxed(lean_object* v_f_2563_, lean_object* v_as_2564_, lean_object* v_i_2565_, lean_object* v_stop_2566_, lean_object* v_b_2567_){
_start:
{
size_t v_i_boxed_2568_; size_t v_stop_boxed_2569_; lean_object* v_res_2570_; 
v_i_boxed_2568_ = lean_unbox_usize(v_i_2565_);
lean_dec(v_i_2565_);
v_stop_boxed_2569_ = lean_unbox_usize(v_stop_2566_);
lean_dec(v_stop_2566_);
v_res_2570_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2563_, v_as_2564_, v_i_boxed_2568_, v_stop_boxed_2569_, v_b_2567_);
lean_dec_ref(v_as_2564_);
return v_res_2570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2___boxed(lean_object* v_f_2571_, lean_object* v_x_2572_, lean_object* v_x_2573_){
_start:
{
lean_object* v_res_2574_; 
v_res_2574_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2571_, v_x_2572_, v_x_2573_);
lean_dec_ref(v_x_2572_);
return v_res_2574_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(lean_object* v_f_2575_, lean_object* v_x_2576_, size_t v_x_2577_, size_t v_x_2578_, lean_object* v_x_2579_){
_start:
{
if (lean_obj_tag(v_x_2576_) == 0)
{
lean_object* v_cs_2580_; lean_object* v___x_2581_; size_t v___x_2582_; lean_object* v_j_2583_; lean_object* v___x_2584_; size_t v___x_2585_; size_t v___x_2586_; size_t v___x_2587_; size_t v___x_2588_; size_t v___x_2589_; size_t v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; uint8_t v___x_2595_; 
v_cs_2580_ = lean_ctor_get(v_x_2576_, 0);
v___x_2581_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_2582_ = lean_usize_shift_right(v_x_2577_, v_x_2578_);
v_j_2583_ = lean_usize_to_nat(v___x_2582_);
v___x_2584_ = lean_array_get_borrowed(v___x_2581_, v_cs_2580_, v_j_2583_);
v___x_2585_ = ((size_t)1ULL);
v___x_2586_ = lean_usize_shift_left(v___x_2585_, v_x_2578_);
v___x_2587_ = lean_usize_sub(v___x_2586_, v___x_2585_);
v___x_2588_ = lean_usize_land(v_x_2577_, v___x_2587_);
v___x_2589_ = ((size_t)5ULL);
v___x_2590_ = lean_usize_sub(v_x_2578_, v___x_2589_);
lean_inc_ref(v_f_2575_);
v___x_2591_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2575_, v___x_2584_, v___x_2588_, v___x_2590_, v_x_2579_);
v___x_2592_ = lean_unsigned_to_nat(1u);
v___x_2593_ = lean_nat_add(v_j_2583_, v___x_2592_);
lean_dec(v_j_2583_);
v___x_2594_ = lean_array_get_size(v_cs_2580_);
v___x_2595_ = lean_nat_dec_lt(v___x_2593_, v___x_2594_);
if (v___x_2595_ == 0)
{
lean_dec(v___x_2593_);
lean_dec_ref(v_f_2575_);
return v___x_2591_;
}
else
{
size_t v___x_2596_; size_t v___x_2597_; lean_object* v___x_2598_; 
v___x_2596_ = lean_usize_of_nat(v___x_2593_);
lean_dec(v___x_2593_);
v___x_2597_ = lean_usize_of_nat(v___x_2594_);
v___x_2598_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0_spec__1(v_f_2575_, v_cs_2580_, v___x_2596_, v___x_2597_, v___x_2591_);
return v___x_2598_;
}
}
else
{
lean_object* v_vs_2599_; lean_object* v___x_2600_; lean_object* v___x_2601_; uint8_t v___x_2602_; 
v_vs_2599_ = lean_ctor_get(v_x_2576_, 0);
v___x_2600_ = lean_usize_to_nat(v_x_2577_);
v___x_2601_ = lean_array_get_size(v_vs_2599_);
v___x_2602_ = lean_nat_dec_lt(v___x_2600_, v___x_2601_);
if (v___x_2602_ == 0)
{
lean_dec(v___x_2600_);
lean_dec_ref(v_f_2575_);
return v_x_2579_;
}
else
{
size_t v___x_2603_; size_t v___x_2604_; lean_object* v___x_2605_; 
v___x_2603_ = lean_usize_of_nat(v___x_2600_);
lean_dec(v___x_2600_);
v___x_2604_ = lean_usize_of_nat(v___x_2601_);
v___x_2605_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2575_, v_vs_2599_, v___x_2603_, v___x_2604_, v_x_2579_);
return v___x_2605_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0___boxed(lean_object* v_f_2606_, lean_object* v_x_2607_, lean_object* v_x_2608_, lean_object* v_x_2609_, lean_object* v_x_2610_){
_start:
{
size_t v_x_1489__boxed_2611_; size_t v_x_1490__boxed_2612_; lean_object* v_res_2613_; 
v_x_1489__boxed_2611_ = lean_unbox_usize(v_x_2608_);
lean_dec(v_x_2608_);
v_x_1490__boxed_2612_ = lean_unbox_usize(v_x_2609_);
lean_dec(v_x_2609_);
v_res_2613_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2606_, v_x_2607_, v_x_1489__boxed_2611_, v_x_1490__boxed_2612_, v_x_2610_);
lean_dec_ref(v_x_2607_);
return v_res_2613_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(lean_object* v_f_2614_, lean_object* v_t_2615_, lean_object* v_init_2616_, lean_object* v_start_2617_){
_start:
{
lean_object* v___x_2618_; uint8_t v___x_2619_; 
v___x_2618_ = lean_unsigned_to_nat(0u);
v___x_2619_ = lean_nat_dec_eq(v_start_2617_, v___x_2618_);
if (v___x_2619_ == 0)
{
lean_object* v_root_2620_; lean_object* v_tail_2621_; size_t v_shift_2622_; lean_object* v_tailOff_2623_; uint8_t v___x_2624_; 
v_root_2620_ = lean_ctor_get(v_t_2615_, 0);
v_tail_2621_ = lean_ctor_get(v_t_2615_, 1);
v_shift_2622_ = lean_ctor_get_usize(v_t_2615_, 4);
v_tailOff_2623_ = lean_ctor_get(v_t_2615_, 3);
v___x_2624_ = lean_nat_dec_le(v_tailOff_2623_, v_start_2617_);
if (v___x_2624_ == 0)
{
size_t v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; uint8_t v___x_2628_; 
v___x_2625_ = lean_usize_of_nat(v_start_2617_);
lean_inc_ref(v_f_2614_);
v___x_2626_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__0(v_f_2614_, v_root_2620_, v___x_2625_, v_shift_2622_, v_init_2616_);
v___x_2627_ = lean_array_get_size(v_tail_2621_);
v___x_2628_ = lean_nat_dec_lt(v___x_2618_, v___x_2627_);
if (v___x_2628_ == 0)
{
lean_dec_ref(v_f_2614_);
return v___x_2626_;
}
else
{
size_t v___x_2629_; size_t v___x_2630_; lean_object* v___x_2631_; 
v___x_2629_ = ((size_t)0ULL);
v___x_2630_ = lean_usize_of_nat(v___x_2627_);
v___x_2631_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2614_, v_tail_2621_, v___x_2629_, v___x_2630_, v___x_2626_);
return v___x_2631_;
}
}
else
{
lean_object* v___x_2632_; lean_object* v___x_2633_; uint8_t v___x_2634_; 
v___x_2632_ = lean_nat_sub(v_start_2617_, v_tailOff_2623_);
v___x_2633_ = lean_array_get_size(v_tail_2621_);
v___x_2634_ = lean_nat_dec_lt(v___x_2632_, v___x_2633_);
if (v___x_2634_ == 0)
{
lean_dec(v___x_2632_);
lean_dec_ref(v_f_2614_);
return v_init_2616_;
}
else
{
size_t v___x_2635_; size_t v___x_2636_; lean_object* v___x_2637_; 
v___x_2635_ = lean_usize_of_nat(v___x_2632_);
lean_dec(v___x_2632_);
v___x_2636_ = lean_usize_of_nat(v___x_2633_);
v___x_2637_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2614_, v_tail_2621_, v___x_2635_, v___x_2636_, v_init_2616_);
return v___x_2637_;
}
}
}
else
{
lean_object* v_root_2638_; lean_object* v_tail_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; uint8_t v___x_2642_; 
v_root_2638_ = lean_ctor_get(v_t_2615_, 0);
v_tail_2639_ = lean_ctor_get(v_t_2615_, 1);
lean_inc_ref(v_f_2614_);
v___x_2640_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__2(v_f_2614_, v_root_2638_, v_init_2616_);
v___x_2641_ = lean_array_get_size(v_tail_2639_);
v___x_2642_ = lean_nat_dec_lt(v___x_2618_, v___x_2641_);
if (v___x_2642_ == 0)
{
lean_dec_ref(v_f_2614_);
return v___x_2640_;
}
else
{
size_t v___x_2643_; size_t v___x_2644_; lean_object* v___x_2645_; 
v___x_2643_ = ((size_t)0ULL);
v___x_2644_ = lean_usize_of_nat(v___x_2641_);
v___x_2645_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0_spec__1(v_f_2614_, v_tail_2639_, v___x_2643_, v___x_2644_, v___x_2640_);
return v___x_2645_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0___boxed(lean_object* v_f_2646_, lean_object* v_t_2647_, lean_object* v_init_2648_, lean_object* v_start_2649_){
_start:
{
lean_object* v_res_2650_; 
v_res_2650_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(v_f_2646_, v_t_2647_, v_init_2648_, v_start_2649_);
lean_dec(v_start_2649_);
lean_dec_ref(v_t_2647_);
return v_res_2650_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_modifyLocalDecls(lean_object* v_lctx_2651_, lean_object* v_f_2652_){
_start:
{
lean_object* v_decls_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; 
v_decls_2653_ = lean_ctor_get(v_lctx_2651_, 1);
lean_inc_ref(v_decls_2653_);
v___x_2654_ = lean_unsigned_to_nat(0u);
v___x_2655_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_modifyLocalDecls_spec__0(v_f_2652_, v_decls_2653_, v_lctx_2651_, v___x_2654_);
lean_dec_ref(v_decls_2653_);
return v___x_2655_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind(lean_object* v_lctx_2656_, lean_object* v_fvarId_2657_, uint8_t v_kind_2658_){
_start:
{
lean_object* v_fvarIdToDecl_2659_; lean_object* v_decls_2660_; lean_object* v_auxDeclToFullName_2661_; lean_object* v___x_2662_; 
v_fvarIdToDecl_2659_ = lean_ctor_get(v_lctx_2656_, 0);
v_decls_2660_ = lean_ctor_get(v_lctx_2656_, 1);
v_auxDeclToFullName_2661_ = lean_ctor_get(v_lctx_2656_, 2);
v___x_2662_ = lean_local_ctx_find(v_lctx_2656_, v_fvarId_2657_);
if (lean_obj_tag(v___x_2662_) == 0)
{
return v_lctx_2656_;
}
else
{
lean_object* v___x_2664_; uint8_t v_isShared_2665_; uint8_t v_isSharedCheck_2687_; 
lean_inc(v_auxDeclToFullName_2661_);
lean_inc_ref(v_decls_2660_);
lean_inc_ref(v_fvarIdToDecl_2659_);
v_isSharedCheck_2687_ = !lean_is_exclusive(v_lctx_2656_);
if (v_isSharedCheck_2687_ == 0)
{
lean_object* v_unused_2688_; lean_object* v_unused_2689_; lean_object* v_unused_2690_; 
v_unused_2688_ = lean_ctor_get(v_lctx_2656_, 2);
lean_dec(v_unused_2688_);
v_unused_2689_ = lean_ctor_get(v_lctx_2656_, 1);
lean_dec(v_unused_2689_);
v_unused_2690_ = lean_ctor_get(v_lctx_2656_, 0);
lean_dec(v_unused_2690_);
v___x_2664_ = v_lctx_2656_;
v_isShared_2665_ = v_isSharedCheck_2687_;
goto v_resetjp_2663_;
}
else
{
lean_dec(v_lctx_2656_);
v___x_2664_ = lean_box(0);
v_isShared_2665_ = v_isSharedCheck_2687_;
goto v_resetjp_2663_;
}
v_resetjp_2663_:
{
lean_object* v_val_2666_; lean_object* v___x_2668_; uint8_t v_isShared_2669_; uint8_t v_isSharedCheck_2686_; 
v_val_2666_ = lean_ctor_get(v___x_2662_, 0);
v_isSharedCheck_2686_ = !lean_is_exclusive(v___x_2662_);
if (v_isSharedCheck_2686_ == 0)
{
v___x_2668_ = v___x_2662_;
v_isShared_2669_ = v_isSharedCheck_2686_;
goto v_resetjp_2667_;
}
else
{
lean_inc(v_val_2666_);
lean_dec(v___x_2662_);
v___x_2668_ = lean_box(0);
v_isShared_2669_ = v_isSharedCheck_2686_;
goto v_resetjp_2667_;
}
v_resetjp_2667_:
{
lean_object* v_decl_2670_; lean_object* v___y_2672_; lean_object* v___y_2673_; lean_object* v___y_2682_; lean_object* v_fvarId_2685_; 
v_decl_2670_ = l_Lean_LocalDecl_setKind(v_val_2666_, v_kind_2658_);
v_fvarId_2685_ = lean_ctor_get(v_decl_2670_, 1);
lean_inc(v_fvarId_2685_);
v___y_2682_ = v_fvarId_2685_;
goto v___jp_2681_;
v___jp_2671_:
{
lean_object* v___x_2675_; 
if (v_isShared_2669_ == 0)
{
lean_ctor_set(v___x_2668_, 0, v_decl_2670_);
v___x_2675_ = v___x_2668_;
goto v_reusejp_2674_;
}
else
{
lean_object* v_reuseFailAlloc_2680_; 
v_reuseFailAlloc_2680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2680_, 0, v_decl_2670_);
v___x_2675_ = v_reuseFailAlloc_2680_;
goto v_reusejp_2674_;
}
v_reusejp_2674_:
{
lean_object* v___x_2676_; lean_object* v___x_2678_; 
v___x_2676_ = l_Lean_PersistentArray_set___redArg(v_decls_2660_, v___y_2673_, v___x_2675_);
lean_dec(v___y_2673_);
if (v_isShared_2665_ == 0)
{
lean_ctor_set(v___x_2664_, 1, v___x_2676_);
lean_ctor_set(v___x_2664_, 0, v___y_2672_);
v___x_2678_ = v___x_2664_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2679_; 
v_reuseFailAlloc_2679_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2679_, 0, v___y_2672_);
lean_ctor_set(v_reuseFailAlloc_2679_, 1, v___x_2676_);
lean_ctor_set(v_reuseFailAlloc_2679_, 2, v_auxDeclToFullName_2661_);
v___x_2678_ = v_reuseFailAlloc_2679_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
return v___x_2678_;
}
}
}
v___jp_2681_:
{
lean_object* v___x_2683_; lean_object* v_index_2684_; 
lean_inc_ref(v_decl_2670_);
v___x_2683_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2659_, v___y_2682_, v_decl_2670_);
v_index_2684_ = lean_ctor_get(v_decl_2670_, 0);
lean_inc(v_index_2684_);
v___y_2672_ = v___x_2683_;
v___y_2673_ = v_index_2684_;
goto v___jp_2671_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setKind___boxed(lean_object* v_lctx_2691_, lean_object* v_fvarId_2692_, lean_object* v_kind_2693_){
_start:
{
uint8_t v_kind_boxed_2694_; lean_object* v_res_2695_; 
v_kind_boxed_2694_ = lean_unbox(v_kind_2693_);
v_res_2695_ = l_Lean_LocalContext_setKind(v_lctx_2691_, v_fvarId_2692_, v_kind_boxed_2694_);
lean_dec(v_fvarId_2692_);
return v_res_2695_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo(lean_object* v_lctx_2696_, lean_object* v_fvarId_2697_, uint8_t v_bi_2698_){
_start:
{
lean_object* v_fvarIdToDecl_2699_; lean_object* v_decls_2700_; lean_object* v_auxDeclToFullName_2701_; lean_object* v___x_2702_; 
v_fvarIdToDecl_2699_ = lean_ctor_get(v_lctx_2696_, 0);
v_decls_2700_ = lean_ctor_get(v_lctx_2696_, 1);
v_auxDeclToFullName_2701_ = lean_ctor_get(v_lctx_2696_, 2);
v___x_2702_ = lean_local_ctx_find(v_lctx_2696_, v_fvarId_2697_);
if (lean_obj_tag(v___x_2702_) == 0)
{
return v_lctx_2696_;
}
else
{
lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2727_; 
lean_inc(v_auxDeclToFullName_2701_);
lean_inc_ref(v_decls_2700_);
lean_inc_ref(v_fvarIdToDecl_2699_);
v_isSharedCheck_2727_ = !lean_is_exclusive(v_lctx_2696_);
if (v_isSharedCheck_2727_ == 0)
{
lean_object* v_unused_2728_; lean_object* v_unused_2729_; lean_object* v_unused_2730_; 
v_unused_2728_ = lean_ctor_get(v_lctx_2696_, 2);
lean_dec(v_unused_2728_);
v_unused_2729_ = lean_ctor_get(v_lctx_2696_, 1);
lean_dec(v_unused_2729_);
v_unused_2730_ = lean_ctor_get(v_lctx_2696_, 0);
lean_dec(v_unused_2730_);
v___x_2704_ = v_lctx_2696_;
v_isShared_2705_ = v_isSharedCheck_2727_;
goto v_resetjp_2703_;
}
else
{
lean_dec(v_lctx_2696_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2727_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v_val_2706_; lean_object* v___x_2708_; uint8_t v_isShared_2709_; uint8_t v_isSharedCheck_2726_; 
v_val_2706_ = lean_ctor_get(v___x_2702_, 0);
v_isSharedCheck_2726_ = !lean_is_exclusive(v___x_2702_);
if (v_isSharedCheck_2726_ == 0)
{
v___x_2708_ = v___x_2702_;
v_isShared_2709_ = v_isSharedCheck_2726_;
goto v_resetjp_2707_;
}
else
{
lean_inc(v_val_2706_);
lean_dec(v___x_2702_);
v___x_2708_ = lean_box(0);
v_isShared_2709_ = v_isSharedCheck_2726_;
goto v_resetjp_2707_;
}
v_resetjp_2707_:
{
lean_object* v_decl_2710_; lean_object* v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2722_; lean_object* v_fvarId_2725_; 
v_decl_2710_ = l_Lean_LocalDecl_setBinderInfo(v_val_2706_, v_bi_2698_);
v_fvarId_2725_ = lean_ctor_get(v_decl_2710_, 1);
lean_inc(v_fvarId_2725_);
v___y_2722_ = v_fvarId_2725_;
goto v___jp_2721_;
v___jp_2711_:
{
lean_object* v___x_2715_; 
if (v_isShared_2709_ == 0)
{
lean_ctor_set(v___x_2708_, 0, v_decl_2710_);
v___x_2715_ = v___x_2708_;
goto v_reusejp_2714_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v_decl_2710_);
v___x_2715_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2714_;
}
v_reusejp_2714_:
{
lean_object* v___x_2716_; lean_object* v___x_2718_; 
v___x_2716_ = l_Lean_PersistentArray_set___redArg(v_decls_2700_, v___y_2713_, v___x_2715_);
lean_dec(v___y_2713_);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 1, v___x_2716_);
lean_ctor_set(v___x_2704_, 0, v___y_2712_);
v___x_2718_ = v___x_2704_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v___y_2712_);
lean_ctor_set(v_reuseFailAlloc_2719_, 1, v___x_2716_);
lean_ctor_set(v_reuseFailAlloc_2719_, 2, v_auxDeclToFullName_2701_);
v___x_2718_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
return v___x_2718_;
}
}
}
v___jp_2721_:
{
lean_object* v___x_2723_; lean_object* v_index_2724_; 
lean_inc_ref(v_decl_2710_);
v___x_2723_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2699_, v___y_2722_, v_decl_2710_);
v_index_2724_ = lean_ctor_get(v_decl_2710_, 0);
lean_inc(v_index_2724_);
v___y_2712_ = v___x_2723_;
v___y_2713_ = v_index_2724_;
goto v___jp_2711_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setBinderInfo___boxed(lean_object* v_lctx_2731_, lean_object* v_fvarId_2732_, lean_object* v_bi_2733_){
_start:
{
uint8_t v_bi_boxed_2734_; lean_object* v_res_2735_; 
v_bi_boxed_2734_ = lean_unbox(v_bi_2733_);
v_res_2735_ = l_Lean_LocalContext_setBinderInfo(v_lctx_2731_, v_fvarId_2732_, v_bi_boxed_2734_);
lean_dec(v_fvarId_2732_);
return v_res_2735_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType(lean_object* v_lctx_2736_, lean_object* v_fvarId_2737_, lean_object* v_type_2738_){
_start:
{
lean_object* v_fvarIdToDecl_2739_; lean_object* v_decls_2740_; lean_object* v_auxDeclToFullName_2741_; lean_object* v___x_2742_; 
v_fvarIdToDecl_2739_ = lean_ctor_get(v_lctx_2736_, 0);
v_decls_2740_ = lean_ctor_get(v_lctx_2736_, 1);
v_auxDeclToFullName_2741_ = lean_ctor_get(v_lctx_2736_, 2);
v___x_2742_ = lean_local_ctx_find(v_lctx_2736_, v_fvarId_2737_);
if (lean_obj_tag(v___x_2742_) == 0)
{
lean_dec_ref(v_type_2738_);
return v_lctx_2736_;
}
else
{
lean_object* v___x_2744_; uint8_t v_isShared_2745_; uint8_t v_isSharedCheck_2767_; 
lean_inc(v_auxDeclToFullName_2741_);
lean_inc_ref(v_decls_2740_);
lean_inc_ref(v_fvarIdToDecl_2739_);
v_isSharedCheck_2767_ = !lean_is_exclusive(v_lctx_2736_);
if (v_isSharedCheck_2767_ == 0)
{
lean_object* v_unused_2768_; lean_object* v_unused_2769_; lean_object* v_unused_2770_; 
v_unused_2768_ = lean_ctor_get(v_lctx_2736_, 2);
lean_dec(v_unused_2768_);
v_unused_2769_ = lean_ctor_get(v_lctx_2736_, 1);
lean_dec(v_unused_2769_);
v_unused_2770_ = lean_ctor_get(v_lctx_2736_, 0);
lean_dec(v_unused_2770_);
v___x_2744_ = v_lctx_2736_;
v_isShared_2745_ = v_isSharedCheck_2767_;
goto v_resetjp_2743_;
}
else
{
lean_dec(v_lctx_2736_);
v___x_2744_ = lean_box(0);
v_isShared_2745_ = v_isSharedCheck_2767_;
goto v_resetjp_2743_;
}
v_resetjp_2743_:
{
lean_object* v_val_2746_; lean_object* v___x_2748_; uint8_t v_isShared_2749_; uint8_t v_isSharedCheck_2766_; 
v_val_2746_ = lean_ctor_get(v___x_2742_, 0);
v_isSharedCheck_2766_ = !lean_is_exclusive(v___x_2742_);
if (v_isSharedCheck_2766_ == 0)
{
v___x_2748_ = v___x_2742_;
v_isShared_2749_ = v_isSharedCheck_2766_;
goto v_resetjp_2747_;
}
else
{
lean_inc(v_val_2746_);
lean_dec(v___x_2742_);
v___x_2748_ = lean_box(0);
v_isShared_2749_ = v_isSharedCheck_2766_;
goto v_resetjp_2747_;
}
v_resetjp_2747_:
{
lean_object* v_decl_2750_; lean_object* v___y_2752_; lean_object* v___y_2753_; lean_object* v___y_2762_; lean_object* v_fvarId_2765_; 
v_decl_2750_ = l_Lean_LocalDecl_setType(v_val_2746_, v_type_2738_);
v_fvarId_2765_ = lean_ctor_get(v_decl_2750_, 1);
lean_inc(v_fvarId_2765_);
v___y_2762_ = v_fvarId_2765_;
goto v___jp_2761_;
v___jp_2751_:
{
lean_object* v___x_2755_; 
if (v_isShared_2749_ == 0)
{
lean_ctor_set(v___x_2748_, 0, v_decl_2750_);
v___x_2755_ = v___x_2748_;
goto v_reusejp_2754_;
}
else
{
lean_object* v_reuseFailAlloc_2760_; 
v_reuseFailAlloc_2760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2760_, 0, v_decl_2750_);
v___x_2755_ = v_reuseFailAlloc_2760_;
goto v_reusejp_2754_;
}
v_reusejp_2754_:
{
lean_object* v___x_2756_; lean_object* v___x_2758_; 
v___x_2756_ = l_Lean_PersistentArray_set___redArg(v_decls_2740_, v___y_2753_, v___x_2755_);
lean_dec(v___y_2753_);
if (v_isShared_2745_ == 0)
{
lean_ctor_set(v___x_2744_, 1, v___x_2756_);
lean_ctor_set(v___x_2744_, 0, v___y_2752_);
v___x_2758_ = v___x_2744_;
goto v_reusejp_2757_;
}
else
{
lean_object* v_reuseFailAlloc_2759_; 
v_reuseFailAlloc_2759_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2759_, 0, v___y_2752_);
lean_ctor_set(v_reuseFailAlloc_2759_, 1, v___x_2756_);
lean_ctor_set(v_reuseFailAlloc_2759_, 2, v_auxDeclToFullName_2741_);
v___x_2758_ = v_reuseFailAlloc_2759_;
goto v_reusejp_2757_;
}
v_reusejp_2757_:
{
return v___x_2758_;
}
}
}
v___jp_2761_:
{
lean_object* v___x_2763_; lean_object* v_index_2764_; 
lean_inc_ref(v_decl_2750_);
v___x_2763_ = l_Lean_PersistentHashMap_insert___at___00Lean_LocalContext_mkLocalDecl_spec__0___redArg(v_fvarIdToDecl_2739_, v___y_2762_, v_decl_2750_);
v_index_2764_ = lean_ctor_get(v_decl_2750_, 0);
lean_inc(v_index_2764_);
v___y_2752_ = v___x_2763_;
v___y_2753_ = v_index_2764_;
goto v___jp_2751_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_setType___boxed(lean_object* v_lctx_2771_, lean_object* v_fvarId_2772_, lean_object* v_type_2773_){
_start:
{
lean_object* v_res_2774_; 
v_res_2774_ = l_Lean_LocalContext_setType(v_lctx_2771_, v_fvarId_2772_, v_type_2773_);
lean_dec(v_fvarId_2772_);
return v_res_2774_;
}
}
LEAN_EXPORT lean_object* lean_local_ctx_num_indices(lean_object* v_lctx_2775_){
_start:
{
lean_object* v_decls_2776_; lean_object* v_size_2777_; 
v_decls_2776_ = lean_ctor_get(v_lctx_2775_, 1);
v_size_2777_ = lean_ctor_get(v_decls_2776_, 2);
lean_inc(v_size_2777_);
return v_size_2777_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_numIndices___boxed(lean_object* v_lctx_2778_){
_start:
{
lean_object* v_res_2779_; 
v_res_2779_ = lean_local_ctx_num_indices(v_lctx_2778_);
lean_dec_ref(v_lctx_2778_);
return v_res_2779_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f(lean_object* v_lctx_2780_, lean_object* v_i_2781_){
_start:
{
lean_object* v_decls_2782_; lean_object* v_size_2783_; lean_object* v___x_2784_; uint8_t v___x_2785_; 
v_decls_2782_ = lean_ctor_get(v_lctx_2780_, 1);
v_size_2783_ = lean_ctor_get(v_decls_2782_, 2);
v___x_2784_ = lean_box(0);
v___x_2785_ = lean_nat_dec_lt(v_i_2781_, v_size_2783_);
if (v___x_2785_ == 0)
{
lean_object* v___x_2786_; 
v___x_2786_ = l_outOfBounds___redArg(v___x_2784_);
return v___x_2786_;
}
else
{
lean_object* v___x_2787_; 
v___x_2787_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2784_, v_decls_2782_, v_i_2781_);
return v___x_2787_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getAt_x3f___boxed(lean_object* v_lctx_2788_, lean_object* v_i_2789_){
_start:
{
lean_object* v_res_2790_; 
v_res_2790_ = l_Lean_LocalContext_getAt_x3f(v_lctx_2788_, v_i_2789_);
lean_dec(v_i_2789_);
lean_dec_ref(v_lctx_2788_);
return v_res_2790_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___lam__0(lean_object* v_toPure_2791_, lean_object* v_f_2792_, lean_object* v_b_2793_, lean_object* v_decl_2794_){
_start:
{
if (lean_obj_tag(v_decl_2794_) == 0)
{
lean_object* v___x_2795_; 
lean_dec(v_f_2792_);
v___x_2795_ = lean_apply_2(v_toPure_2791_, lean_box(0), v_b_2793_);
return v___x_2795_;
}
else
{
lean_object* v_val_2796_; lean_object* v___x_2797_; 
lean_dec(v_toPure_2791_);
v_val_2796_ = lean_ctor_get(v_decl_2794_, 0);
lean_inc(v_val_2796_);
lean_dec_ref_known(v_decl_2794_, 1);
v___x_2797_ = lean_apply_2(v_f_2792_, v_b_2793_, v_val_2796_);
return v___x_2797_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg(lean_object* v_inst_2798_, lean_object* v_lctx_2799_, lean_object* v_f_2800_, lean_object* v_init_2801_, lean_object* v_start_2802_){
_start:
{
lean_object* v_toApplicative_2803_; lean_object* v_decls_2804_; lean_object* v_toPure_2805_; lean_object* v___f_2806_; lean_object* v___x_2807_; 
v_toApplicative_2803_ = lean_ctor_get(v_inst_2798_, 0);
v_decls_2804_ = lean_ctor_get(v_lctx_2799_, 1);
lean_inc_ref(v_decls_2804_);
lean_dec_ref(v_lctx_2799_);
v_toPure_2805_ = lean_ctor_get(v_toApplicative_2803_, 1);
lean_inc(v_toPure_2805_);
v___f_2806_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2806_, 0, v_toPure_2805_);
lean_closure_set(v___f_2806_, 1, v_f_2800_);
v___x_2807_ = l_Lean_PersistentArray_foldlM___redArg(v_inst_2798_, v_decls_2804_, v___f_2806_, v_init_2801_, v_start_2802_);
return v___x_2807_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___redArg___boxed(lean_object* v_inst_2808_, lean_object* v_lctx_2809_, lean_object* v_f_2810_, lean_object* v_init_2811_, lean_object* v_start_2812_){
_start:
{
lean_object* v_res_2813_; 
v_res_2813_ = l_Lean_LocalContext_foldlM___redArg(v_inst_2808_, v_lctx_2809_, v_f_2810_, v_init_2811_, v_start_2812_);
lean_dec(v_start_2812_);
return v_res_2813_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM(lean_object* v_m_2814_, lean_object* v_00_u03b2_2815_, lean_object* v_inst_2816_, lean_object* v_lctx_2817_, lean_object* v_f_2818_, lean_object* v_init_2819_, lean_object* v_start_2820_){
_start:
{
lean_object* v___x_2821_; 
v___x_2821_ = l_Lean_LocalContext_foldlM___redArg(v_inst_2816_, v_lctx_2817_, v_f_2818_, v_init_2819_, v_start_2820_);
return v___x_2821_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___boxed(lean_object* v_m_2822_, lean_object* v_00_u03b2_2823_, lean_object* v_inst_2824_, lean_object* v_lctx_2825_, lean_object* v_f_2826_, lean_object* v_init_2827_, lean_object* v_start_2828_){
_start:
{
lean_object* v_res_2829_; 
v_res_2829_ = l_Lean_LocalContext_foldlM(v_m_2822_, v_00_u03b2_2823_, v_inst_2824_, v_lctx_2825_, v_f_2826_, v_init_2827_, v_start_2828_);
lean_dec(v_start_2828_);
return v_res_2829_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg___lam__0(lean_object* v_toPure_2830_, lean_object* v_f_2831_, lean_object* v_decl_2832_, lean_object* v_b_2833_){
_start:
{
if (lean_obj_tag(v_decl_2832_) == 0)
{
lean_object* v___x_2834_; 
lean_dec(v_f_2831_);
v___x_2834_ = lean_apply_2(v_toPure_2830_, lean_box(0), v_b_2833_);
return v___x_2834_;
}
else
{
lean_object* v_val_2835_; lean_object* v___x_2836_; 
lean_dec(v_toPure_2830_);
v_val_2835_ = lean_ctor_get(v_decl_2832_, 0);
lean_inc(v_val_2835_);
lean_dec_ref_known(v_decl_2832_, 1);
v___x_2836_ = lean_apply_2(v_f_2831_, v_val_2835_, v_b_2833_);
return v___x_2836_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___redArg(lean_object* v_inst_2837_, lean_object* v_lctx_2838_, lean_object* v_f_2839_, lean_object* v_init_2840_){
_start:
{
lean_object* v_toApplicative_2841_; lean_object* v_decls_2842_; lean_object* v_toPure_2843_; lean_object* v___f_2844_; lean_object* v___x_2845_; 
v_toApplicative_2841_ = lean_ctor_get(v_inst_2837_, 0);
v_decls_2842_ = lean_ctor_get(v_lctx_2838_, 1);
lean_inc_ref(v_decls_2842_);
lean_dec_ref(v_lctx_2838_);
v_toPure_2843_ = lean_ctor_get(v_toApplicative_2841_, 1);
lean_inc(v_toPure_2843_);
v___f_2844_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldrM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2844_, 0, v_toPure_2843_);
lean_closure_set(v___f_2844_, 1, v_f_2839_);
v___x_2845_ = l_Lean_PersistentArray_foldrM___redArg(v_inst_2837_, v_decls_2842_, v___f_2844_, v_init_2840_);
return v___x_2845_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM(lean_object* v_m_2846_, lean_object* v_00_u03b2_2847_, lean_object* v_inst_2848_, lean_object* v_lctx_2849_, lean_object* v_f_2850_, lean_object* v_init_2851_){
_start:
{
lean_object* v___x_2852_; 
v___x_2852_ = l_Lean_LocalContext_foldrM___redArg(v_inst_2848_, v_lctx_2849_, v_f_2850_, v_init_2851_);
return v___x_2852_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___lam__0(lean_object* v_toPure_2853_, lean_object* v_f_2854_, lean_object* v_decl_2855_){
_start:
{
if (lean_obj_tag(v_decl_2855_) == 0)
{
lean_object* v___x_2856_; lean_object* v___x_2857_; 
lean_dec(v_f_2854_);
v___x_2856_ = lean_box(0);
v___x_2857_ = lean_apply_2(v_toPure_2853_, lean_box(0), v___x_2856_);
return v___x_2857_;
}
else
{
lean_object* v_val_2858_; lean_object* v___x_2859_; 
lean_dec(v_toPure_2853_);
v_val_2858_ = lean_ctor_get(v_decl_2855_, 0);
lean_inc(v_val_2858_);
lean_dec_ref_known(v_decl_2855_, 1);
v___x_2859_ = lean_apply_1(v_f_2854_, v_val_2858_);
return v___x_2859_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg(lean_object* v_inst_2860_, lean_object* v_lctx_2861_, lean_object* v_f_2862_, lean_object* v_start_2863_){
_start:
{
lean_object* v_toApplicative_2864_; lean_object* v_decls_2865_; lean_object* v_toPure_2866_; lean_object* v___f_2867_; lean_object* v___x_2868_; 
v_toApplicative_2864_ = lean_ctor_get(v_inst_2860_, 0);
v_decls_2865_ = lean_ctor_get(v_lctx_2861_, 1);
lean_inc_ref(v_decls_2865_);
lean_dec_ref(v_lctx_2861_);
v_toPure_2866_ = lean_ctor_get(v_toApplicative_2864_, 1);
lean_inc(v_toPure_2866_);
v___f_2867_ = lean_alloc_closure((void*)(l_Lean_LocalContext_forM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2867_, 0, v_toPure_2866_);
lean_closure_set(v___f_2867_, 1, v_f_2862_);
v___x_2868_ = l_Lean_PersistentArray_forM___redArg(v_inst_2860_, v_decls_2865_, v___f_2867_, v_start_2863_);
return v___x_2868_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___redArg___boxed(lean_object* v_inst_2869_, lean_object* v_lctx_2870_, lean_object* v_f_2871_, lean_object* v_start_2872_){
_start:
{
lean_object* v_res_2873_; 
v_res_2873_ = l_Lean_LocalContext_forM___redArg(v_inst_2869_, v_lctx_2870_, v_f_2871_, v_start_2872_);
lean_dec(v_start_2872_);
return v_res_2873_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM(lean_object* v_m_2874_, lean_object* v_inst_2875_, lean_object* v_lctx_2876_, lean_object* v_f_2877_, lean_object* v_start_2878_){
_start:
{
lean_object* v___x_2879_; 
v___x_2879_ = l_Lean_LocalContext_forM___redArg(v_inst_2875_, v_lctx_2876_, v_f_2877_, v_start_2878_);
return v___x_2879_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_forM___boxed(lean_object* v_m_2880_, lean_object* v_inst_2881_, lean_object* v_lctx_2882_, lean_object* v_f_2883_, lean_object* v_start_2884_){
_start:
{
lean_object* v_res_2885_; 
v_res_2885_ = l_Lean_LocalContext_forM(v_m_2880_, v_inst_2881_, v_lctx_2882_, v_f_2883_, v_start_2884_);
lean_dec(v_start_2884_);
return v_res_2885_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0(lean_object* v_toPure_2886_, lean_object* v_f_2887_, lean_object* v_decl_2888_){
_start:
{
if (lean_obj_tag(v_decl_2888_) == 0)
{
lean_object* v___x_2889_; lean_object* v___x_2890_; 
lean_dec(v_f_2887_);
v___x_2889_ = lean_box(0);
v___x_2890_ = lean_apply_2(v_toPure_2886_, lean_box(0), v___x_2889_);
return v___x_2890_;
}
else
{
lean_object* v_val_2891_; lean_object* v___x_2892_; 
lean_dec(v_toPure_2886_);
v_val_2891_ = lean_ctor_get(v_decl_2888_, 0);
lean_inc(v_val_2891_);
lean_dec_ref_known(v_decl_2888_, 1);
v___x_2892_ = lean_apply_1(v_f_2887_, v_val_2891_);
return v___x_2892_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f___redArg(lean_object* v_inst_2893_, lean_object* v_lctx_2894_, lean_object* v_f_2895_){
_start:
{
lean_object* v_toApplicative_2896_; lean_object* v_decls_2897_; lean_object* v_toPure_2898_; lean_object* v___f_2899_; lean_object* v___x_2900_; 
v_toApplicative_2896_ = lean_ctor_get(v_inst_2893_, 0);
v_decls_2897_ = lean_ctor_get(v_lctx_2894_, 1);
lean_inc_ref(v_decls_2897_);
lean_dec_ref(v_lctx_2894_);
v_toPure_2898_ = lean_ctor_get(v_toApplicative_2896_, 1);
lean_inc(v_toPure_2898_);
v___f_2899_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDeclM_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2899_, 0, v_toPure_2898_);
lean_closure_set(v___f_2899_, 1, v_f_2895_);
v___x_2900_ = l_Lean_PersistentArray_findSomeM_x3f___redArg(v_inst_2893_, v_decls_2897_, v___f_2899_);
return v___x_2900_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclM_x3f(lean_object* v_m_2901_, lean_object* v_00_u03b2_2902_, lean_object* v_inst_2903_, lean_object* v_lctx_2904_, lean_object* v_f_2905_){
_start:
{
lean_object* v___x_2906_; 
v___x_2906_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v_inst_2903_, v_lctx_2904_, v_f_2905_);
return v___x_2906_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f___redArg(lean_object* v_inst_2907_, lean_object* v_lctx_2908_, lean_object* v_f_2909_){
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
v___x_2914_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v_inst_2907_, v_decls_2911_, v___f_2913_);
return v___x_2914_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRevM_x3f(lean_object* v_m_2915_, lean_object* v_00_u03b2_2916_, lean_object* v_inst_2917_, lean_object* v_lctx_2918_, lean_object* v_f_2919_){
_start:
{
lean_object* v___x_2920_; 
v___x_2920_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v_inst_2917_, v_lctx_2918_, v_f_2919_);
return v___x_2920_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0(lean_object* v_toPure_2921_, lean_object* v_f_2922_, lean_object* v_d_x3f_2923_, lean_object* v_b_2924_){
_start:
{
if (lean_obj_tag(v_d_x3f_2923_) == 0)
{
lean_object* v___x_2925_; lean_object* v___x_2926_; 
lean_dec(v_f_2922_);
v___x_2925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2925_, 0, v_b_2924_);
v___x_2926_ = lean_apply_2(v_toPure_2921_, lean_box(0), v___x_2925_);
return v___x_2926_;
}
else
{
lean_object* v_val_2927_; lean_object* v___x_2928_; 
lean_dec(v_toPure_2921_);
v_val_2927_ = lean_ctor_get(v_d_x3f_2923_, 0);
lean_inc(v_val_2927_);
lean_dec_ref_known(v_d_x3f_2923_, 1);
v___x_2928_ = lean_apply_2(v_f_2922_, v_val_2927_, v_b_2924_);
return v___x_2928_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(lean_object* v_toPure_2929_, lean_object* v_inst_2930_, lean_object* v_00_u03b2_2931_, lean_object* v_lctx_2932_, lean_object* v_init_2933_, lean_object* v_f_2934_){
_start:
{
lean_object* v_decls_2935_; lean_object* v___f_2936_; lean_object* v___x_2937_; 
v_decls_2935_ = lean_ctor_get(v_lctx_2932_, 1);
v___f_2936_ = lean_alloc_closure((void*)(l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2936_, 0, v_toPure_2929_);
lean_closure_set(v___f_2936_, 1, v_f_2934_);
v___x_2937_ = l_Lean_PersistentArray_forIn___redArg(v_inst_2930_, v_decls_2935_, v_init_2933_, v___f_2936_);
return v___x_2937_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed(lean_object* v_toPure_2938_, lean_object* v_inst_2939_, lean_object* v_00_u03b2_2940_, lean_object* v_lctx_2941_, lean_object* v_init_2942_, lean_object* v_f_2943_){
_start:
{
lean_object* v_res_2944_; 
v_res_2944_ = l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1(v_toPure_2938_, v_inst_2939_, v_00_u03b2_2940_, v_lctx_2941_, v_init_2942_, v_f_2943_);
lean_dec_ref(v_lctx_2941_);
return v_res_2944_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(lean_object* v_inst_2945_){
_start:
{
lean_object* v_toApplicative_2946_; lean_object* v_toPure_2947_; lean_object* v___f_2948_; 
v_toApplicative_2946_ = lean_ctor_get(v_inst_2945_, 0);
v_toPure_2947_ = lean_ctor_get(v_toApplicative_2946_, 1);
lean_inc(v_toPure_2947_);
v___f_2948_ = lean_alloc_closure((void*)(l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg___lam__1___boxed), 6, 2);
lean_closure_set(v___f_2948_, 0, v_toPure_2947_);
lean_closure_set(v___f_2948_, 1, v_inst_2945_);
return v___f_2948_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_instForInLocalDeclOfMonad(lean_object* v_m_2949_, lean_object* v_inst_2950_){
_start:
{
lean_object* v___x_2951_; 
v___x_2951_ = l_Lean_LocalContext_instForInLocalDeclOfMonad___redArg(v_inst_2950_);
return v___x_2951_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___lam__0(lean_object* v_f_2952_, lean_object* v_x1_2953_, lean_object* v_x2_2954_){
_start:
{
lean_object* v___x_2955_; 
v___x_2955_ = lean_apply_2(v_f_2952_, v_x1_2953_, v_x2_2954_);
return v___x_2955_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg(lean_object* v_lctx_2975_, lean_object* v_f_2976_, lean_object* v_init_2977_, lean_object* v_start_2978_){
_start:
{
lean_object* v___f_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; 
v___f_2979_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2979_, 0, v_f_2976_);
v___x_2980_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_2981_ = l_Lean_LocalContext_foldlM___redArg(v___x_2980_, v_lctx_2975_, v___f_2979_, v_init_2977_, v_start_2978_);
return v___x_2981_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___redArg___boxed(lean_object* v_lctx_2982_, lean_object* v_f_2983_, lean_object* v_init_2984_, lean_object* v_start_2985_){
_start:
{
lean_object* v_res_2986_; 
v_res_2986_ = l_Lean_LocalContext_foldl___redArg(v_lctx_2982_, v_f_2983_, v_init_2984_, v_start_2985_);
lean_dec(v_start_2985_);
return v_res_2986_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl(lean_object* v_00_u03b2_2987_, lean_object* v_lctx_2988_, lean_object* v_f_2989_, lean_object* v_init_2990_, lean_object* v_start_2991_){
_start:
{
lean_object* v___f_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; 
v___f_2992_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldl___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2992_, 0, v_f_2989_);
v___x_2993_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_2994_ = l_Lean_LocalContext_foldlM___redArg(v___x_2993_, v_lctx_2988_, v___f_2992_, v_init_2990_, v_start_2991_);
return v___x_2994_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldl___boxed(lean_object* v_00_u03b2_2995_, lean_object* v_lctx_2996_, lean_object* v_f_2997_, lean_object* v_init_2998_, lean_object* v_start_2999_){
_start:
{
lean_object* v_res_3000_; 
v_res_3000_ = l_Lean_LocalContext_foldl(v_00_u03b2_2995_, v_lctx_2996_, v_f_2997_, v_init_2998_, v_start_2999_);
lean_dec(v_start_2999_);
return v_res_3000_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg___lam__0(lean_object* v_f_3001_, lean_object* v_x1_3002_, lean_object* v_x2_3003_){
_start:
{
lean_object* v___x_3004_; 
v___x_3004_ = lean_apply_2(v_f_3001_, v_x1_3002_, v_x2_3003_);
return v___x_3004_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr___redArg(lean_object* v_lctx_3005_, lean_object* v_f_3006_, lean_object* v_init_3007_){
_start:
{
lean_object* v___f_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; 
v___f_3008_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3008_, 0, v_f_3006_);
v___x_3009_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3010_ = l_Lean_LocalContext_foldrM___redArg(v___x_3009_, v_lctx_3005_, v___f_3008_, v_init_3007_);
return v___x_3010_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldr(lean_object* v_00_u03b2_3011_, lean_object* v_lctx_3012_, lean_object* v_f_3013_, lean_object* v_init_3014_){
_start:
{
lean_object* v___f_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; 
v___f_3015_ = lean_alloc_closure((void*)(l_Lean_LocalContext_foldr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3015_, 0, v_f_3013_);
v___x_3016_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3017_ = l_Lean_LocalContext_foldrM___redArg(v___x_3016_, v_lctx_3012_, v___f_3015_, v_init_3014_);
return v___x_3017_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(lean_object* v_as_3018_, size_t v_i_3019_, size_t v_stop_3020_, lean_object* v_b_3021_){
_start:
{
lean_object* v___y_3023_; uint8_t v___x_3027_; 
v___x_3027_ = lean_usize_dec_eq(v_i_3019_, v_stop_3020_);
if (v___x_3027_ == 0)
{
lean_object* v___x_3028_; 
v___x_3028_ = lean_array_uget_borrowed(v_as_3018_, v_i_3019_);
if (lean_obj_tag(v___x_3028_) == 0)
{
v___y_3023_ = v_b_3021_;
goto v___jp_3022_;
}
else
{
lean_object* v___x_3029_; lean_object* v___x_3030_; 
v___x_3029_ = lean_unsigned_to_nat(1u);
v___x_3030_ = lean_nat_add(v_b_3021_, v___x_3029_);
lean_dec(v_b_3021_);
v___y_3023_ = v___x_3030_;
goto v___jp_3022_;
}
}
else
{
return v_b_3021_;
}
v___jp_3022_:
{
size_t v___x_3024_; size_t v___x_3025_; 
v___x_3024_ = ((size_t)1ULL);
v___x_3025_ = lean_usize_add(v_i_3019_, v___x_3024_);
v_i_3019_ = v___x_3025_;
v_b_3021_ = v___y_3023_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2___boxed(lean_object* v_as_3031_, lean_object* v_i_3032_, lean_object* v_stop_3033_, lean_object* v_b_3034_){
_start:
{
size_t v_i_boxed_3035_; size_t v_stop_boxed_3036_; lean_object* v_res_3037_; 
v_i_boxed_3035_ = lean_unbox_usize(v_i_3032_);
lean_dec(v_i_3032_);
v_stop_boxed_3036_ = lean_unbox_usize(v_stop_3033_);
lean_dec(v_stop_3033_);
v_res_3037_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_as_3031_, v_i_boxed_3035_, v_stop_boxed_3036_, v_b_3034_);
lean_dec_ref(v_as_3031_);
return v_res_3037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(lean_object* v_x_3038_, lean_object* v_x_3039_){
_start:
{
if (lean_obj_tag(v_x_3038_) == 0)
{
lean_object* v_cs_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; uint8_t v___x_3043_; 
v_cs_3040_ = lean_ctor_get(v_x_3038_, 0);
v___x_3041_ = lean_unsigned_to_nat(0u);
v___x_3042_ = lean_array_get_size(v_cs_3040_);
v___x_3043_ = lean_nat_dec_lt(v___x_3041_, v___x_3042_);
if (v___x_3043_ == 0)
{
return v_x_3039_;
}
else
{
size_t v___x_3044_; size_t v___x_3045_; lean_object* v___x_3046_; 
v___x_3044_ = ((size_t)0ULL);
v___x_3045_ = lean_usize_of_nat(v___x_3042_);
v___x_3046_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_cs_3040_, v___x_3044_, v___x_3045_, v_x_3039_);
return v___x_3046_;
}
}
else
{
lean_object* v_vs_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; uint8_t v___x_3050_; 
v_vs_3047_ = lean_ctor_get(v_x_3038_, 0);
v___x_3048_ = lean_unsigned_to_nat(0u);
v___x_3049_ = lean_array_get_size(v_vs_3047_);
v___x_3050_ = lean_nat_dec_lt(v___x_3048_, v___x_3049_);
if (v___x_3050_ == 0)
{
return v_x_3039_;
}
else
{
size_t v___x_3051_; size_t v___x_3052_; lean_object* v___x_3053_; 
v___x_3051_ = ((size_t)0ULL);
v___x_3052_ = lean_usize_of_nat(v___x_3049_);
v___x_3053_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_vs_3047_, v___x_3051_, v___x_3052_, v_x_3039_);
return v___x_3053_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_as_3054_, size_t v_i_3055_, size_t v_stop_3056_, lean_object* v_b_3057_){
_start:
{
uint8_t v___x_3058_; 
v___x_3058_ = lean_usize_dec_eq(v_i_3055_, v_stop_3056_);
if (v___x_3058_ == 0)
{
lean_object* v___x_3059_; lean_object* v___x_3060_; size_t v___x_3061_; size_t v___x_3062_; 
v___x_3059_ = lean_array_uget_borrowed(v_as_3054_, v_i_3055_);
v___x_3060_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v___x_3059_, v_b_3057_);
v___x_3061_ = ((size_t)1ULL);
v___x_3062_ = lean_usize_add(v_i_3055_, v___x_3061_);
v_i_3055_ = v___x_3062_;
v_b_3057_ = v___x_3060_;
goto _start;
}
else
{
return v_b_3057_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_as_3064_, lean_object* v_i_3065_, lean_object* v_stop_3066_, lean_object* v_b_3067_){
_start:
{
size_t v_i_boxed_3068_; size_t v_stop_boxed_3069_; lean_object* v_res_3070_; 
v_i_boxed_3068_ = lean_unbox_usize(v_i_3065_);
lean_dec(v_i_3065_);
v_stop_boxed_3069_ = lean_unbox_usize(v_stop_3066_);
lean_dec(v_stop_3066_);
v_res_3070_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_as_3064_, v_i_boxed_3068_, v_stop_boxed_3069_, v_b_3067_);
lean_dec_ref(v_as_3064_);
return v_res_3070_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3___boxed(lean_object* v_x_3071_, lean_object* v_x_3072_){
_start:
{
lean_object* v_res_3073_; 
v_res_3073_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v_x_3071_, v_x_3072_);
lean_dec_ref(v_x_3071_);
return v_res_3073_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(lean_object* v_x_3074_, size_t v_x_3075_, size_t v_x_3076_, lean_object* v_x_3077_){
_start:
{
if (lean_obj_tag(v_x_3074_) == 0)
{
lean_object* v_cs_3078_; lean_object* v___x_3079_; size_t v___x_3080_; lean_object* v_j_3081_; lean_object* v___x_3082_; size_t v___x_3083_; size_t v___x_3084_; size_t v___x_3085_; size_t v___x_3086_; size_t v___x_3087_; size_t v___x_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; uint8_t v___x_3093_; 
v_cs_3078_ = lean_ctor_get(v_x_3074_, 0);
v___x_3079_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_getFVarIds_spec__0_spec__0___closed__0);
v___x_3080_ = lean_usize_shift_right(v_x_3075_, v_x_3076_);
v_j_3081_ = lean_usize_to_nat(v___x_3080_);
v___x_3082_ = lean_array_get_borrowed(v___x_3079_, v_cs_3078_, v_j_3081_);
v___x_3083_ = ((size_t)1ULL);
v___x_3084_ = lean_usize_shift_left(v___x_3083_, v_x_3076_);
v___x_3085_ = lean_usize_sub(v___x_3084_, v___x_3083_);
v___x_3086_ = lean_usize_land(v_x_3075_, v___x_3085_);
v___x_3087_ = ((size_t)5ULL);
v___x_3088_ = lean_usize_sub(v_x_3076_, v___x_3087_);
v___x_3089_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v___x_3082_, v___x_3086_, v___x_3088_, v_x_3077_);
v___x_3090_ = lean_unsigned_to_nat(1u);
v___x_3091_ = lean_nat_add(v_j_3081_, v___x_3090_);
lean_dec(v_j_3081_);
v___x_3092_ = lean_array_get_size(v_cs_3078_);
v___x_3093_ = lean_nat_dec_lt(v___x_3091_, v___x_3092_);
if (v___x_3093_ == 0)
{
lean_dec(v___x_3091_);
return v___x_3089_;
}
else
{
size_t v___x_3094_; size_t v___x_3095_; lean_object* v___x_3096_; 
v___x_3094_ = lean_usize_of_nat(v___x_3091_);
lean_dec(v___x_3091_);
v___x_3095_ = lean_usize_of_nat(v___x_3092_);
v___x_3096_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1_spec__2(v_cs_3078_, v___x_3094_, v___x_3095_, v___x_3089_);
return v___x_3096_;
}
}
else
{
lean_object* v_vs_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; uint8_t v___x_3100_; 
v_vs_3097_ = lean_ctor_get(v_x_3074_, 0);
v___x_3098_ = lean_usize_to_nat(v_x_3075_);
v___x_3099_ = lean_array_get_size(v_vs_3097_);
v___x_3100_ = lean_nat_dec_lt(v___x_3098_, v___x_3099_);
if (v___x_3100_ == 0)
{
lean_dec(v___x_3098_);
return v_x_3077_;
}
else
{
size_t v___x_3101_; size_t v___x_3102_; lean_object* v___x_3103_; 
v___x_3101_ = lean_usize_of_nat(v___x_3098_);
lean_dec(v___x_3098_);
v___x_3102_ = lean_usize_of_nat(v___x_3099_);
v___x_3103_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_vs_3097_, v___x_3101_, v___x_3102_, v_x_3077_);
return v___x_3103_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3104_, lean_object* v_x_3105_, lean_object* v_x_3106_, lean_object* v_x_3107_){
_start:
{
size_t v_x_1185__boxed_3108_; size_t v_x_1186__boxed_3109_; lean_object* v_res_3110_; 
v_x_1185__boxed_3108_ = lean_unbox_usize(v_x_3105_);
lean_dec(v_x_3105_);
v_x_1186__boxed_3109_ = lean_unbox_usize(v_x_3106_);
lean_dec(v_x_3106_);
v_res_3110_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v_x_3104_, v_x_1185__boxed_3108_, v_x_1186__boxed_3109_, v_x_3107_);
lean_dec_ref(v_x_3104_);
return v_res_3110_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(lean_object* v_t_3111_, lean_object* v_init_3112_, lean_object* v_start_3113_){
_start:
{
lean_object* v___x_3114_; uint8_t v___x_3115_; 
v___x_3114_ = lean_unsigned_to_nat(0u);
v___x_3115_ = lean_nat_dec_eq(v_start_3113_, v___x_3114_);
if (v___x_3115_ == 0)
{
lean_object* v_root_3116_; lean_object* v_tail_3117_; size_t v_shift_3118_; lean_object* v_tailOff_3119_; uint8_t v___x_3120_; 
v_root_3116_ = lean_ctor_get(v_t_3111_, 0);
v_tail_3117_ = lean_ctor_get(v_t_3111_, 1);
v_shift_3118_ = lean_ctor_get_usize(v_t_3111_, 4);
v_tailOff_3119_ = lean_ctor_get(v_t_3111_, 3);
v___x_3120_ = lean_nat_dec_le(v_tailOff_3119_, v_start_3113_);
if (v___x_3120_ == 0)
{
size_t v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; uint8_t v___x_3124_; 
v___x_3121_ = lean_usize_of_nat(v_start_3113_);
v___x_3122_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__1(v_root_3116_, v___x_3121_, v_shift_3118_, v_init_3112_);
v___x_3123_ = lean_array_get_size(v_tail_3117_);
v___x_3124_ = lean_nat_dec_lt(v___x_3114_, v___x_3123_);
if (v___x_3124_ == 0)
{
return v___x_3122_;
}
else
{
size_t v___x_3125_; size_t v___x_3126_; lean_object* v___x_3127_; 
v___x_3125_ = ((size_t)0ULL);
v___x_3126_ = lean_usize_of_nat(v___x_3123_);
v___x_3127_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3117_, v___x_3125_, v___x_3126_, v___x_3122_);
return v___x_3127_;
}
}
else
{
lean_object* v___x_3128_; lean_object* v___x_3129_; uint8_t v___x_3130_; 
v___x_3128_ = lean_nat_sub(v_start_3113_, v_tailOff_3119_);
v___x_3129_ = lean_array_get_size(v_tail_3117_);
v___x_3130_ = lean_nat_dec_lt(v___x_3128_, v___x_3129_);
if (v___x_3130_ == 0)
{
lean_dec(v___x_3128_);
return v_init_3112_;
}
else
{
size_t v___x_3131_; size_t v___x_3132_; lean_object* v___x_3133_; 
v___x_3131_ = lean_usize_of_nat(v___x_3128_);
lean_dec(v___x_3128_);
v___x_3132_ = lean_usize_of_nat(v___x_3129_);
v___x_3133_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3117_, v___x_3131_, v___x_3132_, v_init_3112_);
return v___x_3133_;
}
}
}
else
{
lean_object* v_root_3134_; lean_object* v_tail_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; uint8_t v___x_3138_; 
v_root_3134_ = lean_ctor_get(v_t_3111_, 0);
v_tail_3135_ = lean_ctor_get(v_t_3111_, 1);
v___x_3136_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__3(v_root_3134_, v_init_3112_);
v___x_3137_ = lean_array_get_size(v_tail_3135_);
v___x_3138_ = lean_nat_dec_lt(v___x_3114_, v___x_3137_);
if (v___x_3138_ == 0)
{
return v___x_3136_;
}
else
{
size_t v___x_3139_; size_t v___x_3140_; lean_object* v___x_3141_; 
v___x_3139_ = ((size_t)0ULL);
v___x_3140_ = lean_usize_of_nat(v___x_3137_);
v___x_3141_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0_spec__2(v_tail_3135_, v___x_3139_, v___x_3140_, v___x_3136_);
return v___x_3141_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0___boxed(lean_object* v_t_3142_, lean_object* v_init_3143_, lean_object* v_start_3144_){
_start:
{
lean_object* v_res_3145_; 
v_res_3145_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(v_t_3142_, v_init_3143_, v_start_3144_);
lean_dec(v_start_3144_);
lean_dec_ref(v_t_3142_);
return v_res_3145_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(lean_object* v_lctx_3146_, lean_object* v_init_3147_, lean_object* v_start_3148_){
_start:
{
lean_object* v_decls_3149_; lean_object* v___x_3150_; 
v_decls_3149_ = lean_ctor_get(v_lctx_3146_, 1);
v___x_3150_ = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0_spec__0(v_decls_3149_, v_init_3147_, v_start_3148_);
return v___x_3150_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0___boxed(lean_object* v_lctx_3151_, lean_object* v_init_3152_, lean_object* v_start_3153_){
_start:
{
lean_object* v_res_3154_; 
v_res_3154_ = l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(v_lctx_3151_, v_init_3152_, v_start_3153_);
lean_dec(v_start_3153_);
lean_dec_ref(v_lctx_3151_);
return v_res_3154_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_size(lean_object* v_lctx_3155_){
_start:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3156_ = lean_unsigned_to_nat(0u);
v___x_3157_ = l_Lean_LocalContext_foldlM___at___00Lean_LocalContext_size_spec__0(v_lctx_3155_, v___x_3156_, v___x_3156_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_size___boxed(lean_object* v_lctx_3158_){
_start:
{
lean_object* v_res_3159_; 
v_res_3159_ = l_Lean_LocalContext_size(v_lctx_3158_);
lean_dec_ref(v_lctx_3158_);
return v_res_3159_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg___lam__0(lean_object* v_f_3160_, lean_object* v_x_3161_){
_start:
{
lean_object* v___x_3162_; 
v___x_3162_ = lean_apply_1(v_f_3160_, v_x_3161_);
return v___x_3162_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f___redArg(lean_object* v_lctx_3163_, lean_object* v_f_3164_){
_start:
{
lean_object* v___f_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; 
v___f_3165_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3165_, 0, v_f_3164_);
v___x_3166_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3167_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v___x_3166_, v_lctx_3163_, v___f_3165_);
return v___x_3167_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDecl_x3f(lean_object* v_00_u03b2_3168_, lean_object* v_lctx_3169_, lean_object* v_f_3170_){
_start:
{
lean_object* v___f_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; 
v___f_3171_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3171_, 0, v_f_3170_);
v___x_3172_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3173_ = l_Lean_LocalContext_findDeclM_x3f___redArg(v___x_3172_, v_lctx_3169_, v___f_3171_);
return v___x_3173_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f___redArg(lean_object* v_lctx_3174_, lean_object* v_f_3175_){
_start:
{
lean_object* v___f_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; 
v___f_3176_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3176_, 0, v_f_3175_);
v___x_3177_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3178_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v___x_3177_, v_lctx_3174_, v___f_3176_);
return v___x_3178_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findDeclRev_x3f(lean_object* v_00_u03b2_3179_, lean_object* v_lctx_3180_, lean_object* v_f_3181_){
_start:
{
lean_object* v___f_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; 
v___f_3182_ = lean_alloc_closure((void*)(l_Lean_LocalContext_findDecl_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3182_, 0, v_f_3181_);
v___x_3183_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v___x_3184_ = l_Lean_LocalContext_findDeclRevM_x3f___redArg(v___x_3183_, v_lctx_3180_, v___f_3182_);
return v___x_3184_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(lean_object* v_val_3185_, lean_object* v_as_3186_, size_t v_i_3187_, size_t v_stop_3188_){
_start:
{
uint8_t v___x_3189_; 
v___x_3189_ = lean_usize_dec_eq(v_i_3187_, v_stop_3188_);
if (v___x_3189_ == 0)
{
uint8_t v___x_3190_; uint8_t v___y_3192_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v_fvarId_3198_; uint8_t v___x_3199_; 
v___x_3190_ = 1;
v___x_3196_ = lean_array_uget_borrowed(v_as_3186_, v_i_3187_);
v___x_3197_ = l_Lean_Expr_fvarId_x21(v___x_3196_);
v_fvarId_3198_ = lean_ctor_get(v_val_3185_, 1);
v___x_3199_ = l_Lean_instBEqFVarId_beq(v___x_3197_, v_fvarId_3198_);
lean_dec(v___x_3197_);
v___y_3192_ = v___x_3199_;
goto v___jp_3191_;
v___jp_3191_:
{
if (v___y_3192_ == 0)
{
size_t v___x_3193_; size_t v___x_3194_; 
v___x_3193_ = ((size_t)1ULL);
v___x_3194_ = lean_usize_add(v_i_3187_, v___x_3193_);
v_i_3187_ = v___x_3194_;
goto _start;
}
else
{
return v___x_3190_;
}
}
}
else
{
uint8_t v___x_3200_; 
v___x_3200_ = 0;
return v___x_3200_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0___boxed(lean_object* v_val_3201_, lean_object* v_as_3202_, lean_object* v_i_3203_, lean_object* v_stop_3204_){
_start:
{
size_t v_i_boxed_3205_; size_t v_stop_boxed_3206_; uint8_t v_res_3207_; lean_object* v_r_3208_; 
v_i_boxed_3205_ = lean_unbox_usize(v_i_3203_);
lean_dec(v_i_3203_);
v_stop_boxed_3206_ = lean_unbox_usize(v_stop_3204_);
lean_dec(v_stop_3204_);
v_res_3207_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(v_val_3201_, v_as_3202_, v_i_boxed_3205_, v_stop_boxed_3206_);
lean_dec_ref(v_as_3202_);
lean_dec_ref(v_val_3201_);
v_r_3208_ = lean_box(v_res_3207_);
return v_r_3208_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOfAux(lean_object* v_a_u2081_3209_, lean_object* v_a_u2082_3210_, lean_object* v_exceptFVars_3211_, lean_object* v_i_3212_, lean_object* v_j_3213_){
_start:
{
lean_object* v___y_3215_; lean_object* v___y_3216_; lean_object* v___y_3226_; lean_object* v___y_3227_; lean_object* v_size_3229_; uint8_t v___x_3230_; 
v_size_3229_ = lean_ctor_get(v_a_u2081_3209_, 2);
v___x_3230_ = lean_nat_dec_lt(v_i_3212_, v_size_3229_);
if (v___x_3230_ == 0)
{
uint8_t v___x_3231_; 
lean_dec(v_j_3213_);
lean_dec(v_i_3212_);
v___x_3231_ = 1;
return v___x_3231_;
}
else
{
lean_object* v___x_3232_; lean_object* v___x_3233_; 
v___x_3232_ = lean_box(0);
v___x_3233_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3232_, v_a_u2081_3209_, v_i_3212_);
if (lean_obj_tag(v___x_3233_) == 0)
{
lean_object* v___x_3234_; lean_object* v___x_3235_; 
v___x_3234_ = lean_unsigned_to_nat(1u);
v___x_3235_ = lean_nat_add(v_i_3212_, v___x_3234_);
lean_dec(v_i_3212_);
v_i_3212_ = v___x_3235_;
goto _start;
}
else
{
lean_object* v_val_3237_; lean_object* v___x_3247_; lean_object* v___x_3248_; uint8_t v___x_3249_; 
v_val_3237_ = lean_ctor_get(v___x_3233_, 0);
lean_inc(v_val_3237_);
lean_dec_ref_known(v___x_3233_, 1);
v___x_3247_ = lean_unsigned_to_nat(0u);
v___x_3248_ = lean_array_get_size(v_exceptFVars_3211_);
v___x_3249_ = lean_nat_dec_lt(v___x_3247_, v___x_3248_);
if (v___x_3249_ == 0)
{
goto v___jp_3238_;
}
else
{
if (v___x_3249_ == 0)
{
goto v___jp_3238_;
}
else
{
size_t v___x_3250_; size_t v___x_3251_; uint8_t v___x_3252_; 
v___x_3250_ = ((size_t)0ULL);
v___x_3251_ = lean_usize_of_nat(v___x_3248_);
v___x_3252_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_LocalContext_isSubPrefixOfAux_spec__0(v_val_3237_, v_exceptFVars_3211_, v___x_3250_, v___x_3251_);
if (v___x_3252_ == 0)
{
goto v___jp_3238_;
}
else
{
lean_object* v___x_3253_; lean_object* v___x_3254_; 
lean_dec(v_val_3237_);
v___x_3253_ = lean_unsigned_to_nat(1u);
v___x_3254_ = lean_nat_add(v_i_3212_, v___x_3253_);
lean_dec(v_i_3212_);
v_i_3212_ = v___x_3254_;
goto _start;
}
}
}
v___jp_3238_:
{
lean_object* v_size_3239_; uint8_t v___x_3240_; 
v_size_3239_ = lean_ctor_get(v_a_u2082_3210_, 2);
v___x_3240_ = lean_nat_dec_lt(v_j_3213_, v_size_3239_);
if (v___x_3240_ == 0)
{
lean_dec(v_val_3237_);
lean_dec(v_j_3213_);
lean_dec(v_i_3212_);
return v___x_3240_;
}
else
{
lean_object* v___x_3241_; 
v___x_3241_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3232_, v_a_u2082_3210_, v_j_3213_);
if (lean_obj_tag(v___x_3241_) == 0)
{
lean_object* v___x_3242_; lean_object* v___x_3243_; 
lean_dec(v_val_3237_);
v___x_3242_ = lean_unsigned_to_nat(1u);
v___x_3243_ = lean_nat_add(v_j_3213_, v___x_3242_);
lean_dec(v_j_3213_);
v_j_3213_ = v___x_3243_;
goto _start;
}
else
{
lean_object* v_val_3245_; lean_object* v_fvarId_3246_; 
v_val_3245_ = lean_ctor_get(v___x_3241_, 0);
lean_inc(v_val_3245_);
lean_dec_ref_known(v___x_3241_, 1);
v_fvarId_3246_ = lean_ctor_get(v_val_3237_, 1);
lean_inc(v_fvarId_3246_);
lean_dec(v_val_3237_);
v___y_3226_ = v_val_3245_;
v___y_3227_ = v_fvarId_3246_;
goto v___jp_3225_;
}
}
}
}
}
v___jp_3214_:
{
uint8_t v___x_3217_; 
v___x_3217_ = l_Lean_instBEqFVarId_beq(v___y_3215_, v___y_3216_);
lean_dec(v___y_3216_);
lean_dec(v___y_3215_);
if (v___x_3217_ == 0)
{
lean_object* v___x_3218_; lean_object* v___x_3219_; 
v___x_3218_ = lean_unsigned_to_nat(1u);
v___x_3219_ = lean_nat_add(v_j_3213_, v___x_3218_);
lean_dec(v_j_3213_);
v_j_3213_ = v___x_3219_;
goto _start;
}
else
{
lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; 
v___x_3221_ = lean_unsigned_to_nat(1u);
v___x_3222_ = lean_nat_add(v_i_3212_, v___x_3221_);
lean_dec(v_i_3212_);
v___x_3223_ = lean_nat_add(v_j_3213_, v___x_3221_);
lean_dec(v_j_3213_);
v_i_3212_ = v___x_3222_;
v_j_3213_ = v___x_3223_;
goto _start;
}
}
v___jp_3225_:
{
lean_object* v_fvarId_3228_; 
v_fvarId_3228_ = lean_ctor_get(v___y_3226_, 1);
lean_inc(v_fvarId_3228_);
lean_dec_ref(v___y_3226_);
v___y_3215_ = v___y_3227_;
v___y_3216_ = v_fvarId_3228_;
goto v___jp_3214_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOfAux___boxed(lean_object* v_a_u2081_3256_, lean_object* v_a_u2082_3257_, lean_object* v_exceptFVars_3258_, lean_object* v_i_3259_, lean_object* v_j_3260_){
_start:
{
uint8_t v_res_3261_; lean_object* v_r_3262_; 
v_res_3261_ = l_Lean_LocalContext_isSubPrefixOfAux(v_a_u2081_3256_, v_a_u2082_3257_, v_exceptFVars_3258_, v_i_3259_, v_j_3260_);
lean_dec_ref(v_exceptFVars_3258_);
lean_dec_ref(v_a_u2082_3257_);
lean_dec_ref(v_a_u2081_3256_);
v_r_3262_ = lean_box(v_res_3261_);
return v_r_3262_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_isSubPrefixOf(lean_object* v_lctx_u2081_3263_, lean_object* v_lctx_u2082_3264_, lean_object* v_exceptFVars_3265_){
_start:
{
lean_object* v_decls_3266_; lean_object* v_decls_3267_; lean_object* v___x_3268_; uint8_t v___x_3269_; 
v_decls_3266_ = lean_ctor_get(v_lctx_u2081_3263_, 1);
v_decls_3267_ = lean_ctor_get(v_lctx_u2082_3264_, 1);
v___x_3268_ = lean_unsigned_to_nat(0u);
v___x_3269_ = l_Lean_LocalContext_isSubPrefixOfAux(v_decls_3266_, v_decls_3267_, v_exceptFVars_3265_, v___x_3268_, v___x_3268_);
return v___x_3269_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_isSubPrefixOf___boxed(lean_object* v_lctx_u2081_3270_, lean_object* v_lctx_u2082_3271_, lean_object* v_exceptFVars_3272_){
_start:
{
uint8_t v_res_3273_; lean_object* v_r_3274_; 
v_res_3273_ = l_Lean_LocalContext_isSubPrefixOf(v_lctx_u2081_3270_, v_lctx_u2082_3271_, v_exceptFVars_3272_);
lean_dec_ref(v_exceptFVars_3272_);
lean_dec_ref(v_lctx_u2082_3271_);
lean_dec_ref(v_lctx_u2081_3270_);
v_r_3274_ = lean_box(v_res_3273_);
return v_r_3274_;
}
}
static lean_object* _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; 
v___x_3276_ = ((lean_object*)(l_Lean_LocalContext_get_x21___closed__1));
v___x_3277_ = lean_unsigned_to_nat(14u);
v___x_3278_ = lean_unsigned_to_nat(588u);
v___x_3279_ = ((lean_object*)(l_Lean_LocalContext_mkBinding___lam__0___closed__0));
v___x_3280_ = ((lean_object*)(l_Lean_LocalDecl_value___closed__0));
v___x_3281_ = l_mkPanicMessageWithDecl(v___x_3280_, v___x_3279_, v___x_3278_, v___x_3277_, v___x_3276_);
return v___x_3281_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0(lean_object* v_xs_3282_, lean_object* v_lctx_3283_, lean_object* v___x_3284_, uint8_t v_isLambda_3285_, uint8_t v_usedLetOnly_3286_, uint8_t v_generalizeNondepLet_3287_, lean_object* v_i_3288_, lean_object* v_x_3289_, lean_object* v_b_3290_){
_start:
{
lean_object* v_n_3292_; lean_object* v_ty_3293_; uint8_t v_bi_3294_; lean_object* v_x_3298_; lean_object* v___x_3299_; 
v_x_3298_ = lean_array_fget_borrowed(v_xs_3282_, v_i_3288_);
v___x_3299_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3283_, v_x_3298_);
if (lean_obj_tag(v___x_3299_) == 0)
{
lean_object* v___x_3300_; lean_object* v___x_3301_; 
lean_dec_ref(v_b_3290_);
v___x_3300_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3301_ = l_panic___redArg(v___x_3284_, v___x_3300_);
return v___x_3301_;
}
else
{
lean_object* v_val_3302_; 
v_val_3302_ = lean_ctor_get(v___x_3299_, 0);
lean_inc(v_val_3302_);
lean_dec_ref_known(v___x_3299_, 1);
if (lean_obj_tag(v_val_3302_) == 0)
{
lean_object* v_userName_3303_; lean_object* v_type_3304_; uint8_t v_bi_3305_; 
v_userName_3303_ = lean_ctor_get(v_val_3302_, 2);
lean_inc(v_userName_3303_);
v_type_3304_ = lean_ctor_get(v_val_3302_, 3);
lean_inc_ref(v_type_3304_);
v_bi_3305_ = lean_ctor_get_uint8(v_val_3302_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3302_, 4);
v_n_3292_ = v_userName_3303_;
v_ty_3293_ = v_type_3304_;
v_bi_3294_ = v_bi_3305_;
goto v___jp_3291_;
}
else
{
lean_object* v_userName_3306_; lean_object* v_type_3307_; lean_object* v_value_3308_; uint8_t v_nondep_3309_; uint8_t v___y_3315_; 
v_userName_3306_ = lean_ctor_get(v_val_3302_, 2);
lean_inc(v_userName_3306_);
v_type_3307_ = lean_ctor_get(v_val_3302_, 3);
lean_inc_ref(v_type_3307_);
v_value_3308_ = lean_ctor_get(v_val_3302_, 4);
lean_inc_ref(v_value_3308_);
v_nondep_3309_ = lean_ctor_get_uint8(v_val_3302_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3302_, 5);
if (v_nondep_3309_ == 0)
{
v___y_3315_ = v_nondep_3309_;
goto v___jp_3314_;
}
else
{
if (v_generalizeNondepLet_3287_ == 0)
{
v___y_3315_ = v_generalizeNondepLet_3287_;
goto v___jp_3314_;
}
else
{
uint8_t v___x_3320_; 
lean_dec_ref(v_value_3308_);
v___x_3320_ = 0;
v_n_3292_ = v_userName_3306_;
v_ty_3293_ = v_type_3307_;
v_bi_3294_ = v___x_3320_;
goto v___jp_3291_;
}
}
v___jp_3310_:
{
lean_object* v_ty_3311_; lean_object* v_val_3312_; lean_object* v___x_3313_; 
v_ty_3311_ = lean_expr_abstract_range(v_type_3307_, v_i_3288_, v_xs_3282_);
lean_dec_ref(v_type_3307_);
v_val_3312_ = lean_expr_abstract_range(v_value_3308_, v_i_3288_, v_xs_3282_);
lean_dec_ref(v_value_3308_);
v___x_3313_ = l_Lean_Expr_letE___override(v_userName_3306_, v_ty_3311_, v_val_3312_, v_b_3290_, v_nondep_3309_);
return v___x_3313_;
}
v___jp_3314_:
{
if (v_usedLetOnly_3286_ == 0)
{
goto v___jp_3310_;
}
else
{
if (v___y_3315_ == 0)
{
lean_object* v___x_3316_; uint8_t v___x_3317_; 
v___x_3316_ = lean_unsigned_to_nat(0u);
v___x_3317_ = lean_expr_has_loose_bvar(v_b_3290_, v___x_3316_);
if (v___x_3317_ == 0)
{
lean_object* v___x_3318_; lean_object* v___x_3319_; 
lean_dec_ref(v_value_3308_);
lean_dec_ref(v_type_3307_);
lean_dec(v_userName_3306_);
v___x_3318_ = lean_unsigned_to_nat(1u);
v___x_3319_ = lean_expr_lower_loose_bvars(v_b_3290_, v___x_3318_, v___x_3318_);
lean_dec_ref(v_b_3290_);
return v___x_3319_;
}
else
{
goto v___jp_3310_;
}
}
else
{
goto v___jp_3310_;
}
}
}
}
}
v___jp_3291_:
{
lean_object* v_ty_3295_; 
v_ty_3295_ = lean_expr_abstract_range(v_ty_3293_, v_i_3288_, v_xs_3282_);
lean_dec_ref(v_ty_3293_);
if (v_isLambda_3285_ == 0)
{
lean_object* v___x_3296_; 
v___x_3296_ = l_Lean_mkForall(v_n_3292_, v_bi_3294_, v_ty_3295_, v_b_3290_);
return v___x_3296_;
}
else
{
lean_object* v___x_3297_; 
v___x_3297_ = l_Lean_mkLambda(v_n_3292_, v_bi_3294_, v_ty_3295_, v_b_3290_);
return v___x_3297_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___lam__0___boxed(lean_object* v_xs_3321_, lean_object* v_lctx_3322_, lean_object* v___x_3323_, lean_object* v_isLambda_3324_, lean_object* v_usedLetOnly_3325_, lean_object* v_generalizeNondepLet_3326_, lean_object* v_i_3327_, lean_object* v_x_3328_, lean_object* v_b_3329_){
_start:
{
uint8_t v_isLambda_boxed_3330_; uint8_t v_usedLetOnly_boxed_3331_; uint8_t v_generalizeNondepLet_boxed_3332_; lean_object* v_res_3333_; 
v_isLambda_boxed_3330_ = lean_unbox(v_isLambda_3324_);
v_usedLetOnly_boxed_3331_ = lean_unbox(v_usedLetOnly_3325_);
v_generalizeNondepLet_boxed_3332_ = lean_unbox(v_generalizeNondepLet_3326_);
v_res_3333_ = l_Lean_LocalContext_mkBinding___lam__0(v_xs_3321_, v_lctx_3322_, v___x_3323_, v_isLambda_boxed_3330_, v_usedLetOnly_boxed_3331_, v_generalizeNondepLet_boxed_3332_, v_i_3327_, v_x_3328_, v_b_3329_);
lean_dec(v_i_3327_);
lean_dec_ref(v___x_3323_);
lean_dec_ref(v_lctx_3322_);
lean_dec_ref(v_xs_3321_);
return v_res_3333_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding(uint8_t v_isLambda_3334_, lean_object* v_lctx_3335_, lean_object* v_xs_3336_, lean_object* v_b_3337_, uint8_t v_usedLetOnly_3338_, uint8_t v_generalizeNondepLet_3339_){
_start:
{
lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___f_3344_; lean_object* v_b_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; 
v___x_3340_ = l_Lean_instInhabitedExpr;
v___x_3341_ = lean_box(v_isLambda_3334_);
v___x_3342_ = lean_box(v_usedLetOnly_3338_);
v___x_3343_ = lean_box(v_generalizeNondepLet_3339_);
lean_inc_ref(v_xs_3336_);
v___f_3344_ = lean_alloc_closure((void*)(l_Lean_LocalContext_mkBinding___lam__0___boxed), 9, 6);
lean_closure_set(v___f_3344_, 0, v_xs_3336_);
lean_closure_set(v___f_3344_, 1, v_lctx_3335_);
lean_closure_set(v___f_3344_, 2, v___x_3340_);
lean_closure_set(v___f_3344_, 3, v___x_3341_);
lean_closure_set(v___f_3344_, 4, v___x_3342_);
lean_closure_set(v___f_3344_, 5, v___x_3343_);
v_b_3345_ = lean_expr_abstract(v_b_3337_, v_xs_3336_);
v___x_3346_ = lean_array_get_size(v_xs_3336_);
lean_dec_ref(v_xs_3336_);
v___x_3347_ = l_Nat_foldRev___redArg(v___x_3346_, v___f_3344_, v_b_3345_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkBinding___boxed(lean_object* v_isLambda_3348_, lean_object* v_lctx_3349_, lean_object* v_xs_3350_, lean_object* v_b_3351_, lean_object* v_usedLetOnly_3352_, lean_object* v_generalizeNondepLet_3353_){
_start:
{
uint8_t v_isLambda_boxed_3354_; uint8_t v_usedLetOnly_boxed_3355_; uint8_t v_generalizeNondepLet_boxed_3356_; lean_object* v_res_3357_; 
v_isLambda_boxed_3354_ = lean_unbox(v_isLambda_3348_);
v_usedLetOnly_boxed_3355_ = lean_unbox(v_usedLetOnly_3352_);
v_generalizeNondepLet_boxed_3356_ = lean_unbox(v_generalizeNondepLet_3353_);
v_res_3357_ = l_Lean_LocalContext_mkBinding(v_isLambda_boxed_3354_, v_lctx_3349_, v_xs_3350_, v_b_3351_, v_usedLetOnly_boxed_3355_, v_generalizeNondepLet_boxed_3356_);
lean_dec_ref(v_b_3351_);
return v_res_3357_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(lean_object* v_xs_3358_, lean_object* v_lctx_3359_, uint8_t v_usedLetOnly_3360_, uint8_t v_generalizeNondepLet_3361_, lean_object* v_x_3362_, lean_object* v_x_3363_){
_start:
{
lean_object* v_zero_3364_; uint8_t v_isZero_3365_; 
v_zero_3364_ = lean_unsigned_to_nat(0u);
v_isZero_3365_ = lean_nat_dec_eq(v_x_3362_, v_zero_3364_);
if (v_isZero_3365_ == 1)
{
lean_dec(v_x_3362_);
return v_x_3363_;
}
else
{
lean_object* v_one_3366_; lean_object* v_n_3367_; lean_object* v_n_3369_; lean_object* v_ty_3370_; uint8_t v_bi_3371_; lean_object* v_x_3375_; lean_object* v___x_3376_; 
v_one_3366_ = lean_unsigned_to_nat(1u);
v_n_3367_ = lean_nat_sub(v_x_3362_, v_one_3366_);
lean_dec(v_x_3362_);
v_x_3375_ = lean_array_fget_borrowed(v_xs_3358_, v_n_3367_);
v___x_3376_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3359_, v_x_3375_);
if (lean_obj_tag(v___x_3376_) == 0)
{
lean_object* v___x_3377_; lean_object* v___x_3378_; 
lean_dec_ref(v_x_3363_);
v___x_3377_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3378_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3377_);
v_x_3362_ = v_n_3367_;
v_x_3363_ = v___x_3378_;
goto _start;
}
else
{
lean_object* v_val_3380_; 
v_val_3380_ = lean_ctor_get(v___x_3376_, 0);
lean_inc(v_val_3380_);
lean_dec_ref_known(v___x_3376_, 1);
if (lean_obj_tag(v_val_3380_) == 0)
{
lean_object* v_userName_3381_; lean_object* v_type_3382_; uint8_t v_bi_3383_; 
v_userName_3381_ = lean_ctor_get(v_val_3380_, 2);
lean_inc(v_userName_3381_);
v_type_3382_ = lean_ctor_get(v_val_3380_, 3);
lean_inc_ref(v_type_3382_);
v_bi_3383_ = lean_ctor_get_uint8(v_val_3380_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3380_, 4);
v_n_3369_ = v_userName_3381_;
v_ty_3370_ = v_type_3382_;
v_bi_3371_ = v_bi_3383_;
goto v___jp_3368_;
}
else
{
lean_object* v_userName_3384_; lean_object* v_type_3385_; lean_object* v_value_3386_; uint8_t v_nondep_3387_; uint8_t v___y_3394_; 
v_userName_3384_ = lean_ctor_get(v_val_3380_, 2);
lean_inc(v_userName_3384_);
v_type_3385_ = lean_ctor_get(v_val_3380_, 3);
lean_inc_ref(v_type_3385_);
v_value_3386_ = lean_ctor_get(v_val_3380_, 4);
lean_inc_ref(v_value_3386_);
v_nondep_3387_ = lean_ctor_get_uint8(v_val_3380_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3380_, 5);
if (v_nondep_3387_ == 0)
{
v___y_3394_ = v_nondep_3387_;
goto v___jp_3393_;
}
else
{
if (v_generalizeNondepLet_3361_ == 0)
{
v___y_3394_ = v_generalizeNondepLet_3361_;
goto v___jp_3393_;
}
else
{
uint8_t v___x_3398_; 
lean_dec_ref(v_value_3386_);
v___x_3398_ = 0;
v_n_3369_ = v_userName_3384_;
v_ty_3370_ = v_type_3385_;
v_bi_3371_ = v___x_3398_;
goto v___jp_3368_;
}
}
v___jp_3388_:
{
lean_object* v_ty_3389_; lean_object* v_val_3390_; lean_object* v___x_3391_; 
v_ty_3389_ = lean_expr_abstract_range(v_type_3385_, v_n_3367_, v_xs_3358_);
lean_dec_ref(v_type_3385_);
v_val_3390_ = lean_expr_abstract_range(v_value_3386_, v_n_3367_, v_xs_3358_);
lean_dec_ref(v_value_3386_);
v___x_3391_ = l_Lean_Expr_letE___override(v_userName_3384_, v_ty_3389_, v_val_3390_, v_x_3363_, v_nondep_3387_);
v_x_3362_ = v_n_3367_;
v_x_3363_ = v___x_3391_;
goto _start;
}
v___jp_3393_:
{
if (v_usedLetOnly_3360_ == 0)
{
goto v___jp_3388_;
}
else
{
if (v___y_3394_ == 0)
{
uint8_t v___x_3395_; 
v___x_3395_ = lean_expr_has_loose_bvar(v_x_3363_, v_zero_3364_);
if (v___x_3395_ == 0)
{
lean_object* v___x_3396_; 
lean_dec_ref(v_value_3386_);
lean_dec_ref(v_type_3385_);
lean_dec(v_userName_3384_);
v___x_3396_ = lean_expr_lower_loose_bvars(v_x_3363_, v_one_3366_, v_one_3366_);
lean_dec_ref(v_x_3363_);
v_x_3362_ = v_n_3367_;
v_x_3363_ = v___x_3396_;
goto _start;
}
else
{
goto v___jp_3388_;
}
}
else
{
goto v___jp_3388_;
}
}
}
}
}
v___jp_3368_:
{
lean_object* v_ty_3372_; lean_object* v___x_3373_; 
v_ty_3372_ = lean_expr_abstract_range(v_ty_3370_, v_n_3367_, v_xs_3358_);
lean_dec_ref(v_ty_3370_);
v___x_3373_ = l_Lean_mkLambda(v_n_3369_, v_bi_3371_, v_ty_3372_, v_x_3363_);
v_x_3362_ = v_n_3367_;
v_x_3363_ = v___x_3373_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0___boxed(lean_object* v_xs_3399_, lean_object* v_lctx_3400_, lean_object* v_usedLetOnly_3401_, lean_object* v_generalizeNondepLet_3402_, lean_object* v_x_3403_, lean_object* v_x_3404_){
_start:
{
uint8_t v_usedLetOnly_boxed_3405_; uint8_t v_generalizeNondepLet_boxed_3406_; lean_object* v_res_3407_; 
v_usedLetOnly_boxed_3405_ = lean_unbox(v_usedLetOnly_3401_);
v_generalizeNondepLet_boxed_3406_ = lean_unbox(v_generalizeNondepLet_3402_);
v_res_3407_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3399_, v_lctx_3400_, v_usedLetOnly_boxed_3405_, v_generalizeNondepLet_boxed_3406_, v_x_3403_, v_x_3404_);
lean_dec_ref(v_lctx_3400_);
lean_dec_ref(v_xs_3399_);
return v_res_3407_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(lean_object* v_xs_3408_, lean_object* v_lctx_3409_, uint8_t v_usedLetOnly_3410_, uint8_t v_generalizeNondepLet_3411_, lean_object* v_x_3412_, lean_object* v_x_3413_){
_start:
{
lean_object* v_zero_3414_; uint8_t v_isZero_3415_; 
v_zero_3414_ = lean_unsigned_to_nat(0u);
v_isZero_3415_ = lean_nat_dec_eq(v_x_3412_, v_zero_3414_);
if (v_isZero_3415_ == 1)
{
return v_x_3413_;
}
else
{
lean_object* v_one_3416_; lean_object* v_n_3417_; lean_object* v_n_3419_; lean_object* v_ty_3420_; uint8_t v_bi_3421_; lean_object* v_x_3425_; lean_object* v___x_3426_; 
v_one_3416_ = lean_unsigned_to_nat(1u);
v_n_3417_ = lean_nat_sub(v_x_3412_, v_one_3416_);
v_x_3425_ = lean_array_fget_borrowed(v_xs_3408_, v_n_3417_);
v___x_3426_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3409_, v_x_3425_);
if (lean_obj_tag(v___x_3426_) == 0)
{
lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; 
lean_dec_ref(v_x_3413_);
v___x_3427_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3428_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3427_);
v___x_3429_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3408_, v_lctx_3409_, v_usedLetOnly_3410_, v_generalizeNondepLet_3411_, v_n_3417_, v___x_3428_);
return v___x_3429_;
}
else
{
lean_object* v_val_3430_; 
v_val_3430_ = lean_ctor_get(v___x_3426_, 0);
lean_inc(v_val_3430_);
lean_dec_ref_known(v___x_3426_, 1);
if (lean_obj_tag(v_val_3430_) == 0)
{
lean_object* v_userName_3431_; lean_object* v_type_3432_; uint8_t v_bi_3433_; 
v_userName_3431_ = lean_ctor_get(v_val_3430_, 2);
lean_inc(v_userName_3431_);
v_type_3432_ = lean_ctor_get(v_val_3430_, 3);
lean_inc_ref(v_type_3432_);
v_bi_3433_ = lean_ctor_get_uint8(v_val_3430_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3430_, 4);
v_n_3419_ = v_userName_3431_;
v_ty_3420_ = v_type_3432_;
v_bi_3421_ = v_bi_3433_;
goto v___jp_3418_;
}
else
{
lean_object* v_userName_3434_; lean_object* v_type_3435_; lean_object* v_value_3436_; uint8_t v_nondep_3437_; uint8_t v___y_3444_; 
v_userName_3434_ = lean_ctor_get(v_val_3430_, 2);
lean_inc(v_userName_3434_);
v_type_3435_ = lean_ctor_get(v_val_3430_, 3);
lean_inc_ref(v_type_3435_);
v_value_3436_ = lean_ctor_get(v_val_3430_, 4);
lean_inc_ref(v_value_3436_);
v_nondep_3437_ = lean_ctor_get_uint8(v_val_3430_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3430_, 5);
if (v_nondep_3437_ == 0)
{
v___y_3444_ = v_nondep_3437_;
goto v___jp_3443_;
}
else
{
if (v_generalizeNondepLet_3411_ == 0)
{
v___y_3444_ = v_generalizeNondepLet_3411_;
goto v___jp_3443_;
}
else
{
uint8_t v___x_3448_; 
lean_dec_ref(v_value_3436_);
v___x_3448_ = 0;
v_n_3419_ = v_userName_3434_;
v_ty_3420_ = v_type_3435_;
v_bi_3421_ = v___x_3448_;
goto v___jp_3418_;
}
}
v___jp_3438_:
{
lean_object* v_ty_3439_; lean_object* v_val_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; 
v_ty_3439_ = lean_expr_abstract_range(v_type_3435_, v_n_3417_, v_xs_3408_);
lean_dec_ref(v_type_3435_);
v_val_3440_ = lean_expr_abstract_range(v_value_3436_, v_n_3417_, v_xs_3408_);
lean_dec_ref(v_value_3436_);
v___x_3441_ = l_Lean_Expr_letE___override(v_userName_3434_, v_ty_3439_, v_val_3440_, v_x_3413_, v_nondep_3437_);
v___x_3442_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3408_, v_lctx_3409_, v_usedLetOnly_3410_, v_generalizeNondepLet_3411_, v_n_3417_, v___x_3441_);
return v___x_3442_;
}
v___jp_3443_:
{
if (v_usedLetOnly_3410_ == 0)
{
goto v___jp_3438_;
}
else
{
if (v___y_3444_ == 0)
{
uint8_t v___x_3445_; 
v___x_3445_ = lean_expr_has_loose_bvar(v_x_3413_, v_zero_3414_);
if (v___x_3445_ == 0)
{
lean_object* v___x_3446_; lean_object* v___x_3447_; 
lean_dec_ref(v_value_3436_);
lean_dec_ref(v_type_3435_);
lean_dec(v_userName_3434_);
v___x_3446_ = lean_expr_lower_loose_bvars(v_x_3413_, v_one_3416_, v_one_3416_);
lean_dec_ref(v_x_3413_);
v___x_3447_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3408_, v_lctx_3409_, v_usedLetOnly_3410_, v_generalizeNondepLet_3411_, v_n_3417_, v___x_3446_);
return v___x_3447_;
}
else
{
goto v___jp_3438_;
}
}
else
{
goto v___jp_3438_;
}
}
}
}
}
v___jp_3418_:
{
lean_object* v_ty_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; 
v_ty_3422_ = lean_expr_abstract_range(v_ty_3420_, v_n_3417_, v_xs_3408_);
lean_dec_ref(v_ty_3420_);
v___x_3423_ = l_Lean_mkLambda(v_n_3419_, v_bi_3421_, v_ty_3422_, v_x_3413_);
v___x_3424_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0_spec__0(v_xs_3408_, v_lctx_3409_, v_usedLetOnly_3410_, v_generalizeNondepLet_3411_, v_n_3417_, v___x_3423_);
return v___x_3424_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0___boxed(lean_object* v_xs_3449_, lean_object* v_lctx_3450_, lean_object* v_usedLetOnly_3451_, lean_object* v_generalizeNondepLet_3452_, lean_object* v_x_3453_, lean_object* v_x_3454_){
_start:
{
uint8_t v_usedLetOnly_boxed_3455_; uint8_t v_generalizeNondepLet_boxed_3456_; lean_object* v_res_3457_; 
v_usedLetOnly_boxed_3455_ = lean_unbox(v_usedLetOnly_3451_);
v_generalizeNondepLet_boxed_3456_ = lean_unbox(v_generalizeNondepLet_3452_);
v_res_3457_ = l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(v_xs_3449_, v_lctx_3450_, v_usedLetOnly_boxed_3455_, v_generalizeNondepLet_boxed_3456_, v_x_3453_, v_x_3454_);
lean_dec(v_x_3453_);
lean_dec_ref(v_lctx_3450_);
lean_dec_ref(v_xs_3449_);
return v_res_3457_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda(lean_object* v_lctx_3458_, lean_object* v_xs_3459_, lean_object* v_b_3460_, uint8_t v_usedLetOnly_3461_, uint8_t v_generalizeNondepLet_3462_){
_start:
{
lean_object* v_b_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; 
v_b_3463_ = lean_expr_abstract(v_b_3460_, v_xs_3459_);
v___x_3464_ = lean_array_get_size(v_xs_3459_);
v___x_3465_ = l_Nat_foldRev___at___00Lean_LocalContext_mkLambda_spec__0(v_xs_3459_, v_lctx_3458_, v_usedLetOnly_3461_, v_generalizeNondepLet_3462_, v___x_3464_, v_b_3463_);
return v___x_3465_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkLambda___boxed(lean_object* v_lctx_3466_, lean_object* v_xs_3467_, lean_object* v_b_3468_, lean_object* v_usedLetOnly_3469_, lean_object* v_generalizeNondepLet_3470_){
_start:
{
uint8_t v_usedLetOnly_boxed_3471_; uint8_t v_generalizeNondepLet_boxed_3472_; lean_object* v_res_3473_; 
v_usedLetOnly_boxed_3471_ = lean_unbox(v_usedLetOnly_3469_);
v_generalizeNondepLet_boxed_3472_ = lean_unbox(v_generalizeNondepLet_3470_);
v_res_3473_ = l_Lean_LocalContext_mkLambda(v_lctx_3466_, v_xs_3467_, v_b_3468_, v_usedLetOnly_boxed_3471_, v_generalizeNondepLet_boxed_3472_);
lean_dec_ref(v_b_3468_);
lean_dec_ref(v_xs_3467_);
lean_dec_ref(v_lctx_3466_);
return v_res_3473_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(lean_object* v_xs_3474_, lean_object* v_lctx_3475_, uint8_t v_usedLetOnly_3476_, uint8_t v_generalizeNondepLet_3477_, lean_object* v_x_3478_, lean_object* v_x_3479_){
_start:
{
lean_object* v_zero_3480_; uint8_t v_isZero_3481_; 
v_zero_3480_ = lean_unsigned_to_nat(0u);
v_isZero_3481_ = lean_nat_dec_eq(v_x_3478_, v_zero_3480_);
if (v_isZero_3481_ == 1)
{
lean_dec(v_x_3478_);
return v_x_3479_;
}
else
{
lean_object* v_one_3482_; lean_object* v_n_3483_; lean_object* v_n_3485_; lean_object* v_ty_3486_; uint8_t v_bi_3487_; lean_object* v_x_3491_; lean_object* v___x_3492_; 
v_one_3482_ = lean_unsigned_to_nat(1u);
v_n_3483_ = lean_nat_sub(v_x_3478_, v_one_3482_);
lean_dec(v_x_3478_);
v_x_3491_ = lean_array_fget_borrowed(v_xs_3474_, v_n_3483_);
v___x_3492_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3475_, v_x_3491_);
if (lean_obj_tag(v___x_3492_) == 0)
{
lean_object* v___x_3493_; lean_object* v___x_3494_; 
lean_dec_ref(v_x_3479_);
v___x_3493_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3494_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3493_);
v_x_3478_ = v_n_3483_;
v_x_3479_ = v___x_3494_;
goto _start;
}
else
{
lean_object* v_val_3496_; 
v_val_3496_ = lean_ctor_get(v___x_3492_, 0);
lean_inc(v_val_3496_);
lean_dec_ref_known(v___x_3492_, 1);
if (lean_obj_tag(v_val_3496_) == 0)
{
lean_object* v_userName_3497_; lean_object* v_type_3498_; uint8_t v_bi_3499_; 
v_userName_3497_ = lean_ctor_get(v_val_3496_, 2);
lean_inc(v_userName_3497_);
v_type_3498_ = lean_ctor_get(v_val_3496_, 3);
lean_inc_ref(v_type_3498_);
v_bi_3499_ = lean_ctor_get_uint8(v_val_3496_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3496_, 4);
v_n_3485_ = v_userName_3497_;
v_ty_3486_ = v_type_3498_;
v_bi_3487_ = v_bi_3499_;
goto v___jp_3484_;
}
else
{
lean_object* v_userName_3500_; lean_object* v_type_3501_; lean_object* v_value_3502_; uint8_t v_nondep_3503_; uint8_t v___y_3510_; 
v_userName_3500_ = lean_ctor_get(v_val_3496_, 2);
lean_inc(v_userName_3500_);
v_type_3501_ = lean_ctor_get(v_val_3496_, 3);
lean_inc_ref(v_type_3501_);
v_value_3502_ = lean_ctor_get(v_val_3496_, 4);
lean_inc_ref(v_value_3502_);
v_nondep_3503_ = lean_ctor_get_uint8(v_val_3496_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3496_, 5);
if (v_nondep_3503_ == 0)
{
v___y_3510_ = v_nondep_3503_;
goto v___jp_3509_;
}
else
{
if (v_generalizeNondepLet_3477_ == 0)
{
v___y_3510_ = v_generalizeNondepLet_3477_;
goto v___jp_3509_;
}
else
{
uint8_t v___x_3514_; 
lean_dec_ref(v_value_3502_);
v___x_3514_ = 0;
v_n_3485_ = v_userName_3500_;
v_ty_3486_ = v_type_3501_;
v_bi_3487_ = v___x_3514_;
goto v___jp_3484_;
}
}
v___jp_3504_:
{
lean_object* v_ty_3505_; lean_object* v_val_3506_; lean_object* v___x_3507_; 
v_ty_3505_ = lean_expr_abstract_range(v_type_3501_, v_n_3483_, v_xs_3474_);
lean_dec_ref(v_type_3501_);
v_val_3506_ = lean_expr_abstract_range(v_value_3502_, v_n_3483_, v_xs_3474_);
lean_dec_ref(v_value_3502_);
v___x_3507_ = l_Lean_Expr_letE___override(v_userName_3500_, v_ty_3505_, v_val_3506_, v_x_3479_, v_nondep_3503_);
v_x_3478_ = v_n_3483_;
v_x_3479_ = v___x_3507_;
goto _start;
}
v___jp_3509_:
{
if (v_usedLetOnly_3476_ == 0)
{
goto v___jp_3504_;
}
else
{
if (v___y_3510_ == 0)
{
uint8_t v___x_3511_; 
v___x_3511_ = lean_expr_has_loose_bvar(v_x_3479_, v_zero_3480_);
if (v___x_3511_ == 0)
{
lean_object* v___x_3512_; 
lean_dec_ref(v_value_3502_);
lean_dec_ref(v_type_3501_);
lean_dec(v_userName_3500_);
v___x_3512_ = lean_expr_lower_loose_bvars(v_x_3479_, v_one_3482_, v_one_3482_);
lean_dec_ref(v_x_3479_);
v_x_3478_ = v_n_3483_;
v_x_3479_ = v___x_3512_;
goto _start;
}
else
{
goto v___jp_3504_;
}
}
else
{
goto v___jp_3504_;
}
}
}
}
}
v___jp_3484_:
{
lean_object* v_ty_3488_; lean_object* v___x_3489_; 
v_ty_3488_ = lean_expr_abstract_range(v_ty_3486_, v_n_3483_, v_xs_3474_);
lean_dec_ref(v_ty_3486_);
v___x_3489_ = l_Lean_mkForall(v_n_3485_, v_bi_3487_, v_ty_3488_, v_x_3479_);
v_x_3478_ = v_n_3483_;
v_x_3479_ = v___x_3489_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0___boxed(lean_object* v_xs_3515_, lean_object* v_lctx_3516_, lean_object* v_usedLetOnly_3517_, lean_object* v_generalizeNondepLet_3518_, lean_object* v_x_3519_, lean_object* v_x_3520_){
_start:
{
uint8_t v_usedLetOnly_boxed_3521_; uint8_t v_generalizeNondepLet_boxed_3522_; lean_object* v_res_3523_; 
v_usedLetOnly_boxed_3521_ = lean_unbox(v_usedLetOnly_3517_);
v_generalizeNondepLet_boxed_3522_ = lean_unbox(v_generalizeNondepLet_3518_);
v_res_3523_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3515_, v_lctx_3516_, v_usedLetOnly_boxed_3521_, v_generalizeNondepLet_boxed_3522_, v_x_3519_, v_x_3520_);
lean_dec_ref(v_lctx_3516_);
lean_dec_ref(v_xs_3515_);
return v_res_3523_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(lean_object* v_xs_3524_, lean_object* v_lctx_3525_, uint8_t v_usedLetOnly_3526_, uint8_t v_generalizeNondepLet_3527_, lean_object* v_x_3528_, lean_object* v_x_3529_){
_start:
{
lean_object* v_zero_3530_; uint8_t v_isZero_3531_; 
v_zero_3530_ = lean_unsigned_to_nat(0u);
v_isZero_3531_ = lean_nat_dec_eq(v_x_3528_, v_zero_3530_);
if (v_isZero_3531_ == 1)
{
return v_x_3529_;
}
else
{
lean_object* v_one_3532_; lean_object* v_n_3533_; lean_object* v_n_3535_; lean_object* v_ty_3536_; uint8_t v_bi_3537_; lean_object* v_x_3541_; lean_object* v___x_3542_; 
v_one_3532_ = lean_unsigned_to_nat(1u);
v_n_3533_ = lean_nat_sub(v_x_3528_, v_one_3532_);
v_x_3541_ = lean_array_fget_borrowed(v_xs_3524_, v_n_3533_);
v___x_3542_ = l_Lean_LocalContext_findFVar_x3f(v_lctx_3525_, v_x_3541_);
if (lean_obj_tag(v___x_3542_) == 0)
{
lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; 
lean_dec_ref(v_x_3529_);
v___x_3543_ = lean_obj_once(&l_Lean_LocalContext_mkBinding___lam__0___closed__1, &l_Lean_LocalContext_mkBinding___lam__0___closed__1_once, _init_l_Lean_LocalContext_mkBinding___lam__0___closed__1);
v___x_3544_ = l_panic___at___00Lean_LocalDecl_value_spec__0(v___x_3543_);
v___x_3545_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3524_, v_lctx_3525_, v_usedLetOnly_3526_, v_generalizeNondepLet_3527_, v_n_3533_, v___x_3544_);
return v___x_3545_;
}
else
{
lean_object* v_val_3546_; 
v_val_3546_ = lean_ctor_get(v___x_3542_, 0);
lean_inc(v_val_3546_);
lean_dec_ref_known(v___x_3542_, 1);
if (lean_obj_tag(v_val_3546_) == 0)
{
lean_object* v_userName_3547_; lean_object* v_type_3548_; uint8_t v_bi_3549_; 
v_userName_3547_ = lean_ctor_get(v_val_3546_, 2);
lean_inc(v_userName_3547_);
v_type_3548_ = lean_ctor_get(v_val_3546_, 3);
lean_inc_ref(v_type_3548_);
v_bi_3549_ = lean_ctor_get_uint8(v_val_3546_, sizeof(void*)*4);
lean_dec_ref_known(v_val_3546_, 4);
v_n_3535_ = v_userName_3547_;
v_ty_3536_ = v_type_3548_;
v_bi_3537_ = v_bi_3549_;
goto v___jp_3534_;
}
else
{
lean_object* v_userName_3550_; lean_object* v_type_3551_; lean_object* v_value_3552_; uint8_t v_nondep_3553_; uint8_t v___y_3560_; 
v_userName_3550_ = lean_ctor_get(v_val_3546_, 2);
lean_inc(v_userName_3550_);
v_type_3551_ = lean_ctor_get(v_val_3546_, 3);
lean_inc_ref(v_type_3551_);
v_value_3552_ = lean_ctor_get(v_val_3546_, 4);
lean_inc_ref(v_value_3552_);
v_nondep_3553_ = lean_ctor_get_uint8(v_val_3546_, sizeof(void*)*5);
lean_dec_ref_known(v_val_3546_, 5);
if (v_nondep_3553_ == 0)
{
v___y_3560_ = v_nondep_3553_;
goto v___jp_3559_;
}
else
{
if (v_generalizeNondepLet_3527_ == 0)
{
v___y_3560_ = v_generalizeNondepLet_3527_;
goto v___jp_3559_;
}
else
{
uint8_t v___x_3564_; 
lean_dec_ref(v_value_3552_);
v___x_3564_ = 0;
v_n_3535_ = v_userName_3550_;
v_ty_3536_ = v_type_3551_;
v_bi_3537_ = v___x_3564_;
goto v___jp_3534_;
}
}
v___jp_3554_:
{
lean_object* v_ty_3555_; lean_object* v_val_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; 
v_ty_3555_ = lean_expr_abstract_range(v_type_3551_, v_n_3533_, v_xs_3524_);
lean_dec_ref(v_type_3551_);
v_val_3556_ = lean_expr_abstract_range(v_value_3552_, v_n_3533_, v_xs_3524_);
lean_dec_ref(v_value_3552_);
v___x_3557_ = l_Lean_Expr_letE___override(v_userName_3550_, v_ty_3555_, v_val_3556_, v_x_3529_, v_nondep_3553_);
v___x_3558_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3524_, v_lctx_3525_, v_usedLetOnly_3526_, v_generalizeNondepLet_3527_, v_n_3533_, v___x_3557_);
return v___x_3558_;
}
v___jp_3559_:
{
if (v_usedLetOnly_3526_ == 0)
{
goto v___jp_3554_;
}
else
{
if (v___y_3560_ == 0)
{
uint8_t v___x_3561_; 
v___x_3561_ = lean_expr_has_loose_bvar(v_x_3529_, v_zero_3530_);
if (v___x_3561_ == 0)
{
lean_object* v___x_3562_; lean_object* v___x_3563_; 
lean_dec_ref(v_value_3552_);
lean_dec_ref(v_type_3551_);
lean_dec(v_userName_3550_);
v___x_3562_ = lean_expr_lower_loose_bvars(v_x_3529_, v_one_3532_, v_one_3532_);
lean_dec_ref(v_x_3529_);
v___x_3563_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3524_, v_lctx_3525_, v_usedLetOnly_3526_, v_generalizeNondepLet_3527_, v_n_3533_, v___x_3562_);
return v___x_3563_;
}
else
{
goto v___jp_3554_;
}
}
else
{
goto v___jp_3554_;
}
}
}
}
}
v___jp_3534_:
{
lean_object* v_ty_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; 
v_ty_3538_ = lean_expr_abstract_range(v_ty_3536_, v_n_3533_, v_xs_3524_);
lean_dec_ref(v_ty_3536_);
v___x_3539_ = l_Lean_mkForall(v_n_3535_, v_bi_3537_, v_ty_3538_, v_x_3529_);
v___x_3540_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0_spec__0(v_xs_3524_, v_lctx_3525_, v_usedLetOnly_3526_, v_generalizeNondepLet_3527_, v_n_3533_, v___x_3539_);
return v___x_3540_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0___boxed(lean_object* v_xs_3565_, lean_object* v_lctx_3566_, lean_object* v_usedLetOnly_3567_, lean_object* v_generalizeNondepLet_3568_, lean_object* v_x_3569_, lean_object* v_x_3570_){
_start:
{
uint8_t v_usedLetOnly_boxed_3571_; uint8_t v_generalizeNondepLet_boxed_3572_; lean_object* v_res_3573_; 
v_usedLetOnly_boxed_3571_ = lean_unbox(v_usedLetOnly_3567_);
v_generalizeNondepLet_boxed_3572_ = lean_unbox(v_generalizeNondepLet_3568_);
v_res_3573_ = l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(v_xs_3565_, v_lctx_3566_, v_usedLetOnly_boxed_3571_, v_generalizeNondepLet_boxed_3572_, v_x_3569_, v_x_3570_);
lean_dec(v_x_3569_);
lean_dec_ref(v_lctx_3566_);
lean_dec_ref(v_xs_3565_);
return v_res_3573_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall(lean_object* v_lctx_3574_, lean_object* v_xs_3575_, lean_object* v_b_3576_, uint8_t v_usedLetOnly_3577_, uint8_t v_generalizeNondepLet_3578_){
_start:
{
lean_object* v_b_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; 
v_b_3579_ = lean_expr_abstract(v_b_3576_, v_xs_3575_);
v___x_3580_ = lean_array_get_size(v_xs_3575_);
v___x_3581_ = l_Nat_foldRev___at___00Lean_LocalContext_mkForall_spec__0(v_xs_3575_, v_lctx_3574_, v_usedLetOnly_3577_, v_generalizeNondepLet_3578_, v___x_3580_, v_b_3579_);
return v___x_3581_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_mkForall___boxed(lean_object* v_lctx_3582_, lean_object* v_xs_3583_, lean_object* v_b_3584_, lean_object* v_usedLetOnly_3585_, lean_object* v_generalizeNondepLet_3586_){
_start:
{
uint8_t v_usedLetOnly_boxed_3587_; uint8_t v_generalizeNondepLet_boxed_3588_; lean_object* v_res_3589_; 
v_usedLetOnly_boxed_3587_ = lean_unbox(v_usedLetOnly_3585_);
v_generalizeNondepLet_boxed_3588_ = lean_unbox(v_generalizeNondepLet_3586_);
v_res_3589_ = l_Lean_LocalContext_mkForall(v_lctx_3582_, v_xs_3583_, v_b_3584_, v_usedLetOnly_boxed_3587_, v_generalizeNondepLet_boxed_3588_);
lean_dec_ref(v_b_3584_);
lean_dec_ref(v_xs_3583_);
lean_dec_ref(v_lctx_3582_);
return v_res_3589_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg___lam__0(lean_object* v_toPure_3590_, lean_object* v_p_3591_, lean_object* v_d_3592_){
_start:
{
if (lean_obj_tag(v_d_3592_) == 0)
{
uint8_t v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
lean_dec(v_p_3591_);
v___x_3593_ = 0;
v___x_3594_ = lean_box(v___x_3593_);
v___x_3595_ = lean_apply_2(v_toPure_3590_, lean_box(0), v___x_3594_);
return v___x_3595_;
}
else
{
lean_object* v_val_3596_; lean_object* v___x_3597_; 
lean_dec(v_toPure_3590_);
v_val_3596_ = lean_ctor_get(v_d_3592_, 0);
lean_inc(v_val_3596_);
lean_dec_ref_known(v_d_3592_, 1);
v___x_3597_ = lean_apply_1(v_p_3591_, v_val_3596_);
return v___x_3597_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM___redArg(lean_object* v_inst_3598_, lean_object* v_lctx_3599_, lean_object* v_p_3600_){
_start:
{
lean_object* v_toApplicative_3601_; lean_object* v_decls_3602_; lean_object* v_toPure_3603_; lean_object* v___f_3604_; lean_object* v___x_3605_; 
v_toApplicative_3601_ = lean_ctor_get(v_inst_3598_, 0);
v_decls_3602_ = lean_ctor_get(v_lctx_3599_, 1);
lean_inc_ref(v_decls_3602_);
lean_dec_ref(v_lctx_3599_);
v_toPure_3603_ = lean_ctor_get(v_toApplicative_3601_, 1);
lean_inc(v_toPure_3603_);
v___f_3604_ = lean_alloc_closure((void*)(l_Lean_LocalContext_anyM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3604_, 0, v_toPure_3603_);
lean_closure_set(v___f_3604_, 1, v_p_3600_);
v___x_3605_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3598_, v_decls_3602_, v___f_3604_);
return v___x_3605_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_anyM(lean_object* v_m_3606_, lean_object* v_inst_3607_, lean_object* v_lctx_3608_, lean_object* v_p_3609_){
_start:
{
lean_object* v_toApplicative_3610_; lean_object* v_decls_3611_; lean_object* v_toPure_3612_; lean_object* v___f_3613_; lean_object* v___x_3614_; 
v_toApplicative_3610_ = lean_ctor_get(v_inst_3607_, 0);
v_decls_3611_ = lean_ctor_get(v_lctx_3608_, 1);
lean_inc_ref(v_decls_3611_);
lean_dec_ref(v_lctx_3608_);
v_toPure_3612_ = lean_ctor_get(v_toApplicative_3610_, 1);
lean_inc(v_toPure_3612_);
v___f_3613_ = lean_alloc_closure((void*)(l_Lean_LocalContext_anyM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3613_, 0, v_toPure_3612_);
lean_closure_set(v___f_3613_, 1, v_p_3609_);
v___x_3614_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3607_, v_decls_3611_, v___f_3613_);
return v___x_3614_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0(lean_object* v_toPure_3615_, uint8_t v_b_3616_){
_start:
{
if (v_b_3616_ == 0)
{
uint8_t v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; 
v___x_3617_ = 1;
v___x_3618_ = lean_box(v___x_3617_);
v___x_3619_ = lean_apply_2(v_toPure_3615_, lean_box(0), v___x_3618_);
return v___x_3619_;
}
else
{
uint8_t v___x_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; 
v___x_3620_ = 0;
v___x_3621_ = lean_box(v___x_3620_);
v___x_3622_ = lean_apply_2(v_toPure_3615_, lean_box(0), v___x_3621_);
return v___x_3622_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__0___boxed(lean_object* v_toPure_3623_, lean_object* v_b_3624_){
_start:
{
uint8_t v_b_boxed_3625_; lean_object* v_res_3626_; 
v_b_boxed_3625_ = lean_unbox(v_b_3624_);
v_res_3626_ = l_Lean_LocalContext_allM___redArg___lam__0(v_toPure_3623_, v_b_boxed_3625_);
return v_res_3626_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg___lam__2(lean_object* v_toPure_3627_, lean_object* v_toBind_3628_, lean_object* v___f_3629_, lean_object* v_p_3630_, lean_object* v_v_3631_){
_start:
{
if (lean_obj_tag(v_v_3631_) == 0)
{
uint8_t v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; 
lean_dec(v_p_3630_);
v___x_3632_ = 1;
v___x_3633_ = lean_box(v___x_3632_);
v___x_3634_ = lean_apply_2(v_toPure_3627_, lean_box(0), v___x_3633_);
v___x_3635_ = lean_apply_4(v_toBind_3628_, lean_box(0), lean_box(0), v___x_3634_, v___f_3629_);
return v___x_3635_;
}
else
{
lean_object* v_val_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; 
lean_dec(v_toPure_3627_);
v_val_3636_ = lean_ctor_get(v_v_3631_, 0);
lean_inc(v_val_3636_);
lean_dec_ref_known(v_v_3631_, 1);
v___x_3637_ = lean_apply_1(v_p_3630_, v_val_3636_);
v___x_3638_ = lean_apply_4(v_toBind_3628_, lean_box(0), lean_box(0), v___x_3637_, v___f_3629_);
return v___x_3638_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM___redArg(lean_object* v_inst_3639_, lean_object* v_lctx_3640_, lean_object* v_p_3641_){
_start:
{
lean_object* v_toApplicative_3642_; lean_object* v_decls_3643_; lean_object* v_toBind_3644_; lean_object* v_toPure_3645_; lean_object* v___f_3646_; lean_object* v___f_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; 
v_toApplicative_3642_ = lean_ctor_get(v_inst_3639_, 0);
v_decls_3643_ = lean_ctor_get(v_lctx_3640_, 1);
lean_inc_ref(v_decls_3643_);
lean_dec_ref(v_lctx_3640_);
v_toBind_3644_ = lean_ctor_get(v_inst_3639_, 1);
lean_inc_n(v_toBind_3644_, 2);
v_toPure_3645_ = lean_ctor_get(v_toApplicative_3642_, 1);
lean_inc_n(v_toPure_3645_, 2);
v___f_3646_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3646_, 0, v_toPure_3645_);
lean_inc_ref(v___f_3646_);
v___f_3647_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3647_, 0, v_toPure_3645_);
lean_closure_set(v___f_3647_, 1, v_toBind_3644_);
lean_closure_set(v___f_3647_, 2, v___f_3646_);
lean_closure_set(v___f_3647_, 3, v_p_3641_);
v___x_3648_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3639_, v_decls_3643_, v___f_3647_);
v___x_3649_ = lean_apply_4(v_toBind_3644_, lean_box(0), lean_box(0), v___x_3648_, v___f_3646_);
return v___x_3649_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_allM(lean_object* v_m_3650_, lean_object* v_inst_3651_, lean_object* v_lctx_3652_, lean_object* v_p_3653_){
_start:
{
lean_object* v_toApplicative_3654_; lean_object* v_decls_3655_; lean_object* v_toBind_3656_; lean_object* v_toPure_3657_; lean_object* v___f_3658_; lean_object* v___f_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; 
v_toApplicative_3654_ = lean_ctor_get(v_inst_3651_, 0);
v_decls_3655_ = lean_ctor_get(v_lctx_3652_, 1);
lean_inc_ref(v_decls_3655_);
lean_dec_ref(v_lctx_3652_);
v_toBind_3656_ = lean_ctor_get(v_inst_3651_, 1);
lean_inc_n(v_toBind_3656_, 2);
v_toPure_3657_ = lean_ctor_get(v_toApplicative_3654_, 1);
lean_inc_n(v_toPure_3657_, 2);
v___f_3658_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3658_, 0, v_toPure_3657_);
lean_inc_ref(v___f_3658_);
v___f_3659_ = lean_alloc_closure((void*)(l_Lean_LocalContext_allM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_3659_, 0, v_toPure_3657_);
lean_closure_set(v___f_3659_, 1, v_toBind_3656_);
lean_closure_set(v___f_3659_, 2, v___f_3658_);
lean_closure_set(v___f_3659_, 3, v_p_3653_);
v___x_3660_ = l_Lean_PersistentArray_anyM___redArg(v_inst_3651_, v_decls_3655_, v___f_3659_);
v___x_3661_ = lean_apply_4(v_toBind_3656_, lean_box(0), lean_box(0), v___x_3660_, v___f_3658_);
return v___x_3661_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_any___lam__0(lean_object* v_p_3662_, lean_object* v_d_3663_){
_start:
{
if (lean_obj_tag(v_d_3663_) == 0)
{
uint8_t v___x_3664_; 
lean_dec_ref(v_p_3662_);
v___x_3664_ = 0;
return v___x_3664_;
}
else
{
lean_object* v_val_3665_; lean_object* v___x_3666_; uint8_t v___x_3667_; 
v_val_3665_ = lean_ctor_get(v_d_3663_, 0);
lean_inc(v_val_3665_);
lean_dec_ref_known(v_d_3663_, 1);
v___x_3666_ = lean_apply_1(v_p_3662_, v_val_3665_);
v___x_3667_ = lean_unbox(v___x_3666_);
return v___x_3667_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___lam__0___boxed(lean_object* v_p_3668_, lean_object* v_d_3669_){
_start:
{
uint8_t v_res_3670_; lean_object* v_r_3671_; 
v_res_3670_ = l_Lean_LocalContext_any___lam__0(v_p_3668_, v_d_3669_);
v_r_3671_ = lean_box(v_res_3670_);
return v_r_3671_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_any(lean_object* v_lctx_3672_, lean_object* v_p_3673_){
_start:
{
lean_object* v___x_3674_; lean_object* v_decls_3675_; lean_object* v___f_3676_; lean_object* v___x_3677_; uint8_t v___x_3678_; 
v___x_3674_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v_decls_3675_ = lean_ctor_get(v_lctx_3672_, 1);
lean_inc_ref(v_decls_3675_);
lean_dec_ref(v_lctx_3672_);
v___f_3676_ = lean_alloc_closure((void*)(l_Lean_LocalContext_any___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3676_, 0, v_p_3673_);
v___x_3677_ = l_Lean_PersistentArray_anyM___redArg(v___x_3674_, v_decls_3675_, v___f_3676_);
v___x_3678_ = lean_unbox(v___x_3677_);
lean_dec(v___x_3677_);
return v___x_3678_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_any___boxed(lean_object* v_lctx_3679_, lean_object* v_p_3680_){
_start:
{
uint8_t v_res_3681_; lean_object* v_r_3682_; 
v_res_3681_ = l_Lean_LocalContext_any(v_lctx_3679_, v_p_3680_);
v_r_3682_ = lean_box(v_res_3681_);
return v_r_3682_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_all___lam__0(lean_object* v_p_3683_, lean_object* v_v_3684_){
_start:
{
if (lean_obj_tag(v_v_3684_) == 0)
{
uint8_t v___x_3685_; 
lean_dec_ref(v_p_3683_);
v___x_3685_ = 0;
return v___x_3685_;
}
else
{
lean_object* v_val_3686_; lean_object* v___x_3687_; uint8_t v___x_3688_; 
v_val_3686_ = lean_ctor_get(v_v_3684_, 0);
lean_inc(v_val_3686_);
lean_dec_ref_known(v_v_3684_, 1);
v___x_3687_ = lean_apply_1(v_p_3683_, v_val_3686_);
v___x_3688_ = lean_unbox(v___x_3687_);
if (v___x_3688_ == 0)
{
uint8_t v___x_3689_; 
v___x_3689_ = 1;
return v___x_3689_;
}
else
{
uint8_t v___x_3690_; 
v___x_3690_ = 0;
return v___x_3690_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___lam__0___boxed(lean_object* v_p_3691_, lean_object* v_v_3692_){
_start:
{
uint8_t v_res_3693_; lean_object* v_r_3694_; 
v_res_3693_ = l_Lean_LocalContext_all___lam__0(v_p_3691_, v_v_3692_);
v_r_3694_ = lean_box(v_res_3693_);
return v_r_3694_;
}
}
LEAN_EXPORT uint8_t l_Lean_LocalContext_all(lean_object* v_lctx_3695_, lean_object* v_p_3696_){
_start:
{
lean_object* v___x_3697_; lean_object* v_decls_3698_; lean_object* v___f_3699_; lean_object* v___x_3700_; uint8_t v___x_3701_; 
v___x_3697_ = ((lean_object*)(l_Lean_LocalContext_foldl___redArg___closed__9));
v_decls_3698_ = lean_ctor_get(v_lctx_3695_, 1);
lean_inc_ref(v_decls_3698_);
lean_dec_ref(v_lctx_3695_);
v___f_3699_ = lean_alloc_closure((void*)(l_Lean_LocalContext_all___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3699_, 0, v_p_3696_);
v___x_3700_ = l_Lean_PersistentArray_anyM___redArg(v___x_3697_, v_decls_3698_, v___f_3699_);
v___x_3701_ = lean_unbox(v___x_3700_);
lean_dec(v___x_3700_);
if (v___x_3701_ == 0)
{
uint8_t v___x_3702_; 
v___x_3702_ = 1;
return v___x_3702_;
}
else
{
uint8_t v___x_3703_; 
v___x_3703_ = 0;
return v___x_3703_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_all___boxed(lean_object* v_lctx_3704_, lean_object* v_p_3705_){
_start:
{
uint8_t v_res_3706_; lean_object* v_r_3707_; 
v_res_3706_ = l_Lean_LocalContext_all(v_lctx_3704_, v_p_3705_);
v_r_3707_ = lean_box(v_res_3706_);
return v_r_3707_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(lean_object* v_i_3708_, lean_object* v_a_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_){
_start:
{
lean_object* v_zero_3712_; uint8_t v_isZero_3713_; 
v_zero_3712_ = lean_unsigned_to_nat(0u);
v_isZero_3713_ = lean_nat_dec_eq(v_i_3708_, v_zero_3712_);
if (v_isZero_3713_ == 1)
{
lean_object* v___x_3714_; lean_object* v___x_3715_; 
lean_dec(v_i_3708_);
v___x_3714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3714_, 0, v_a_3709_);
lean_ctor_set(v___x_3714_, 1, v___y_3710_);
v___x_3715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3715_, 0, v___x_3714_);
lean_ctor_set(v___x_3715_, 1, v___y_3711_);
return v___x_3715_;
}
else
{
lean_object* v_decls_3716_; lean_object* v_size_3717_; lean_object* v___x_3718_; lean_object* v_one_3719_; lean_object* v_n_3720_; lean_object* v___y_3722_; lean_object* v___y_3723_; lean_object* v___y_3724_; lean_object* v___y_3725_; lean_object* v___y_3729_; lean_object* v___y_3730_; lean_object* v___y_3737_; lean_object* v___y_3738_; uint8_t v___y_3739_; lean_object* v___y_3743_; lean_object* v___y_3744_; lean_object* v___y_3749_; uint8_t v___x_3753_; 
v_decls_3716_ = lean_ctor_get(v_a_3709_, 1);
v_size_3717_ = lean_ctor_get(v_decls_3716_, 2);
v___x_3718_ = lean_box(0);
v_one_3719_ = lean_unsigned_to_nat(1u);
v_n_3720_ = lean_nat_sub(v_i_3708_, v_one_3719_);
lean_dec(v_i_3708_);
v___x_3753_ = lean_nat_dec_lt(v_n_3720_, v_size_3717_);
if (v___x_3753_ == 0)
{
lean_object* v___x_3754_; 
v___x_3754_ = l_outOfBounds___redArg(v___x_3718_);
v___y_3749_ = v___x_3754_;
goto v___jp_3748_;
}
else
{
lean_object* v___x_3755_; 
v___x_3755_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3718_, v_decls_3716_, v_n_3720_);
v___y_3749_ = v___x_3755_;
goto v___jp_3748_;
}
v___jp_3721_:
{
lean_object* v___x_3726_; 
v___x_3726_ = l_Lean_LocalContext_setUserName(v_a_3709_, v___y_3725_, v___y_3724_);
lean_dec(v___y_3725_);
v_i_3708_ = v_n_3720_;
v_a_3709_ = v___x_3726_;
v___y_3710_ = v___y_3723_;
v___y_3711_ = v___y_3722_;
goto _start;
}
v___jp_3728_:
{
lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v_fst_3733_; lean_object* v_snd_3734_; lean_object* v_fvarId_3735_; 
lean_inc(v___y_3730_);
v___x_3731_ = l_Lean_NameSet_insert(v___y_3710_, v___y_3730_);
v___x_3732_ = l_Lean_sanitizeName(v___y_3730_, v___y_3711_);
v_fst_3733_ = lean_ctor_get(v___x_3732_, 0);
lean_inc(v_fst_3733_);
v_snd_3734_ = lean_ctor_get(v___x_3732_, 1);
lean_inc(v_snd_3734_);
lean_dec_ref(v___x_3732_);
v_fvarId_3735_ = lean_ctor_get(v___y_3729_, 1);
lean_inc(v_fvarId_3735_);
lean_dec_ref(v___y_3729_);
v___y_3722_ = v_snd_3734_;
v___y_3723_ = v___x_3731_;
v___y_3724_ = v_fst_3733_;
v___y_3725_ = v_fvarId_3735_;
goto v___jp_3721_;
}
v___jp_3736_:
{
if (v___y_3739_ == 0)
{
lean_object* v___x_3740_; 
lean_dec_ref(v___y_3737_);
v___x_3740_ = l_Lean_NameSet_insert(v___y_3710_, v___y_3738_);
v_i_3708_ = v_n_3720_;
v___y_3710_ = v___x_3740_;
goto _start;
}
else
{
v___y_3729_ = v___y_3737_;
v___y_3730_ = v___y_3738_;
goto v___jp_3728_;
}
}
v___jp_3742_:
{
uint8_t v___x_3745_; 
v___x_3745_ = l_Lean_Name_hasMacroScopes(v___y_3744_);
if (v___x_3745_ == 0)
{
lean_object* v_userName_3746_; uint8_t v___x_3747_; 
v_userName_3746_ = lean_ctor_get(v___y_3743_, 2);
v___x_3747_ = l_Lean_NameSet_contains(v___y_3710_, v_userName_3746_);
v___y_3737_ = v___y_3743_;
v___y_3738_ = v___y_3744_;
v___y_3739_ = v___x_3747_;
goto v___jp_3736_;
}
else
{
v___y_3729_ = v___y_3743_;
v___y_3730_ = v___y_3744_;
goto v___jp_3728_;
}
}
v___jp_3748_:
{
if (lean_obj_tag(v___y_3749_) == 0)
{
v_i_3708_ = v_n_3720_;
goto _start;
}
else
{
lean_object* v_val_3751_; lean_object* v_userName_3752_; 
v_val_3751_ = lean_ctor_get(v___y_3749_, 0);
lean_inc(v_val_3751_);
lean_dec_ref_known(v___y_3749_, 1);
v_userName_3752_ = lean_ctor_get(v_val_3751_, 2);
lean_inc(v_userName_3752_);
v___y_3743_ = v_val_3751_;
v___y_3744_ = v_userName_3752_;
goto v___jp_3742_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sanitizeNames(lean_object* v_lctx_3756_, lean_object* v_a_3757_){
_start:
{
lean_object* v_options_3758_; uint8_t v___x_3759_; 
v_options_3758_ = lean_ctor_get(v_a_3757_, 0);
v___x_3759_ = l_Lean_getSanitizeNames(v_options_3758_);
if (v___x_3759_ == 0)
{
lean_object* v___x_3760_; 
v___x_3760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3760_, 0, v_lctx_3756_);
lean_ctor_set(v___x_3760_, 1, v_a_3757_);
return v___x_3760_;
}
else
{
lean_object* v_decls_3761_; lean_object* v_size_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v_fst_3765_; lean_object* v_snd_3766_; lean_object* v_fst_3767_; lean_object* v___x_3769_; uint8_t v_isShared_3770_; uint8_t v_isSharedCheck_3774_; 
v_decls_3761_ = lean_ctor_get(v_lctx_3756_, 1);
v_size_3762_ = lean_ctor_get(v_decls_3761_, 2);
lean_inc(v_size_3762_);
v___x_3763_ = l_Lean_NameSet_empty;
v___x_3764_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(v_size_3762_, v_lctx_3756_, v___x_3763_, v_a_3757_);
v_fst_3765_ = lean_ctor_get(v___x_3764_, 0);
lean_inc(v_fst_3765_);
v_snd_3766_ = lean_ctor_get(v___x_3764_, 1);
lean_inc(v_snd_3766_);
lean_dec_ref(v___x_3764_);
v_fst_3767_ = lean_ctor_get(v_fst_3765_, 0);
v_isSharedCheck_3774_ = !lean_is_exclusive(v_fst_3765_);
if (v_isSharedCheck_3774_ == 0)
{
lean_object* v_unused_3775_; 
v_unused_3775_ = lean_ctor_get(v_fst_3765_, 1);
lean_dec(v_unused_3775_);
v___x_3769_ = v_fst_3765_;
v_isShared_3770_ = v_isSharedCheck_3774_;
goto v_resetjp_3768_;
}
else
{
lean_inc(v_fst_3767_);
lean_dec(v_fst_3765_);
v___x_3769_ = lean_box(0);
v_isShared_3770_ = v_isSharedCheck_3774_;
goto v_resetjp_3768_;
}
v_resetjp_3768_:
{
lean_object* v___x_3772_; 
if (v_isShared_3770_ == 0)
{
lean_ctor_set(v___x_3769_, 1, v_snd_3766_);
v___x_3772_ = v___x_3769_;
goto v_reusejp_3771_;
}
else
{
lean_object* v_reuseFailAlloc_3773_; 
v_reuseFailAlloc_3773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3773_, 0, v_fst_3767_);
lean_ctor_set(v_reuseFailAlloc_3773_, 1, v_snd_3766_);
v___x_3772_ = v_reuseFailAlloc_3773_;
goto v_reusejp_3771_;
}
v_reusejp_3771_:
{
return v___x_3772_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(lean_object* v_n_3776_, lean_object* v_i_3777_, lean_object* v_a_3778_, lean_object* v_a_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_){
_start:
{
lean_object* v___x_3782_; 
v___x_3782_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___redArg(v_i_3777_, v_a_3779_, v___y_3780_, v___y_3781_);
return v___x_3782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0___boxed(lean_object* v_n_3783_, lean_object* v_i_3784_, lean_object* v_a_3785_, lean_object* v_a_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_){
_start:
{
lean_object* v_res_3789_; 
v_res_3789_ = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_LocalContext_sanitizeNames_spec__0(v_n_3783_, v_i_3784_, v_a_3785_, v_a_3786_, v___y_3787_, v___y_3788_);
lean_dec(v_n_3783_);
return v_res_3789_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f(lean_object* v_lctx_3790_, lean_object* v_fvarId_3791_){
_start:
{
lean_object* v___y_3793_; lean_object* v___y_3794_; lean_object* v___y_3795_; lean_object* v___y_3800_; lean_object* v___y_3801_; lean_object* v___y_3802_; lean_object* v___x_3804_; 
v___x_3804_ = lean_local_ctx_find(v_lctx_3790_, v_fvarId_3791_);
if (lean_obj_tag(v___x_3804_) == 0)
{
lean_object* v___x_3805_; 
v___x_3805_ = lean_box(0);
return v___x_3805_;
}
else
{
lean_object* v_val_3806_; lean_object* v___y_3808_; lean_object* v_userName_3813_; 
v_val_3806_ = lean_ctor_get(v___x_3804_, 0);
lean_inc(v_val_3806_);
lean_dec_ref_known(v___x_3804_, 1);
v_userName_3813_ = lean_ctor_get(v_val_3806_, 2);
lean_inc(v_userName_3813_);
v___y_3808_ = v_userName_3813_;
goto v___jp_3807_;
v___jp_3807_:
{
lean_object* v___x_3809_; 
v___x_3809_ = l_Lean_LocalContext_findFromUserName_x3f(v_lctx_3790_, v___y_3808_);
if (lean_obj_tag(v___x_3809_) == 0)
{
lean_object* v___x_3810_; 
lean_dec(v___y_3808_);
lean_dec(v_val_3806_);
v___x_3810_ = lean_box(0);
return v___x_3810_;
}
else
{
lean_object* v_val_3811_; lean_object* v_fvarId_3812_; 
v_val_3811_ = lean_ctor_get(v___x_3809_, 0);
lean_inc(v_val_3811_);
lean_dec_ref_known(v___x_3809_, 1);
v_fvarId_3812_ = lean_ctor_get(v_val_3806_, 1);
lean_inc(v_fvarId_3812_);
lean_dec(v_val_3806_);
v___y_3800_ = v_val_3811_;
v___y_3801_ = v___y_3808_;
v___y_3802_ = v_fvarId_3812_;
goto v___jp_3799_;
}
}
}
v___jp_3792_:
{
uint8_t v___x_3796_; 
v___x_3796_ = l_Lean_instBEqFVarId_beq(v___y_3793_, v___y_3795_);
lean_dec(v___y_3795_);
lean_dec(v___y_3793_);
if (v___x_3796_ == 0)
{
lean_object* v___x_3797_; 
lean_dec(v___y_3794_);
v___x_3797_ = lean_box(0);
return v___x_3797_;
}
else
{
lean_object* v___x_3798_; 
v___x_3798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3798_, 0, v___y_3794_);
return v___x_3798_;
}
}
v___jp_3799_:
{
lean_object* v_fvarId_3803_; 
v_fvarId_3803_ = lean_ctor_get(v___y_3800_, 1);
lean_inc(v_fvarId_3803_);
lean_dec_ref(v___y_3800_);
v___y_3793_ = v___y_3802_;
v___y_3794_ = v___y_3801_;
v___y_3795_ = v_fvarId_3803_;
goto v___jp_3792_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_getRoundtrippingUserName_x3f___boxed(lean_object* v_lctx_3814_, lean_object* v_fvarId_3815_){
_start:
{
lean_object* v_res_3816_; 
v_res_3816_ = l_Lean_LocalContext_getRoundtrippingUserName_x3f(v_lctx_3814_, v_fvarId_3815_);
lean_dec(v_fvarId_3815_);
lean_dec_ref(v_lctx_3814_);
return v_res_3816_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(size_t v_sz_3817_, size_t v_i_3818_, lean_object* v_bs_3819_){
_start:
{
uint8_t v___x_3820_; 
v___x_3820_ = lean_usize_dec_lt(v_i_3818_, v_sz_3817_);
if (v___x_3820_ == 0)
{
return v_bs_3819_;
}
else
{
lean_object* v_v_3821_; lean_object* v_snd_3822_; lean_object* v___x_3823_; lean_object* v_bs_x27_3824_; size_t v___x_3825_; size_t v___x_3826_; lean_object* v___x_3827_; 
v_v_3821_ = lean_array_uget_borrowed(v_bs_3819_, v_i_3818_);
v_snd_3822_ = lean_ctor_get(v_v_3821_, 1);
lean_inc(v_snd_3822_);
v___x_3823_ = lean_unsigned_to_nat(0u);
v_bs_x27_3824_ = lean_array_uset(v_bs_3819_, v_i_3818_, v___x_3823_);
v___x_3825_ = ((size_t)1ULL);
v___x_3826_ = lean_usize_add(v_i_3818_, v___x_3825_);
v___x_3827_ = lean_array_uset(v_bs_x27_3824_, v_i_3818_, v_snd_3822_);
v_i_3818_ = v___x_3826_;
v_bs_3819_ = v___x_3827_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0___boxed(lean_object* v_sz_3829_, lean_object* v_i_3830_, lean_object* v_bs_3831_){
_start:
{
size_t v_sz_boxed_3832_; size_t v_i_boxed_3833_; lean_object* v_res_3834_; 
v_sz_boxed_3832_ = lean_unbox_usize(v_sz_3829_);
lean_dec(v_sz_3829_);
v_i_boxed_3833_ = lean_unbox_usize(v_i_3830_);
lean_dec(v_i_3830_);
v_res_3834_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(v_sz_boxed_3832_, v_i_boxed_3833_, v_bs_3831_);
return v_res_3834_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(lean_object* v_lctx_3835_, size_t v_sz_3836_, size_t v_i_3837_, lean_object* v_bs_3838_){
_start:
{
uint8_t v___x_3839_; 
v___x_3839_ = lean_usize_dec_lt(v_i_3837_, v_sz_3836_);
if (v___x_3839_ == 0)
{
return v_bs_3838_;
}
else
{
lean_object* v_fvarIdToDecl_3840_; lean_object* v_v_3841_; lean_object* v___x_3842_; lean_object* v_bs_x27_3843_; lean_object* v___y_3845_; lean_object* v___x_3850_; 
v_fvarIdToDecl_3840_ = lean_ctor_get(v_lctx_3835_, 0);
v_v_3841_ = lean_array_uget(v_bs_3838_, v_i_3837_);
v___x_3842_ = lean_unsigned_to_nat(0u);
v_bs_x27_3843_ = lean_array_uset(v_bs_3838_, v_i_3837_, v___x_3842_);
v___x_3850_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_LocalContext_find_x3f_spec__0___redArg(v_fvarIdToDecl_3840_, v_v_3841_);
if (lean_obj_tag(v___x_3850_) == 0)
{
lean_object* v___x_3851_; 
v___x_3851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3851_, 0, v___x_3842_);
lean_ctor_set(v___x_3851_, 1, v_v_3841_);
v___y_3845_ = v___x_3851_;
goto v___jp_3844_;
}
else
{
lean_object* v_val_3852_; lean_object* v_index_3853_; lean_object* v___x_3854_; 
v_val_3852_ = lean_ctor_get(v___x_3850_, 0);
lean_inc(v_val_3852_);
lean_dec_ref_known(v___x_3850_, 1);
v_index_3853_ = lean_ctor_get(v_val_3852_, 0);
lean_inc(v_index_3853_);
lean_dec(v_val_3852_);
v___x_3854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3854_, 0, v_index_3853_);
lean_ctor_set(v___x_3854_, 1, v_v_3841_);
v___y_3845_ = v___x_3854_;
goto v___jp_3844_;
}
v___jp_3844_:
{
size_t v___x_3846_; size_t v___x_3847_; lean_object* v___x_3848_; 
v___x_3846_ = ((size_t)1ULL);
v___x_3847_ = lean_usize_add(v_i_3837_, v___x_3846_);
v___x_3848_ = lean_array_uset(v_bs_x27_3843_, v_i_3837_, v___y_3845_);
v_i_3837_ = v___x_3847_;
v_bs_3838_ = v___x_3848_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1___boxed(lean_object* v_lctx_3855_, lean_object* v_sz_3856_, lean_object* v_i_3857_, lean_object* v_bs_3858_){
_start:
{
size_t v_sz_boxed_3859_; size_t v_i_boxed_3860_; lean_object* v_res_3861_; 
v_sz_boxed_3859_ = lean_unbox_usize(v_sz_3856_);
lean_dec(v_sz_3856_);
v_i_boxed_3860_ = lean_unbox_usize(v_i_3857_);
lean_dec(v_i_3857_);
v_res_3861_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(v_lctx_3855_, v_sz_boxed_3859_, v_i_boxed_3860_, v_bs_3858_);
lean_dec_ref(v_lctx_3855_);
return v_res_3861_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(lean_object* v_hi_3862_, lean_object* v_pivot_3863_, lean_object* v_as_3864_, lean_object* v_i_3865_, lean_object* v_k_3866_){
_start:
{
uint8_t v___x_3867_; 
v___x_3867_ = lean_nat_dec_lt(v_k_3866_, v_hi_3862_);
if (v___x_3867_ == 0)
{
lean_object* v___x_3868_; lean_object* v___x_3869_; 
lean_dec(v_k_3866_);
v___x_3868_ = lean_array_fswap(v_as_3864_, v_i_3865_, v_hi_3862_);
v___x_3869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3869_, 0, v_i_3865_);
lean_ctor_set(v___x_3869_, 1, v___x_3868_);
return v___x_3869_;
}
else
{
lean_object* v___x_3870_; lean_object* v_fst_3871_; lean_object* v_fst_3872_; uint8_t v___x_3873_; 
v___x_3870_ = lean_array_fget_borrowed(v_as_3864_, v_k_3866_);
v_fst_3871_ = lean_ctor_get(v___x_3870_, 0);
v_fst_3872_ = lean_ctor_get(v_pivot_3863_, 0);
v___x_3873_ = lean_nat_dec_lt(v_fst_3871_, v_fst_3872_);
if (v___x_3873_ == 0)
{
lean_object* v___x_3874_; lean_object* v___x_3875_; 
v___x_3874_ = lean_unsigned_to_nat(1u);
v___x_3875_ = lean_nat_add(v_k_3866_, v___x_3874_);
lean_dec(v_k_3866_);
v_k_3866_ = v___x_3875_;
goto _start;
}
else
{
lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; 
v___x_3877_ = lean_array_fswap(v_as_3864_, v_i_3865_, v_k_3866_);
v___x_3878_ = lean_unsigned_to_nat(1u);
v___x_3879_ = lean_nat_add(v_i_3865_, v___x_3878_);
lean_dec(v_i_3865_);
v___x_3880_ = lean_nat_add(v_k_3866_, v___x_3878_);
lean_dec(v_k_3866_);
v_as_3864_ = v___x_3877_;
v_i_3865_ = v___x_3879_;
v_k_3866_ = v___x_3880_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg___boxed(lean_object* v_hi_3882_, lean_object* v_pivot_3883_, lean_object* v_as_3884_, lean_object* v_i_3885_, lean_object* v_k_3886_){
_start:
{
lean_object* v_res_3887_; 
v_res_3887_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(v_hi_3882_, v_pivot_3883_, v_as_3884_, v_i_3885_, v_k_3886_);
lean_dec_ref(v_pivot_3883_);
lean_dec(v_hi_3882_);
return v_res_3887_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(lean_object* v_h_3888_, lean_object* v_i_3889_){
_start:
{
lean_object* v_fst_3890_; lean_object* v_fst_3891_; uint8_t v___x_3892_; 
v_fst_3890_ = lean_ctor_get(v_h_3888_, 0);
v_fst_3891_ = lean_ctor_get(v_i_3889_, 0);
v___x_3892_ = lean_nat_dec_lt(v_fst_3890_, v_fst_3891_);
return v___x_3892_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0___boxed(lean_object* v_h_3893_, lean_object* v_i_3894_){
_start:
{
uint8_t v_res_3895_; lean_object* v_r_3896_; 
v_res_3895_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v_h_3893_, v_i_3894_);
lean_dec_ref(v_i_3894_);
lean_dec_ref(v_h_3893_);
v_r_3896_ = lean_box(v_res_3895_);
return v_r_3896_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(lean_object* v_n_3897_, lean_object* v_as_3898_, lean_object* v_lo_3899_, lean_object* v_hi_3900_){
_start:
{
lean_object* v___y_3902_; uint8_t v___x_3912_; 
v___x_3912_ = lean_nat_dec_lt(v_lo_3899_, v_hi_3900_);
if (v___x_3912_ == 0)
{
lean_dec(v_lo_3899_);
return v_as_3898_;
}
else
{
lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v_mid_3915_; lean_object* v___y_3917_; lean_object* v___y_3923_; lean_object* v___x_3928_; lean_object* v___x_3929_; uint8_t v___x_3930_; 
v___x_3913_ = lean_nat_add(v_lo_3899_, v_hi_3900_);
v___x_3914_ = lean_unsigned_to_nat(1u);
v_mid_3915_ = lean_nat_shiftr(v___x_3913_, v___x_3914_);
lean_dec(v___x_3913_);
v___x_3928_ = lean_array_fget_borrowed(v_as_3898_, v_mid_3915_);
v___x_3929_ = lean_array_fget_borrowed(v_as_3898_, v_lo_3899_);
v___x_3930_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v___x_3928_, v___x_3929_);
if (v___x_3930_ == 0)
{
v___y_3923_ = v_as_3898_;
goto v___jp_3922_;
}
else
{
lean_object* v___x_3931_; 
v___x_3931_ = lean_array_fswap(v_as_3898_, v_lo_3899_, v_mid_3915_);
v___y_3923_ = v___x_3931_;
goto v___jp_3922_;
}
v___jp_3916_:
{
lean_object* v___x_3918_; lean_object* v___x_3919_; uint8_t v___x_3920_; 
v___x_3918_ = lean_array_fget_borrowed(v___y_3917_, v_mid_3915_);
v___x_3919_ = lean_array_fget_borrowed(v___y_3917_, v_hi_3900_);
v___x_3920_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v___x_3918_, v___x_3919_);
if (v___x_3920_ == 0)
{
lean_dec(v_mid_3915_);
v___y_3902_ = v___y_3917_;
goto v___jp_3901_;
}
else
{
lean_object* v___x_3921_; 
v___x_3921_ = lean_array_fswap(v___y_3917_, v_mid_3915_, v_hi_3900_);
lean_dec(v_mid_3915_);
v___y_3902_ = v___x_3921_;
goto v___jp_3901_;
}
}
v___jp_3922_:
{
lean_object* v___x_3924_; lean_object* v___x_3925_; uint8_t v___x_3926_; 
v___x_3924_ = lean_array_fget_borrowed(v___y_3923_, v_hi_3900_);
v___x_3925_ = lean_array_fget_borrowed(v___y_3923_, v_lo_3899_);
v___x_3926_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___lam__0(v___x_3924_, v___x_3925_);
if (v___x_3926_ == 0)
{
v___y_3917_ = v___y_3923_;
goto v___jp_3916_;
}
else
{
lean_object* v___x_3927_; 
v___x_3927_ = lean_array_fswap(v___y_3923_, v_lo_3899_, v_hi_3900_);
v___y_3917_ = v___x_3927_;
goto v___jp_3916_;
}
}
}
v___jp_3901_:
{
lean_object* v_pivot_3903_; lean_object* v___x_3904_; lean_object* v_fst_3905_; lean_object* v_snd_3906_; uint8_t v___x_3907_; 
v_pivot_3903_ = lean_array_fget(v___y_3902_, v_hi_3900_);
lean_inc_n(v_lo_3899_, 2);
v___x_3904_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(v_hi_3900_, v_pivot_3903_, v___y_3902_, v_lo_3899_, v_lo_3899_);
lean_dec(v_pivot_3903_);
v_fst_3905_ = lean_ctor_get(v___x_3904_, 0);
lean_inc(v_fst_3905_);
v_snd_3906_ = lean_ctor_get(v___x_3904_, 1);
lean_inc(v_snd_3906_);
lean_dec_ref(v___x_3904_);
v___x_3907_ = lean_nat_dec_le(v_hi_3900_, v_fst_3905_);
if (v___x_3907_ == 0)
{
lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; 
v___x_3908_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_n_3897_, v_snd_3906_, v_lo_3899_, v_fst_3905_);
v___x_3909_ = lean_unsigned_to_nat(1u);
v___x_3910_ = lean_nat_add(v_fst_3905_, v___x_3909_);
lean_dec(v_fst_3905_);
v_as_3898_ = v___x_3908_;
v_lo_3899_ = v___x_3910_;
goto _start;
}
else
{
lean_dec(v_fst_3905_);
lean_dec(v_lo_3899_);
return v_snd_3906_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg___boxed(lean_object* v_n_3932_, lean_object* v_as_3933_, lean_object* v_lo_3934_, lean_object* v_hi_3935_){
_start:
{
lean_object* v_res_3936_; 
v_res_3936_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_n_3932_, v_as_3933_, v_lo_3934_, v_hi_3935_);
lean_dec(v_hi_3935_);
lean_dec(v_n_3932_);
return v_res_3936_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder(lean_object* v_lctx_3937_, lean_object* v_hyps_3938_){
_start:
{
lean_object* v___y_3940_; size_t v_sz_3944_; size_t v___x_3945_; lean_object* v_hyps_3946_; lean_object* v___x_3947_; lean_object* v___y_3949_; lean_object* v___y_3950_; lean_object* v___x_3952_; uint8_t v___x_3953_; 
v_sz_3944_ = lean_array_size(v_hyps_3938_);
v___x_3945_ = ((size_t)0ULL);
v_hyps_3946_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__1(v_lctx_3937_, v_sz_3944_, v___x_3945_, v_hyps_3938_);
v___x_3947_ = lean_array_get_size(v_hyps_3946_);
v___x_3952_ = lean_unsigned_to_nat(0u);
v___x_3953_ = lean_nat_dec_eq(v___x_3947_, v___x_3952_);
if (v___x_3953_ == 0)
{
lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___y_3957_; uint8_t v___x_3959_; 
v___x_3954_ = lean_unsigned_to_nat(1u);
v___x_3955_ = lean_nat_sub(v___x_3947_, v___x_3954_);
v___x_3959_ = lean_nat_dec_le(v___x_3952_, v___x_3955_);
if (v___x_3959_ == 0)
{
lean_inc(v___x_3955_);
v___y_3957_ = v___x_3955_;
goto v___jp_3956_;
}
else
{
v___y_3957_ = v___x_3952_;
goto v___jp_3956_;
}
v___jp_3956_:
{
uint8_t v___x_3958_; 
v___x_3958_ = lean_nat_dec_le(v___y_3957_, v___x_3955_);
if (v___x_3958_ == 0)
{
lean_dec(v___x_3955_);
lean_inc(v___y_3957_);
v___y_3949_ = v___y_3957_;
v___y_3950_ = v___y_3957_;
goto v___jp_3948_;
}
else
{
v___y_3949_ = v___y_3957_;
v___y_3950_ = v___x_3955_;
goto v___jp_3948_;
}
}
}
else
{
v___y_3940_ = v_hyps_3946_;
goto v___jp_3939_;
}
v___jp_3939_:
{
size_t v_sz_3941_; size_t v___x_3942_; lean_object* v___x_3943_; 
v_sz_3941_ = lean_array_size(v___y_3940_);
v___x_3942_ = ((size_t)0ULL);
v___x_3943_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__0(v_sz_3941_, v___x_3942_, v___y_3940_);
return v___x_3943_;
}
v___jp_3948_:
{
lean_object* v___x_3951_; 
v___x_3951_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v___x_3947_, v_hyps_3946_, v___y_3949_, v___y_3950_);
lean_dec(v___y_3950_);
v___y_3940_ = v___x_3951_;
goto v___jp_3939_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_sortFVarsByContextOrder___boxed(lean_object* v_lctx_3960_, lean_object* v_hyps_3961_){
_start:
{
lean_object* v_res_3962_; 
v_res_3962_ = l_Lean_LocalContext_sortFVarsByContextOrder(v_lctx_3960_, v_hyps_3961_);
lean_dec_ref(v_lctx_3960_);
return v_res_3962_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(lean_object* v_n_3963_, lean_object* v_as_3964_, lean_object* v_lo_3965_, lean_object* v_hi_3966_, lean_object* v_w_3967_, lean_object* v_hlo_3968_, lean_object* v_hhi_3969_){
_start:
{
lean_object* v___x_3970_; 
v___x_3970_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___redArg(v_n_3963_, v_as_3964_, v_lo_3965_, v_hi_3966_);
return v___x_3970_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2___boxed(lean_object* v_n_3971_, lean_object* v_as_3972_, lean_object* v_lo_3973_, lean_object* v_hi_3974_, lean_object* v_w_3975_, lean_object* v_hlo_3976_, lean_object* v_hhi_3977_){
_start:
{
lean_object* v_res_3978_; 
v_res_3978_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2(v_n_3971_, v_as_3972_, v_lo_3973_, v_hi_3974_, v_w_3975_, v_hlo_3976_, v_hhi_3977_);
lean_dec(v_hi_3974_);
lean_dec(v_n_3971_);
return v_res_3978_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2(lean_object* v_n_3979_, lean_object* v_lo_3980_, lean_object* v_hi_3981_, lean_object* v_hhi_3982_, lean_object* v_pivot_3983_, lean_object* v_as_3984_, lean_object* v_i_3985_, lean_object* v_k_3986_, lean_object* v_ilo_3987_, lean_object* v_ik_3988_, lean_object* v_w_3989_){
_start:
{
lean_object* v___x_3990_; 
v___x_3990_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___redArg(v_hi_3981_, v_pivot_3983_, v_as_3984_, v_i_3985_, v_k_3986_);
return v___x_3990_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2___boxed(lean_object* v_n_3991_, lean_object* v_lo_3992_, lean_object* v_hi_3993_, lean_object* v_hhi_3994_, lean_object* v_pivot_3995_, lean_object* v_as_3996_, lean_object* v_i_3997_, lean_object* v_k_3998_, lean_object* v_ilo_3999_, lean_object* v_ik_4000_, lean_object* v_w_4001_){
_start:
{
lean_object* v_res_4002_; 
v_res_4002_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_LocalContext_sortFVarsByContextOrder_spec__2_spec__2(v_n_3991_, v_lo_3992_, v_hi_3993_, v_hhi_3994_, v_pivot_3995_, v_as_3996_, v_i_3997_, v_k_3998_, v_ilo_3999_, v_ik_4000_, v_w_4001_);
lean_dec_ref(v_pivot_3995_);
lean_dec(v_hi_3993_);
lean_dec(v_lo_3992_);
lean_dec(v_n_3991_);
return v_res_4002_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(lean_object* v_a_4003_, lean_object* v_x_4004_){
_start:
{
if (lean_obj_tag(v_x_4004_) == 0)
{
uint8_t v___x_4005_; 
v___x_4005_ = 0;
return v___x_4005_;
}
else
{
lean_object* v_key_4006_; lean_object* v_tail_4007_; uint8_t v___x_4008_; 
v_key_4006_ = lean_ctor_get(v_x_4004_, 0);
v_tail_4007_ = lean_ctor_get(v_x_4004_, 2);
v___x_4008_ = lean_name_eq(v_key_4006_, v_a_4003_);
if (v___x_4008_ == 0)
{
v_x_4004_ = v_tail_4007_;
goto _start;
}
else
{
return v___x_4008_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg___boxed(lean_object* v_a_4010_, lean_object* v_x_4011_){
_start:
{
uint8_t v_res_4012_; lean_object* v_r_4013_; 
v_res_4012_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4010_, v_x_4011_);
lean_dec(v_x_4011_);
lean_dec(v_a_4010_);
v_r_4013_ = lean_box(v_res_4012_);
return v_r_4013_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(lean_object* v_a_4014_, lean_object* v_x_4015_){
_start:
{
if (lean_obj_tag(v_x_4015_) == 0)
{
return v_x_4015_;
}
else
{
lean_object* v_key_4016_; lean_object* v_value_4017_; lean_object* v_tail_4018_; lean_object* v___x_4020_; uint8_t v_isShared_4021_; uint8_t v_isSharedCheck_4027_; 
v_key_4016_ = lean_ctor_get(v_x_4015_, 0);
v_value_4017_ = lean_ctor_get(v_x_4015_, 1);
v_tail_4018_ = lean_ctor_get(v_x_4015_, 2);
v_isSharedCheck_4027_ = !lean_is_exclusive(v_x_4015_);
if (v_isSharedCheck_4027_ == 0)
{
v___x_4020_ = v_x_4015_;
v_isShared_4021_ = v_isSharedCheck_4027_;
goto v_resetjp_4019_;
}
else
{
lean_inc(v_tail_4018_);
lean_inc(v_value_4017_);
lean_inc(v_key_4016_);
lean_dec(v_x_4015_);
v___x_4020_ = lean_box(0);
v_isShared_4021_ = v_isSharedCheck_4027_;
goto v_resetjp_4019_;
}
v_resetjp_4019_:
{
uint8_t v___x_4022_; 
v___x_4022_ = lean_name_eq(v_key_4016_, v_a_4014_);
if (v___x_4022_ == 0)
{
lean_object* v___x_4023_; lean_object* v___x_4025_; 
v___x_4023_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4014_, v_tail_4018_);
if (v_isShared_4021_ == 0)
{
lean_ctor_set(v___x_4020_, 2, v___x_4023_);
v___x_4025_ = v___x_4020_;
goto v_reusejp_4024_;
}
else
{
lean_object* v_reuseFailAlloc_4026_; 
v_reuseFailAlloc_4026_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4026_, 0, v_key_4016_);
lean_ctor_set(v_reuseFailAlloc_4026_, 1, v_value_4017_);
lean_ctor_set(v_reuseFailAlloc_4026_, 2, v___x_4023_);
v___x_4025_ = v_reuseFailAlloc_4026_;
goto v_reusejp_4024_;
}
v_reusejp_4024_:
{
return v___x_4025_;
}
}
else
{
lean_del_object(v___x_4020_);
lean_dec(v_value_4017_);
lean_dec(v_key_4016_);
return v_tail_4018_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg___boxed(lean_object* v_a_4028_, lean_object* v_x_4029_){
_start:
{
lean_object* v_res_4030_; 
v_res_4030_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4028_, v_x_4029_);
lean_dec(v_a_4028_);
return v_res_4030_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(lean_object* v_m_4031_, lean_object* v_a_4032_){
_start:
{
lean_object* v_size_4033_; lean_object* v_buckets_4034_; lean_object* v___x_4035_; uint64_t v___y_4037_; 
v_size_4033_ = lean_ctor_get(v_m_4031_, 0);
v_buckets_4034_ = lean_ctor_get(v_m_4031_, 1);
v___x_4035_ = lean_array_get_size(v_buckets_4034_);
if (lean_obj_tag(v_a_4032_) == 0)
{
uint64_t v___x_4066_; 
v___x_4066_ = 1723ULL;
v___y_4037_ = v___x_4066_;
goto v___jp_4036_;
}
else
{
uint64_t v_hash_4067_; 
v_hash_4067_ = lean_ctor_get_uint64(v_a_4032_, sizeof(void*)*2);
v___y_4037_ = v_hash_4067_;
goto v___jp_4036_;
}
v___jp_4036_:
{
uint64_t v___x_4038_; uint64_t v___x_4039_; uint64_t v_fold_4040_; uint64_t v___x_4041_; uint64_t v___x_4042_; uint64_t v___x_4043_; size_t v___x_4044_; size_t v___x_4045_; size_t v___x_4046_; size_t v___x_4047_; size_t v___x_4048_; lean_object* v_bkt_4049_; uint8_t v___x_4050_; 
v___x_4038_ = 32ULL;
v___x_4039_ = lean_uint64_shift_right(v___y_4037_, v___x_4038_);
v_fold_4040_ = lean_uint64_xor(v___y_4037_, v___x_4039_);
v___x_4041_ = 16ULL;
v___x_4042_ = lean_uint64_shift_right(v_fold_4040_, v___x_4041_);
v___x_4043_ = lean_uint64_xor(v_fold_4040_, v___x_4042_);
v___x_4044_ = lean_uint64_to_usize(v___x_4043_);
v___x_4045_ = lean_usize_of_nat(v___x_4035_);
v___x_4046_ = ((size_t)1ULL);
v___x_4047_ = lean_usize_sub(v___x_4045_, v___x_4046_);
v___x_4048_ = lean_usize_land(v___x_4044_, v___x_4047_);
v_bkt_4049_ = lean_array_uget_borrowed(v_buckets_4034_, v___x_4048_);
v___x_4050_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4032_, v_bkt_4049_);
if (v___x_4050_ == 0)
{
return v_m_4031_;
}
else
{
lean_object* v___x_4052_; uint8_t v_isShared_4053_; uint8_t v_isSharedCheck_4063_; 
lean_inc(v_bkt_4049_);
lean_inc_ref(v_buckets_4034_);
lean_inc(v_size_4033_);
v_isSharedCheck_4063_ = !lean_is_exclusive(v_m_4031_);
if (v_isSharedCheck_4063_ == 0)
{
lean_object* v_unused_4064_; lean_object* v_unused_4065_; 
v_unused_4064_ = lean_ctor_get(v_m_4031_, 1);
lean_dec(v_unused_4064_);
v_unused_4065_ = lean_ctor_get(v_m_4031_, 0);
lean_dec(v_unused_4065_);
v___x_4052_ = v_m_4031_;
v_isShared_4053_ = v_isSharedCheck_4063_;
goto v_resetjp_4051_;
}
else
{
lean_dec(v_m_4031_);
v___x_4052_ = lean_box(0);
v_isShared_4053_ = v_isSharedCheck_4063_;
goto v_resetjp_4051_;
}
v_resetjp_4051_:
{
lean_object* v___x_4054_; lean_object* v_buckets_x27_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4061_; 
v___x_4054_ = lean_box(0);
v_buckets_x27_4055_ = lean_array_uset(v_buckets_4034_, v___x_4048_, v___x_4054_);
v___x_4056_ = lean_unsigned_to_nat(1u);
v___x_4057_ = lean_nat_sub(v_size_4033_, v___x_4056_);
lean_dec(v_size_4033_);
v___x_4058_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4032_, v_bkt_4049_);
v___x_4059_ = lean_array_uset(v_buckets_x27_4055_, v___x_4048_, v___x_4058_);
if (v_isShared_4053_ == 0)
{
lean_ctor_set(v___x_4052_, 1, v___x_4059_);
lean_ctor_set(v___x_4052_, 0, v___x_4057_);
v___x_4061_ = v___x_4052_;
goto v_reusejp_4060_;
}
else
{
lean_object* v_reuseFailAlloc_4062_; 
v_reuseFailAlloc_4062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4062_, 0, v___x_4057_);
lean_ctor_set(v_reuseFailAlloc_4062_, 1, v___x_4059_);
v___x_4061_ = v_reuseFailAlloc_4062_;
goto v_reusejp_4060_;
}
v_reusejp_4060_:
{
return v___x_4061_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg___boxed(lean_object* v_m_4068_, lean_object* v_a_4069_){
_start:
{
lean_object* v_res_4070_; 
v_res_4070_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_m_4068_, v_a_4069_);
lean_dec(v_a_4069_);
return v_res_4070_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(lean_object* v_m_4071_, lean_object* v_a_4072_){
_start:
{
lean_object* v_buckets_4073_; lean_object* v___x_4074_; uint64_t v___y_4076_; 
v_buckets_4073_ = lean_ctor_get(v_m_4071_, 1);
v___x_4074_ = lean_array_get_size(v_buckets_4073_);
if (lean_obj_tag(v_a_4072_) == 0)
{
uint64_t v___x_4090_; 
v___x_4090_ = 1723ULL;
v___y_4076_ = v___x_4090_;
goto v___jp_4075_;
}
else
{
uint64_t v_hash_4091_; 
v_hash_4091_ = lean_ctor_get_uint64(v_a_4072_, sizeof(void*)*2);
v___y_4076_ = v_hash_4091_;
goto v___jp_4075_;
}
v___jp_4075_:
{
uint64_t v___x_4077_; uint64_t v___x_4078_; uint64_t v_fold_4079_; uint64_t v___x_4080_; uint64_t v___x_4081_; uint64_t v___x_4082_; size_t v___x_4083_; size_t v___x_4084_; size_t v___x_4085_; size_t v___x_4086_; size_t v___x_4087_; lean_object* v___x_4088_; uint8_t v___x_4089_; 
v___x_4077_ = 32ULL;
v___x_4078_ = lean_uint64_shift_right(v___y_4076_, v___x_4077_);
v_fold_4079_ = lean_uint64_xor(v___y_4076_, v___x_4078_);
v___x_4080_ = 16ULL;
v___x_4081_ = lean_uint64_shift_right(v_fold_4079_, v___x_4080_);
v___x_4082_ = lean_uint64_xor(v_fold_4079_, v___x_4081_);
v___x_4083_ = lean_uint64_to_usize(v___x_4082_);
v___x_4084_ = lean_usize_of_nat(v___x_4074_);
v___x_4085_ = ((size_t)1ULL);
v___x_4086_ = lean_usize_sub(v___x_4084_, v___x_4085_);
v___x_4087_ = lean_usize_land(v___x_4083_, v___x_4086_);
v___x_4088_ = lean_array_uget_borrowed(v_buckets_4073_, v___x_4087_);
v___x_4089_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4072_, v___x_4088_);
return v___x_4089_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg___boxed(lean_object* v_m_4092_, lean_object* v_a_4093_){
_start:
{
uint8_t v_res_4094_; lean_object* v_r_4095_; 
v_res_4094_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_m_4092_, v_a_4093_);
lean_dec(v_a_4093_);
lean_dec_ref(v_m_4092_);
v_r_4095_ = lean_box(v_res_4094_);
return v_r_4095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(lean_object* v_start_4096_, lean_object* v_as_4097_, size_t v_i_4098_, size_t v_stop_4099_, lean_object* v_b_4100_){
_start:
{
uint8_t v___x_4101_; 
v___x_4101_ = lean_usize_dec_eq(v_i_4098_, v_stop_4099_);
if (v___x_4101_ == 0)
{
size_t v___x_4102_; size_t v___x_4103_; lean_object* v___x_4104_; 
v___x_4102_ = ((size_t)1ULL);
v___x_4103_ = lean_usize_sub(v_i_4098_, v___x_4102_);
v___x_4104_ = lean_array_uget(v_as_4097_, v___x_4103_);
if (lean_obj_tag(v___x_4104_) == 0)
{
v_i_4098_ = v___x_4103_;
goto _start;
}
else
{
lean_object* v_val_4106_; lean_object* v___x_4108_; uint8_t v_isShared_4109_; uint8_t v_isSharedCheck_4140_; 
v_val_4106_ = lean_ctor_get(v___x_4104_, 0);
v_isSharedCheck_4140_ = !lean_is_exclusive(v___x_4104_);
if (v_isSharedCheck_4140_ == 0)
{
v___x_4108_ = v___x_4104_;
v_isShared_4109_ = v_isSharedCheck_4140_;
goto v_resetjp_4107_;
}
else
{
lean_inc(v_val_4106_);
lean_dec(v___x_4104_);
v___x_4108_ = lean_box(0);
v_isShared_4109_ = v_isSharedCheck_4140_;
goto v_resetjp_4107_;
}
v_resetjp_4107_:
{
lean_object* v_fst_4110_; lean_object* v_snd_4111_; lean_object* v___y_4113_; lean_object* v___y_4129_; lean_object* v_size_4135_; lean_object* v___x_4136_; uint8_t v___x_4137_; 
v_fst_4110_ = lean_ctor_get(v_b_4100_, 0);
v_snd_4111_ = lean_ctor_get(v_b_4100_, 1);
v_size_4135_ = lean_ctor_get(v_fst_4110_, 0);
v___x_4136_ = lean_unsigned_to_nat(0u);
v___x_4137_ = lean_nat_dec_eq(v_size_4135_, v___x_4136_);
if (v___x_4137_ == 0)
{
lean_object* v_index_4138_; 
v_index_4138_ = lean_ctor_get(v_val_4106_, 0);
lean_inc(v_index_4138_);
v___y_4129_ = v_index_4138_;
goto v___jp_4128_;
}
else
{
lean_object* v___x_4139_; 
lean_inc(v_snd_4111_);
lean_del_object(v___x_4108_);
lean_dec(v_val_4106_);
lean_dec_ref(v_b_4100_);
v___x_4139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4139_, 0, v_snd_4111_);
return v___x_4139_;
}
v___jp_4112_:
{
uint8_t v___x_4114_; 
v___x_4114_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_fst_4110_, v___y_4113_);
if (v___x_4114_ == 0)
{
lean_dec(v___y_4113_);
lean_dec(v_val_4106_);
v_i_4098_ = v___x_4103_;
goto _start;
}
else
{
lean_object* v___x_4117_; uint8_t v_isShared_4118_; uint8_t v_isSharedCheck_4125_; 
lean_inc(v_snd_4111_);
lean_inc(v_fst_4110_);
v_isSharedCheck_4125_ = !lean_is_exclusive(v_b_4100_);
if (v_isSharedCheck_4125_ == 0)
{
lean_object* v_unused_4126_; lean_object* v_unused_4127_; 
v_unused_4126_ = lean_ctor_get(v_b_4100_, 1);
lean_dec(v_unused_4126_);
v_unused_4127_ = lean_ctor_get(v_b_4100_, 0);
lean_dec(v_unused_4127_);
v___x_4117_ = v_b_4100_;
v_isShared_4118_ = v_isSharedCheck_4125_;
goto v_resetjp_4116_;
}
else
{
lean_dec(v_b_4100_);
v___x_4117_ = lean_box(0);
v_isShared_4118_ = v_isSharedCheck_4125_;
goto v_resetjp_4116_;
}
v_resetjp_4116_:
{
lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4122_; 
v___x_4119_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_fst_4110_, v___y_4113_);
lean_dec(v___y_4113_);
v___x_4120_ = lean_array_push(v_snd_4111_, v_val_4106_);
if (v_isShared_4118_ == 0)
{
lean_ctor_set(v___x_4117_, 1, v___x_4120_);
lean_ctor_set(v___x_4117_, 0, v___x_4119_);
v___x_4122_ = v___x_4117_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4124_; 
v_reuseFailAlloc_4124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4124_, 0, v___x_4119_);
lean_ctor_set(v_reuseFailAlloc_4124_, 1, v___x_4120_);
v___x_4122_ = v_reuseFailAlloc_4124_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
v_i_4098_ = v___x_4103_;
v_b_4100_ = v___x_4122_;
goto _start;
}
}
}
}
v___jp_4128_:
{
uint8_t v___x_4130_; 
v___x_4130_ = lean_nat_dec_lt(v___y_4129_, v_start_4096_);
lean_dec(v___y_4129_);
if (v___x_4130_ == 0)
{
lean_object* v_userName_4131_; 
lean_del_object(v___x_4108_);
v_userName_4131_ = lean_ctor_get(v_val_4106_, 2);
lean_inc(v_userName_4131_);
v___y_4113_ = v_userName_4131_;
goto v___jp_4112_;
}
else
{
lean_object* v___x_4133_; 
lean_inc(v_snd_4111_);
lean_dec(v_val_4106_);
lean_dec_ref(v_b_4100_);
if (v_isShared_4109_ == 0)
{
lean_ctor_set_tag(v___x_4108_, 0);
lean_ctor_set(v___x_4108_, 0, v_snd_4111_);
v___x_4133_ = v___x_4108_;
goto v_reusejp_4132_;
}
else
{
lean_object* v_reuseFailAlloc_4134_; 
v_reuseFailAlloc_4134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4134_, 0, v_snd_4111_);
v___x_4133_ = v_reuseFailAlloc_4134_;
goto v_reusejp_4132_;
}
v_reusejp_4132_:
{
return v___x_4133_;
}
}
}
}
}
}
else
{
lean_object* v___x_4141_; 
v___x_4141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4141_, 0, v_b_4100_);
return v___x_4141_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_start_4142_, lean_object* v_as_4143_, lean_object* v_i_4144_, lean_object* v_stop_4145_, lean_object* v_b_4146_){
_start:
{
size_t v_i_boxed_4147_; size_t v_stop_boxed_4148_; lean_object* v_res_4149_; 
v_i_boxed_4147_ = lean_unbox_usize(v_i_4144_);
lean_dec(v_i_4144_);
v_stop_boxed_4148_ = lean_unbox_usize(v_stop_4145_);
lean_dec(v_stop_4145_);
v_res_4149_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4142_, v_as_4143_, v_i_boxed_4147_, v_stop_boxed_4148_, v_b_4146_);
lean_dec_ref(v_as_4143_);
lean_dec(v_start_4142_);
return v_res_4149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(lean_object* v_start_4150_, lean_object* v_x_4151_, lean_object* v_x_4152_){
_start:
{
if (lean_obj_tag(v_x_4151_) == 0)
{
lean_object* v_cs_4153_; lean_object* v___x_4155_; uint8_t v_isShared_4156_; uint8_t v_isSharedCheck_4166_; 
v_cs_4153_ = lean_ctor_get(v_x_4151_, 0);
v_isSharedCheck_4166_ = !lean_is_exclusive(v_x_4151_);
if (v_isSharedCheck_4166_ == 0)
{
v___x_4155_ = v_x_4151_;
v_isShared_4156_ = v_isSharedCheck_4166_;
goto v_resetjp_4154_;
}
else
{
lean_inc(v_cs_4153_);
lean_dec(v_x_4151_);
v___x_4155_ = lean_box(0);
v_isShared_4156_ = v_isSharedCheck_4166_;
goto v_resetjp_4154_;
}
v_resetjp_4154_:
{
lean_object* v___x_4157_; lean_object* v___x_4158_; uint8_t v___x_4159_; 
v___x_4157_ = lean_array_get_size(v_cs_4153_);
v___x_4158_ = lean_unsigned_to_nat(0u);
v___x_4159_ = lean_nat_dec_lt(v___x_4158_, v___x_4157_);
if (v___x_4159_ == 0)
{
lean_object* v___x_4161_; 
lean_dec_ref(v_cs_4153_);
if (v_isShared_4156_ == 0)
{
lean_ctor_set_tag(v___x_4155_, 1);
lean_ctor_set(v___x_4155_, 0, v_x_4152_);
v___x_4161_ = v___x_4155_;
goto v_reusejp_4160_;
}
else
{
lean_object* v_reuseFailAlloc_4162_; 
v_reuseFailAlloc_4162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4162_, 0, v_x_4152_);
v___x_4161_ = v_reuseFailAlloc_4162_;
goto v_reusejp_4160_;
}
v_reusejp_4160_:
{
return v___x_4161_;
}
}
else
{
size_t v___x_4163_; size_t v___x_4164_; lean_object* v___x_4165_; 
lean_del_object(v___x_4155_);
v___x_4163_ = lean_usize_of_nat(v___x_4157_);
v___x_4164_ = ((size_t)0ULL);
v___x_4165_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4150_, v_cs_4153_, v___x_4163_, v___x_4164_, v_x_4152_);
lean_dec_ref(v_cs_4153_);
return v___x_4165_;
}
}
}
else
{
lean_object* v_vs_4167_; lean_object* v___x_4169_; uint8_t v_isShared_4170_; uint8_t v_isSharedCheck_4180_; 
v_vs_4167_ = lean_ctor_get(v_x_4151_, 0);
v_isSharedCheck_4180_ = !lean_is_exclusive(v_x_4151_);
if (v_isSharedCheck_4180_ == 0)
{
v___x_4169_ = v_x_4151_;
v_isShared_4170_ = v_isSharedCheck_4180_;
goto v_resetjp_4168_;
}
else
{
lean_inc(v_vs_4167_);
lean_dec(v_x_4151_);
v___x_4169_ = lean_box(0);
v_isShared_4170_ = v_isSharedCheck_4180_;
goto v_resetjp_4168_;
}
v_resetjp_4168_:
{
lean_object* v___x_4171_; lean_object* v___x_4172_; uint8_t v___x_4173_; 
v___x_4171_ = lean_array_get_size(v_vs_4167_);
v___x_4172_ = lean_unsigned_to_nat(0u);
v___x_4173_ = lean_nat_dec_lt(v___x_4172_, v___x_4171_);
if (v___x_4173_ == 0)
{
lean_object* v___x_4175_; 
lean_dec_ref(v_vs_4167_);
if (v_isShared_4170_ == 0)
{
lean_ctor_set(v___x_4169_, 0, v_x_4152_);
v___x_4175_ = v___x_4169_;
goto v_reusejp_4174_;
}
else
{
lean_object* v_reuseFailAlloc_4176_; 
v_reuseFailAlloc_4176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4176_, 0, v_x_4152_);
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
v___x_4179_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4150_, v_vs_4167_, v___x_4177_, v___x_4178_, v_x_4152_);
lean_dec_ref(v_vs_4167_);
return v___x_4179_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_start_4181_, lean_object* v_as_4182_, size_t v_i_4183_, size_t v_stop_4184_, lean_object* v_b_4185_){
_start:
{
uint8_t v___x_4186_; 
v___x_4186_ = lean_usize_dec_eq(v_i_4183_, v_stop_4184_);
if (v___x_4186_ == 0)
{
size_t v___x_4187_; size_t v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; 
v___x_4187_ = ((size_t)1ULL);
v___x_4188_ = lean_usize_sub(v_i_4183_, v___x_4187_);
v___x_4189_ = lean_array_uget_borrowed(v_as_4182_, v___x_4188_);
lean_inc(v___x_4189_);
v___x_4190_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4181_, v___x_4189_, v_b_4185_);
if (lean_obj_tag(v___x_4190_) == 0)
{
return v___x_4190_;
}
else
{
lean_object* v_a_4191_; 
v_a_4191_ = lean_ctor_get(v___x_4190_, 0);
lean_inc(v_a_4191_);
lean_dec_ref_known(v___x_4190_, 1);
v_i_4183_ = v___x_4188_;
v_b_4185_ = v_a_4191_;
goto _start;
}
}
else
{
lean_object* v___x_4193_; 
v___x_4193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4193_, 0, v_b_4185_);
return v___x_4193_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_start_4194_, lean_object* v_as_4195_, lean_object* v_i_4196_, lean_object* v_stop_4197_, lean_object* v_b_4198_){
_start:
{
size_t v_i_boxed_4199_; size_t v_stop_boxed_4200_; lean_object* v_res_4201_; 
v_i_boxed_4199_ = lean_unbox_usize(v_i_4196_);
lean_dec(v_i_4196_);
v_stop_boxed_4200_ = lean_unbox_usize(v_stop_4197_);
lean_dec(v_stop_4197_);
v_res_4201_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4194_, v_as_4195_, v_i_boxed_4199_, v_stop_boxed_4200_, v_b_4198_);
lean_dec_ref(v_as_4195_);
lean_dec(v_start_4194_);
return v_res_4201_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg___boxed(lean_object* v_start_4202_, lean_object* v_x_4203_, lean_object* v_x_4204_){
_start:
{
lean_object* v_res_4205_; 
v_res_4205_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4202_, v_x_4203_, v_x_4204_);
lean_dec(v_start_4202_);
return v_res_4205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(lean_object* v_start_4206_, lean_object* v_t_4207_, lean_object* v_init_4208_){
_start:
{
lean_object* v_root_4209_; lean_object* v_tail_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; uint8_t v___x_4213_; 
v_root_4209_ = lean_ctor_get(v_t_4207_, 0);
lean_inc_ref(v_root_4209_);
v_tail_4210_ = lean_ctor_get(v_t_4207_, 1);
lean_inc_ref(v_tail_4210_);
lean_dec_ref(v_t_4207_);
v___x_4211_ = lean_array_get_size(v_tail_4210_);
v___x_4212_ = lean_unsigned_to_nat(0u);
v___x_4213_ = lean_nat_dec_lt(v___x_4212_, v___x_4211_);
if (v___x_4213_ == 0)
{
lean_object* v___x_4214_; 
lean_dec_ref(v_tail_4210_);
v___x_4214_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4206_, v_root_4209_, v_init_4208_);
return v___x_4214_;
}
else
{
size_t v___x_4215_; size_t v___x_4216_; lean_object* v___x_4217_; 
v___x_4215_ = lean_usize_of_nat(v___x_4211_);
v___x_4216_ = ((size_t)0ULL);
v___x_4217_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4206_, v_tail_4210_, v___x_4215_, v___x_4216_, v_init_4208_);
lean_dec_ref(v_tail_4210_);
if (lean_obj_tag(v___x_4217_) == 0)
{
lean_dec_ref(v_root_4209_);
return v___x_4217_;
}
else
{
lean_object* v_a_4218_; lean_object* v___x_4219_; 
v_a_4218_ = lean_ctor_get(v___x_4217_, 0);
lean_inc(v_a_4218_);
lean_dec_ref_known(v___x_4217_, 1);
v___x_4219_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4206_, v_root_4209_, v_a_4218_);
return v___x_4219_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg___boxed(lean_object* v_start_4220_, lean_object* v_t_4221_, lean_object* v_init_4222_){
_start:
{
lean_object* v_res_4223_; 
v_res_4223_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4220_, v_t_4221_, v_init_4222_);
lean_dec(v_start_4220_);
return v_res_4223_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(lean_object* v_start_4224_, lean_object* v_lctx_4225_, lean_object* v_init_4226_){
_start:
{
lean_object* v_decls_4227_; lean_object* v___x_4228_; 
v_decls_4227_ = lean_ctor_get(v_lctx_4225_, 1);
lean_inc_ref(v_decls_4227_);
lean_dec_ref(v_lctx_4225_);
v___x_4228_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4224_, v_decls_4227_, v_init_4226_);
return v___x_4228_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg___boxed(lean_object* v_start_4229_, lean_object* v_lctx_4230_, lean_object* v_init_4231_){
_start:
{
lean_object* v_res_4232_; 
v_res_4232_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4229_, v_lctx_4230_, v_init_4231_);
lean_dec(v_start_4229_);
return v_res_4232_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___redArg(lean_object* v_lctx_4235_, lean_object* v_userNames_4236_, lean_object* v_start_4237_){
_start:
{
lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; 
v___x_4238_ = ((lean_object*)(l_Lean_LocalContext_findFromUserNames___redArg___closed__0));
v___x_4239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4239_, 0, v_userNames_4236_);
lean_ctor_set(v___x_4239_, 1, v___x_4238_);
v___x_4240_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4237_, v_lctx_4235_, v___x_4239_);
if (lean_obj_tag(v___x_4240_) == 0)
{
lean_object* v_a_4241_; lean_object* v___x_4242_; 
v_a_4241_ = lean_ctor_get(v___x_4240_, 0);
lean_inc(v_a_4241_);
lean_dec_ref_known(v___x_4240_, 1);
v___x_4242_ = l_Array_reverse___redArg(v_a_4241_);
return v___x_4242_;
}
else
{
lean_object* v_a_4243_; lean_object* v_snd_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; 
v_a_4243_ = lean_ctor_get(v___x_4240_, 0);
lean_inc(v_a_4243_);
lean_dec_ref_known(v___x_4240_, 1);
v_snd_4244_ = lean_ctor_get(v_a_4243_, 1);
lean_inc(v_snd_4244_);
lean_dec(v_a_4243_);
v___x_4245_ = l_Array_reverse___redArg(v_snd_4244_);
v___x_4246_ = l_Array_reverse___redArg(v___x_4245_);
return v___x_4246_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___redArg___boxed(lean_object* v_lctx_4247_, lean_object* v_userNames_4248_, lean_object* v_start_4249_){
_start:
{
lean_object* v_res_4250_; 
v_res_4250_ = l_Lean_LocalContext_findFromUserNames___redArg(v_lctx_4247_, v_userNames_4248_, v_start_4249_);
lean_dec(v_start_4249_);
return v_res_4250_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames(lean_object* v_00_u03b1_4251_, lean_object* v_lctx_4252_, lean_object* v_userNames_4253_, lean_object* v_start_4254_){
_start:
{
lean_object* v___x_4255_; 
v___x_4255_ = l_Lean_LocalContext_findFromUserNames___redArg(v_lctx_4252_, v_userNames_4253_, v_start_4254_);
return v___x_4255_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_findFromUserNames___boxed(lean_object* v_00_u03b1_4256_, lean_object* v_lctx_4257_, lean_object* v_userNames_4258_, lean_object* v_start_4259_){
_start:
{
lean_object* v_res_4260_; 
v_res_4260_ = l_Lean_LocalContext_findFromUserNames(v_00_u03b1_4256_, v_lctx_4257_, v_userNames_4258_, v_start_4259_);
lean_dec(v_start_4259_);
return v_res_4260_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0(lean_object* v_00_u03b2_4261_, lean_object* v_m_4262_, lean_object* v_a_4263_){
_start:
{
uint8_t v___x_4264_; 
v___x_4264_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___redArg(v_m_4262_, v_a_4263_);
return v___x_4264_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0___boxed(lean_object* v_00_u03b2_4265_, lean_object* v_m_4266_, lean_object* v_a_4267_){
_start:
{
uint8_t v_res_4268_; lean_object* v_r_4269_; 
v_res_4268_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0(v_00_u03b2_4265_, v_m_4266_, v_a_4267_);
lean_dec(v_a_4267_);
lean_dec_ref(v_m_4266_);
v_r_4269_ = lean_box(v_res_4268_);
return v_r_4269_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1(lean_object* v_00_u03b2_4270_, lean_object* v_m_4271_, lean_object* v_a_4272_){
_start:
{
lean_object* v___x_4273_; 
v___x_4273_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___redArg(v_m_4271_, v_a_4272_);
return v___x_4273_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1___boxed(lean_object* v_00_u03b2_4274_, lean_object* v_m_4275_, lean_object* v_a_4276_){
_start:
{
lean_object* v_res_4277_; 
v_res_4277_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1(v_00_u03b2_4274_, v_m_4275_, v_a_4276_);
lean_dec(v_a_4276_);
return v_res_4277_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2(lean_object* v_00_u03b1_4278_, lean_object* v_start_4279_, lean_object* v_lctx_4280_, lean_object* v_init_4281_){
_start:
{
lean_object* v___x_4282_; 
v___x_4282_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___redArg(v_start_4279_, v_lctx_4280_, v_init_4281_);
return v___x_4282_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2___boxed(lean_object* v_00_u03b1_4283_, lean_object* v_start_4284_, lean_object* v_lctx_4285_, lean_object* v_init_4286_){
_start:
{
lean_object* v_res_4287_; 
v_res_4287_ = l_Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2(v_00_u03b1_4283_, v_start_4284_, v_lctx_4285_, v_init_4286_);
lean_dec(v_start_4284_);
return v_res_4287_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0(lean_object* v_00_u03b2_4288_, lean_object* v_a_4289_, lean_object* v_x_4290_){
_start:
{
uint8_t v___x_4291_; 
v___x_4291_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___redArg(v_a_4289_, v_x_4290_);
return v___x_4291_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4292_, lean_object* v_a_4293_, lean_object* v_x_4294_){
_start:
{
uint8_t v_res_4295_; lean_object* v_r_4296_; 
v_res_4295_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_LocalContext_findFromUserNames_spec__0_spec__0(v_00_u03b2_4292_, v_a_4293_, v_x_4294_);
lean_dec(v_x_4294_);
lean_dec(v_a_4293_);
v_r_4296_ = lean_box(v_res_4295_);
return v_r_4296_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2(lean_object* v_00_u03b2_4297_, lean_object* v_a_4298_, lean_object* v_x_4299_){
_start:
{
lean_object* v___x_4300_; 
v___x_4300_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___redArg(v_a_4298_, v_x_4299_);
return v___x_4300_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2___boxed(lean_object* v_00_u03b2_4301_, lean_object* v_a_4302_, lean_object* v_x_4303_){
_start:
{
lean_object* v_res_4304_; 
v_res_4304_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_LocalContext_findFromUserNames_spec__1_spec__2(v_00_u03b2_4301_, v_a_4302_, v_x_4303_);
lean_dec(v_a_4302_);
return v_res_4304_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4(lean_object* v_00_u03b1_4305_, lean_object* v_start_4306_, lean_object* v_t_4307_, lean_object* v_init_4308_){
_start:
{
lean_object* v___x_4309_; 
v___x_4309_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___redArg(v_start_4306_, v_t_4307_, v_init_4308_);
return v___x_4309_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4___boxed(lean_object* v_00_u03b1_4310_, lean_object* v_start_4311_, lean_object* v_t_4312_, lean_object* v_init_4313_){
_start:
{
lean_object* v_res_4314_; 
v_res_4314_ = l_Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4(v_00_u03b1_4310_, v_start_4311_, v_t_4312_, v_init_4313_);
lean_dec(v_start_4311_);
return v_res_4314_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5(lean_object* v_00_u03b1_4315_, lean_object* v_start_4316_, lean_object* v_x_4317_, lean_object* v_x_4318_){
_start:
{
lean_object* v___x_4319_; 
v___x_4319_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___redArg(v_start_4316_, v_x_4317_, v_x_4318_);
return v___x_4319_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5___boxed(lean_object* v_00_u03b1_4320_, lean_object* v_start_4321_, lean_object* v_x_4322_, lean_object* v_x_4323_){
_start:
{
lean_object* v_res_4324_; 
v_res_4324_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5(v_00_u03b1_4320_, v_start_4321_, v_x_4322_, v_x_4323_);
lean_dec(v_start_4321_);
return v_res_4324_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6(lean_object* v_00_u03b1_4325_, lean_object* v_start_4326_, lean_object* v_as_4327_, size_t v_i_4328_, size_t v_stop_4329_, lean_object* v_b_4330_){
_start:
{
lean_object* v___x_4331_; 
v___x_4331_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___redArg(v_start_4326_, v_as_4327_, v_i_4328_, v_stop_4329_, v_b_4330_);
return v___x_4331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_4332_, lean_object* v_start_4333_, lean_object* v_as_4334_, lean_object* v_i_4335_, lean_object* v_stop_4336_, lean_object* v_b_4337_){
_start:
{
size_t v_i_boxed_4338_; size_t v_stop_boxed_4339_; lean_object* v_res_4340_; 
v_i_boxed_4338_ = lean_unbox_usize(v_i_4335_);
lean_dec(v_i_4335_);
v_stop_boxed_4339_ = lean_unbox_usize(v_stop_4336_);
lean_dec(v_stop_4336_);
v_res_4340_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__6(v_00_u03b1_4332_, v_start_4333_, v_as_4334_, v_i_boxed_4338_, v_stop_boxed_4339_, v_b_4337_);
lean_dec_ref(v_as_4334_);
lean_dec(v_start_4333_);
return v_res_4340_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6(lean_object* v_00_u03b1_4341_, lean_object* v_start_4342_, lean_object* v_as_4343_, size_t v_i_4344_, size_t v_stop_4345_, lean_object* v_b_4346_){
_start:
{
lean_object* v___x_4347_; 
v___x_4347_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___redArg(v_start_4342_, v_as_4343_, v_i_4344_, v_stop_4345_, v_b_4346_);
return v___x_4347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6___boxed(lean_object* v_00_u03b1_4348_, lean_object* v_start_4349_, lean_object* v_as_4350_, lean_object* v_i_4351_, lean_object* v_stop_4352_, lean_object* v_b_4353_){
_start:
{
size_t v_i_boxed_4354_; size_t v_stop_boxed_4355_; lean_object* v_res_4356_; 
v_i_boxed_4354_ = lean_unbox_usize(v_i_4351_);
lean_dec(v_i_4351_);
v_stop_boxed_4355_ = lean_unbox_usize(v_stop_4352_);
lean_dec(v_stop_4352_);
v_res_4356_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldrMAux___at___00Lean_PersistentArray_foldrM___at___00Lean_LocalContext_foldrM___at___00Lean_LocalContext_findFromUserNames_spec__2_spec__4_spec__5_spec__6(v_00_u03b1_4348_, v_start_4349_, v_as_4350_, v_i_boxed_4354_, v_stop_boxed_4355_, v_b_4353_);
lean_dec_ref(v_as_4350_);
lean_dec(v_start_4349_);
return v_res_4356_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLCtxOfMonadLift___redArg(lean_object* v_inst_4357_, lean_object* v_inst_4358_){
_start:
{
lean_object* v___x_4359_; 
v___x_4359_ = lean_apply_2(v_inst_4357_, lean_box(0), v_inst_4358_);
return v___x_4359_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadLCtxOfMonadLift(lean_object* v_m_4360_, lean_object* v_n_4361_, lean_object* v_inst_4362_, lean_object* v_inst_4363_){
_start:
{
lean_object* v___x_4364_; 
v___x_4364_ = lean_apply_2(v_inst_4362_, lean_box(0), v_inst_4363_);
return v___x_4364_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__0(lean_object* v_toPure_4365_, lean_object* v_d_x3f_4366_, lean_object* v_b_4367_){
_start:
{
if (lean_obj_tag(v_d_x3f_4366_) == 0)
{
lean_object* v___x_4368_; lean_object* v___x_4369_; 
v___x_4368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4368_, 0, v_b_4367_);
v___x_4369_ = lean_apply_2(v_toPure_4365_, lean_box(0), v___x_4368_);
return v___x_4369_;
}
else
{
lean_object* v_val_4370_; lean_object* v___x_4372_; uint8_t v_isShared_4373_; uint8_t v_isSharedCheck_4385_; 
v_val_4370_ = lean_ctor_get(v_d_x3f_4366_, 0);
v_isSharedCheck_4385_ = !lean_is_exclusive(v_d_x3f_4366_);
if (v_isSharedCheck_4385_ == 0)
{
v___x_4372_ = v_d_x3f_4366_;
v_isShared_4373_ = v_isSharedCheck_4385_;
goto v_resetjp_4371_;
}
else
{
lean_inc(v_val_4370_);
lean_dec(v_d_x3f_4366_);
v___x_4372_ = lean_box(0);
v_isShared_4373_ = v_isSharedCheck_4385_;
goto v_resetjp_4371_;
}
v_resetjp_4371_:
{
uint8_t v___x_4374_; 
v___x_4374_ = l_Lean_LocalDecl_isImplementationDetail(v_val_4370_);
if (v___x_4374_ == 0)
{
lean_object* v___x_4375_; lean_object* v___x_4376_; lean_object* v___x_4378_; 
v___x_4375_ = l_Lean_LocalDecl_toExpr(v_val_4370_);
v___x_4376_ = lean_array_push(v_b_4367_, v___x_4375_);
if (v_isShared_4373_ == 0)
{
lean_ctor_set(v___x_4372_, 0, v___x_4376_);
v___x_4378_ = v___x_4372_;
goto v_reusejp_4377_;
}
else
{
lean_object* v_reuseFailAlloc_4380_; 
v_reuseFailAlloc_4380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4380_, 0, v___x_4376_);
v___x_4378_ = v_reuseFailAlloc_4380_;
goto v_reusejp_4377_;
}
v_reusejp_4377_:
{
lean_object* v___x_4379_; 
v___x_4379_ = lean_apply_2(v_toPure_4365_, lean_box(0), v___x_4378_);
return v___x_4379_;
}
}
else
{
lean_object* v___x_4382_; 
lean_dec(v_val_4370_);
if (v_isShared_4373_ == 0)
{
lean_ctor_set(v___x_4372_, 0, v_b_4367_);
v___x_4382_ = v___x_4372_;
goto v_reusejp_4381_;
}
else
{
lean_object* v_reuseFailAlloc_4384_; 
v_reuseFailAlloc_4384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4384_, 0, v_b_4367_);
v___x_4382_ = v_reuseFailAlloc_4384_;
goto v_reusejp_4381_;
}
v_reusejp_4381_:
{
lean_object* v___x_4383_; 
v___x_4383_ = lean_apply_2(v_toPure_4365_, lean_box(0), v___x_4382_);
return v___x_4383_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__1(lean_object* v_toPure_4386_, lean_object* v_____s_4387_){
_start:
{
lean_object* v___x_4388_; 
v___x_4388_ = lean_apply_2(v_toPure_4386_, lean_box(0), v_____s_4387_);
return v___x_4388_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__2(lean_object* v_inst_4389_, lean_object* v_hs_4390_, lean_object* v___f_4391_, lean_object* v_toBind_4392_, lean_object* v___f_4393_, lean_object* v_____do__lift_4394_){
_start:
{
lean_object* v_decls_4395_; lean_object* v___x_4396_; lean_object* v___x_4397_; 
v_decls_4395_ = lean_ctor_get(v_____do__lift_4394_, 1);
v___x_4396_ = l_Lean_PersistentArray_forIn___redArg(v_inst_4389_, v_decls_4395_, v_hs_4390_, v___f_4391_);
v___x_4397_ = lean_apply_4(v_toBind_4392_, lean_box(0), lean_box(0), v___x_4396_, v___f_4393_);
return v___x_4397_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg___lam__2___boxed(lean_object* v_inst_4398_, lean_object* v_hs_4399_, lean_object* v___f_4400_, lean_object* v_toBind_4401_, lean_object* v___f_4402_, lean_object* v_____do__lift_4403_){
_start:
{
lean_object* v_res_4404_; 
v_res_4404_ = l_Lean_getLocalHyps___redArg___lam__2(v_inst_4398_, v_hs_4399_, v___f_4400_, v_toBind_4401_, v___f_4402_, v_____do__lift_4403_);
lean_dec_ref(v_____do__lift_4403_);
return v_res_4404_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___redArg(lean_object* v_inst_4407_, lean_object* v_inst_4408_){
_start:
{
lean_object* v_toApplicative_4409_; lean_object* v_toBind_4410_; lean_object* v_toPure_4411_; lean_object* v_hs_4412_; lean_object* v___f_4413_; lean_object* v___f_4414_; lean_object* v___f_4415_; lean_object* v___x_4416_; 
v_toApplicative_4409_ = lean_ctor_get(v_inst_4407_, 0);
v_toBind_4410_ = lean_ctor_get(v_inst_4407_, 1);
lean_inc_n(v_toBind_4410_, 2);
v_toPure_4411_ = lean_ctor_get(v_toApplicative_4409_, 1);
v_hs_4412_ = ((lean_object*)(l_Lean_getLocalHyps___redArg___closed__0));
lean_inc_n(v_toPure_4411_, 2);
v___f_4413_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4413_, 0, v_toPure_4411_);
v___f_4414_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4414_, 0, v_toPure_4411_);
v___f_4415_ = lean_alloc_closure((void*)(l_Lean_getLocalHyps___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_4415_, 0, v_inst_4407_);
lean_closure_set(v___f_4415_, 1, v_hs_4412_);
lean_closure_set(v___f_4415_, 2, v___f_4413_);
lean_closure_set(v___f_4415_, 3, v_toBind_4410_);
lean_closure_set(v___f_4415_, 4, v___f_4414_);
v___x_4416_ = lean_apply_4(v_toBind_4410_, lean_box(0), lean_box(0), v_inst_4408_, v___f_4415_);
return v___x_4416_;
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps(lean_object* v_m_4417_, lean_object* v_inst_4418_, lean_object* v_inst_4419_){
_start:
{
lean_object* v___x_4420_; 
v___x_4420_ = l_Lean_getLocalHyps___redArg(v_inst_4418_, v_inst_4419_);
return v___x_4420_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_replaceFVarId(lean_object* v_fvarId_4421_, lean_object* v_e_4422_, lean_object* v_d_4423_){
_start:
{
lean_object* v___y_4425_; lean_object* v_fvarId_4457_; 
v_fvarId_4457_ = lean_ctor_get(v_d_4423_, 1);
lean_inc(v_fvarId_4457_);
v___y_4425_ = v_fvarId_4457_;
goto v___jp_4424_;
v___jp_4424_:
{
uint8_t v___x_4426_; 
v___x_4426_ = l_Lean_instBEqFVarId_beq(v___y_4425_, v_fvarId_4421_);
lean_dec(v___y_4425_);
if (v___x_4426_ == 0)
{
if (lean_obj_tag(v_d_4423_) == 0)
{
lean_object* v_index_4427_; lean_object* v_fvarId_4428_; lean_object* v_userName_4429_; lean_object* v_type_4430_; uint8_t v_bi_4431_; uint8_t v_kind_4432_; lean_object* v___x_4434_; uint8_t v_isShared_4435_; uint8_t v_isSharedCheck_4440_; 
v_index_4427_ = lean_ctor_get(v_d_4423_, 0);
v_fvarId_4428_ = lean_ctor_get(v_d_4423_, 1);
v_userName_4429_ = lean_ctor_get(v_d_4423_, 2);
v_type_4430_ = lean_ctor_get(v_d_4423_, 3);
v_bi_4431_ = lean_ctor_get_uint8(v_d_4423_, sizeof(void*)*4);
v_kind_4432_ = lean_ctor_get_uint8(v_d_4423_, sizeof(void*)*4 + 1);
v_isSharedCheck_4440_ = !lean_is_exclusive(v_d_4423_);
if (v_isSharedCheck_4440_ == 0)
{
v___x_4434_ = v_d_4423_;
v_isShared_4435_ = v_isSharedCheck_4440_;
goto v_resetjp_4433_;
}
else
{
lean_inc(v_type_4430_);
lean_inc(v_userName_4429_);
lean_inc(v_fvarId_4428_);
lean_inc(v_index_4427_);
lean_dec(v_d_4423_);
v___x_4434_ = lean_box(0);
v_isShared_4435_ = v_isSharedCheck_4440_;
goto v_resetjp_4433_;
}
v_resetjp_4433_:
{
lean_object* v___x_4436_; lean_object* v___x_4438_; 
v___x_4436_ = l_Lean_Expr_replaceFVarId(v_type_4430_, v_fvarId_4421_, v_e_4422_);
lean_dec_ref(v_type_4430_);
if (v_isShared_4435_ == 0)
{
lean_ctor_set(v___x_4434_, 3, v___x_4436_);
v___x_4438_ = v___x_4434_;
goto v_reusejp_4437_;
}
else
{
lean_object* v_reuseFailAlloc_4439_; 
v_reuseFailAlloc_4439_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_4439_, 0, v_index_4427_);
lean_ctor_set(v_reuseFailAlloc_4439_, 1, v_fvarId_4428_);
lean_ctor_set(v_reuseFailAlloc_4439_, 2, v_userName_4429_);
lean_ctor_set(v_reuseFailAlloc_4439_, 3, v___x_4436_);
lean_ctor_set_uint8(v_reuseFailAlloc_4439_, sizeof(void*)*4, v_bi_4431_);
lean_ctor_set_uint8(v_reuseFailAlloc_4439_, sizeof(void*)*4 + 1, v_kind_4432_);
v___x_4438_ = v_reuseFailAlloc_4439_;
goto v_reusejp_4437_;
}
v_reusejp_4437_:
{
return v___x_4438_;
}
}
}
else
{
lean_object* v_index_4441_; lean_object* v_fvarId_4442_; lean_object* v_userName_4443_; lean_object* v_type_4444_; lean_object* v_value_4445_; uint8_t v_nondep_4446_; uint8_t v_kind_4447_; lean_object* v___x_4449_; uint8_t v_isShared_4450_; uint8_t v_isSharedCheck_4456_; 
v_index_4441_ = lean_ctor_get(v_d_4423_, 0);
v_fvarId_4442_ = lean_ctor_get(v_d_4423_, 1);
v_userName_4443_ = lean_ctor_get(v_d_4423_, 2);
v_type_4444_ = lean_ctor_get(v_d_4423_, 3);
v_value_4445_ = lean_ctor_get(v_d_4423_, 4);
v_nondep_4446_ = lean_ctor_get_uint8(v_d_4423_, sizeof(void*)*5);
v_kind_4447_ = lean_ctor_get_uint8(v_d_4423_, sizeof(void*)*5 + 1);
v_isSharedCheck_4456_ = !lean_is_exclusive(v_d_4423_);
if (v_isSharedCheck_4456_ == 0)
{
v___x_4449_ = v_d_4423_;
v_isShared_4450_ = v_isSharedCheck_4456_;
goto v_resetjp_4448_;
}
else
{
lean_inc(v_value_4445_);
lean_inc(v_type_4444_);
lean_inc(v_userName_4443_);
lean_inc(v_fvarId_4442_);
lean_inc(v_index_4441_);
lean_dec(v_d_4423_);
v___x_4449_ = lean_box(0);
v_isShared_4450_ = v_isSharedCheck_4456_;
goto v_resetjp_4448_;
}
v_resetjp_4448_:
{
lean_object* v___x_4451_; lean_object* v___x_4452_; lean_object* v___x_4454_; 
lean_inc(v_fvarId_4421_);
v___x_4451_ = l_Lean_Expr_replaceFVarId(v_type_4444_, v_fvarId_4421_, v_e_4422_);
lean_dec_ref(v_type_4444_);
v___x_4452_ = l_Lean_Expr_replaceFVarId(v_value_4445_, v_fvarId_4421_, v_e_4422_);
lean_dec_ref(v_value_4445_);
if (v_isShared_4450_ == 0)
{
lean_ctor_set(v___x_4449_, 4, v___x_4452_);
lean_ctor_set(v___x_4449_, 3, v___x_4451_);
v___x_4454_ = v___x_4449_;
goto v_reusejp_4453_;
}
else
{
lean_object* v_reuseFailAlloc_4455_; 
v_reuseFailAlloc_4455_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_4455_, 0, v_index_4441_);
lean_ctor_set(v_reuseFailAlloc_4455_, 1, v_fvarId_4442_);
lean_ctor_set(v_reuseFailAlloc_4455_, 2, v_userName_4443_);
lean_ctor_set(v_reuseFailAlloc_4455_, 3, v___x_4451_);
lean_ctor_set(v_reuseFailAlloc_4455_, 4, v___x_4452_);
lean_ctor_set_uint8(v_reuseFailAlloc_4455_, sizeof(void*)*5, v_nondep_4446_);
lean_ctor_set_uint8(v_reuseFailAlloc_4455_, sizeof(void*)*5 + 1, v_kind_4447_);
v___x_4454_ = v_reuseFailAlloc_4455_;
goto v_reusejp_4453_;
}
v_reusejp_4453_:
{
return v___x_4454_;
}
}
}
}
else
{
lean_dec(v_fvarId_4421_);
return v_d_4423_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_LocalDecl_replaceFVarId___boxed(lean_object* v_fvarId_4458_, lean_object* v_e_4459_, lean_object* v_d_4460_){
_start:
{
lean_object* v_res_4461_; 
v_res_4461_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4458_, v_e_4459_, v_d_4460_);
lean_dec_ref(v_e_4459_);
return v_res_4461_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId___lam__0(lean_object* v_fvarId_4462_, lean_object* v_e_4463_, lean_object* v_x_4464_){
_start:
{
lean_object* v___x_4465_; 
v___x_4465_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4462_, v_e_4463_, v_x_4464_);
return v___x_4465_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId___lam__0___boxed(lean_object* v_fvarId_4466_, lean_object* v_e_4467_, lean_object* v_x_4468_){
_start:
{
lean_object* v_res_4469_; 
v_res_4469_ = l_Lean_LocalContext_replaceFVarId___lam__0(v_fvarId_4466_, v_e_4467_, v_x_4468_);
lean_dec_ref(v_e_4467_);
return v_res_4469_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(lean_object* v_fvarId_4470_, lean_object* v_e_4471_, size_t v_sz_4472_, size_t v_i_4473_, lean_object* v_bs_4474_){
_start:
{
uint8_t v___x_4475_; 
v___x_4475_ = lean_usize_dec_lt(v_i_4473_, v_sz_4472_);
if (v___x_4475_ == 0)
{
lean_dec(v_fvarId_4470_);
return v_bs_4474_;
}
else
{
lean_object* v_v_4476_; lean_object* v___x_4477_; lean_object* v_bs_x27_4478_; lean_object* v___y_4480_; 
v_v_4476_ = lean_array_uget(v_bs_4474_, v_i_4473_);
v___x_4477_ = lean_unsigned_to_nat(0u);
v_bs_x27_4478_ = lean_array_uset(v_bs_4474_, v_i_4473_, v___x_4477_);
if (lean_obj_tag(v_v_4476_) == 0)
{
v___y_4480_ = v_v_4476_;
goto v___jp_4479_;
}
else
{
lean_object* v_val_4485_; lean_object* v___x_4487_; uint8_t v_isShared_4488_; uint8_t v_isSharedCheck_4493_; 
v_val_4485_ = lean_ctor_get(v_v_4476_, 0);
v_isSharedCheck_4493_ = !lean_is_exclusive(v_v_4476_);
if (v_isSharedCheck_4493_ == 0)
{
v___x_4487_ = v_v_4476_;
v_isShared_4488_ = v_isSharedCheck_4493_;
goto v_resetjp_4486_;
}
else
{
lean_inc(v_val_4485_);
lean_dec(v_v_4476_);
v___x_4487_ = lean_box(0);
v_isShared_4488_ = v_isSharedCheck_4493_;
goto v_resetjp_4486_;
}
v_resetjp_4486_:
{
lean_object* v___x_4489_; lean_object* v___x_4491_; 
lean_inc(v_fvarId_4470_);
v___x_4489_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_4470_, v_e_4471_, v_val_4485_);
if (v_isShared_4488_ == 0)
{
lean_ctor_set(v___x_4487_, 0, v___x_4489_);
v___x_4491_ = v___x_4487_;
goto v_reusejp_4490_;
}
else
{
lean_object* v_reuseFailAlloc_4492_; 
v_reuseFailAlloc_4492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4492_, 0, v___x_4489_);
v___x_4491_ = v_reuseFailAlloc_4492_;
goto v_reusejp_4490_;
}
v_reusejp_4490_:
{
v___y_4480_ = v___x_4491_;
goto v___jp_4479_;
}
}
}
v___jp_4479_:
{
size_t v___x_4481_; size_t v___x_4482_; lean_object* v___x_4483_; 
v___x_4481_ = ((size_t)1ULL);
v___x_4482_ = lean_usize_add(v_i_4473_, v___x_4481_);
v___x_4483_ = lean_array_uset(v_bs_x27_4478_, v_i_4473_, v___y_4480_);
v_i_4473_ = v___x_4482_;
v_bs_4474_ = v___x_4483_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3___boxed(lean_object* v_fvarId_4494_, lean_object* v_e_4495_, lean_object* v_sz_4496_, lean_object* v_i_4497_, lean_object* v_bs_4498_){
_start:
{
size_t v_sz_boxed_4499_; size_t v_i_boxed_4500_; lean_object* v_res_4501_; 
v_sz_boxed_4499_ = lean_unbox_usize(v_sz_4496_);
lean_dec(v_sz_4496_);
v_i_boxed_4500_ = lean_unbox_usize(v_i_4497_);
lean_dec(v_i_4497_);
v_res_4501_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(v_fvarId_4494_, v_e_4495_, v_sz_boxed_4499_, v_i_boxed_4500_, v_bs_4498_);
lean_dec_ref(v_e_4495_);
return v_res_4501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4(lean_object* v_fvarId_4502_, lean_object* v_e_4503_, size_t v_sz_4504_, size_t v_i_4505_, lean_object* v_bs_4506_){
_start:
{
uint8_t v___x_4507_; 
v___x_4507_ = lean_usize_dec_lt(v_i_4505_, v_sz_4504_);
if (v___x_4507_ == 0)
{
lean_dec(v_fvarId_4502_);
return v_bs_4506_;
}
else
{
lean_object* v_v_4508_; lean_object* v___x_4509_; lean_object* v_bs_x27_4510_; lean_object* v___x_4511_; size_t v___x_4512_; size_t v___x_4513_; lean_object* v___x_4514_; 
v_v_4508_ = lean_array_uget(v_bs_4506_, v_i_4505_);
v___x_4509_ = lean_unsigned_to_nat(0u);
v_bs_x27_4510_ = lean_array_uset(v_bs_4506_, v_i_4505_, v___x_4509_);
lean_inc(v_fvarId_4502_);
v___x_4511_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4502_, v_e_4503_, v_v_4508_);
v___x_4512_ = ((size_t)1ULL);
v___x_4513_ = lean_usize_add(v_i_4505_, v___x_4512_);
v___x_4514_ = lean_array_uset(v_bs_x27_4510_, v_i_4505_, v___x_4511_);
v_i_4505_ = v___x_4513_;
v_bs_4506_ = v___x_4514_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(lean_object* v_fvarId_4516_, lean_object* v_e_4517_, lean_object* v_x_4518_){
_start:
{
if (lean_obj_tag(v_x_4518_) == 0)
{
lean_object* v_cs_4519_; lean_object* v___x_4521_; uint8_t v_isShared_4522_; uint8_t v_isSharedCheck_4529_; 
v_cs_4519_ = lean_ctor_get(v_x_4518_, 0);
v_isSharedCheck_4529_ = !lean_is_exclusive(v_x_4518_);
if (v_isSharedCheck_4529_ == 0)
{
v___x_4521_ = v_x_4518_;
v_isShared_4522_ = v_isSharedCheck_4529_;
goto v_resetjp_4520_;
}
else
{
lean_inc(v_cs_4519_);
lean_dec(v_x_4518_);
v___x_4521_ = lean_box(0);
v_isShared_4522_ = v_isSharedCheck_4529_;
goto v_resetjp_4520_;
}
v_resetjp_4520_:
{
size_t v_sz_4523_; size_t v___x_4524_; lean_object* v___x_4525_; lean_object* v___x_4527_; 
v_sz_4523_ = lean_array_size(v_cs_4519_);
v___x_4524_ = ((size_t)0ULL);
v___x_4525_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4(v_fvarId_4516_, v_e_4517_, v_sz_4523_, v___x_4524_, v_cs_4519_);
if (v_isShared_4522_ == 0)
{
lean_ctor_set(v___x_4521_, 0, v___x_4525_);
v___x_4527_ = v___x_4521_;
goto v_reusejp_4526_;
}
else
{
lean_object* v_reuseFailAlloc_4528_; 
v_reuseFailAlloc_4528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4528_, 0, v___x_4525_);
v___x_4527_ = v_reuseFailAlloc_4528_;
goto v_reusejp_4526_;
}
v_reusejp_4526_:
{
return v___x_4527_;
}
}
}
else
{
lean_object* v_vs_4530_; lean_object* v___x_4532_; uint8_t v_isShared_4533_; uint8_t v_isSharedCheck_4540_; 
v_vs_4530_ = lean_ctor_get(v_x_4518_, 0);
v_isSharedCheck_4540_ = !lean_is_exclusive(v_x_4518_);
if (v_isSharedCheck_4540_ == 0)
{
v___x_4532_ = v_x_4518_;
v_isShared_4533_ = v_isSharedCheck_4540_;
goto v_resetjp_4531_;
}
else
{
lean_inc(v_vs_4530_);
lean_dec(v_x_4518_);
v___x_4532_ = lean_box(0);
v_isShared_4533_ = v_isSharedCheck_4540_;
goto v_resetjp_4531_;
}
v_resetjp_4531_:
{
size_t v_sz_4534_; size_t v___x_4535_; lean_object* v___x_4536_; lean_object* v___x_4538_; 
v_sz_4534_ = lean_array_size(v_vs_4530_);
v___x_4535_ = ((size_t)0ULL);
v___x_4536_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(v_fvarId_4516_, v_e_4517_, v_sz_4534_, v___x_4535_, v_vs_4530_);
if (v_isShared_4533_ == 0)
{
lean_ctor_set(v___x_4532_, 0, v___x_4536_);
v___x_4538_ = v___x_4532_;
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
return v___x_4538_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2___boxed(lean_object* v_fvarId_4541_, lean_object* v_e_4542_, lean_object* v_x_4543_){
_start:
{
lean_object* v_res_4544_; 
v_res_4544_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4541_, v_e_4542_, v_x_4543_);
lean_dec_ref(v_e_4542_);
return v_res_4544_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4___boxed(lean_object* v_fvarId_4545_, lean_object* v_e_4546_, lean_object* v_sz_4547_, lean_object* v_i_4548_, lean_object* v_bs_4549_){
_start:
{
size_t v_sz_boxed_4550_; size_t v_i_boxed_4551_; lean_object* v_res_4552_; 
v_sz_boxed_4550_ = lean_unbox_usize(v_sz_4547_);
lean_dec(v_sz_4547_);
v_i_boxed_4551_ = lean_unbox_usize(v_i_4548_);
lean_dec(v_i_4548_);
v_res_4552_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2_spec__4(v_fvarId_4545_, v_e_4546_, v_sz_boxed_4550_, v_i_boxed_4551_, v_bs_4549_);
lean_dec_ref(v_e_4546_);
return v_res_4552_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1(lean_object* v_fvarId_4553_, lean_object* v_e_4554_, lean_object* v_t_4555_){
_start:
{
lean_object* v_root_4556_; lean_object* v_tail_4557_; lean_object* v_size_4558_; size_t v_shift_4559_; lean_object* v_tailOff_4560_; lean_object* v___x_4562_; uint8_t v_isShared_4563_; uint8_t v_isSharedCheck_4571_; 
v_root_4556_ = lean_ctor_get(v_t_4555_, 0);
v_tail_4557_ = lean_ctor_get(v_t_4555_, 1);
v_size_4558_ = lean_ctor_get(v_t_4555_, 2);
v_shift_4559_ = lean_ctor_get_usize(v_t_4555_, 4);
v_tailOff_4560_ = lean_ctor_get(v_t_4555_, 3);
v_isSharedCheck_4571_ = !lean_is_exclusive(v_t_4555_);
if (v_isSharedCheck_4571_ == 0)
{
v___x_4562_ = v_t_4555_;
v_isShared_4563_ = v_isSharedCheck_4571_;
goto v_resetjp_4561_;
}
else
{
lean_inc(v_tailOff_4560_);
lean_inc(v_size_4558_);
lean_inc(v_tail_4557_);
lean_inc(v_root_4556_);
lean_dec(v_t_4555_);
v___x_4562_ = lean_box(0);
v_isShared_4563_ = v_isSharedCheck_4571_;
goto v_resetjp_4561_;
}
v_resetjp_4561_:
{
lean_object* v___x_4564_; size_t v_sz_4565_; size_t v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4569_; 
lean_inc(v_fvarId_4553_);
v___x_4564_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__2(v_fvarId_4553_, v_e_4554_, v_root_4556_);
v_sz_4565_ = lean_array_size(v_tail_4557_);
v___x_4566_ = ((size_t)0ULL);
v___x_4567_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1_spec__3(v_fvarId_4553_, v_e_4554_, v_sz_4565_, v___x_4566_, v_tail_4557_);
if (v_isShared_4563_ == 0)
{
lean_ctor_set(v___x_4562_, 1, v___x_4567_);
lean_ctor_set(v___x_4562_, 0, v___x_4564_);
v___x_4569_ = v___x_4562_;
goto v_reusejp_4568_;
}
else
{
lean_object* v_reuseFailAlloc_4570_; 
v_reuseFailAlloc_4570_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_4570_, 0, v___x_4564_);
lean_ctor_set(v_reuseFailAlloc_4570_, 1, v___x_4567_);
lean_ctor_set(v_reuseFailAlloc_4570_, 2, v_size_4558_);
lean_ctor_set(v_reuseFailAlloc_4570_, 3, v_tailOff_4560_);
lean_ctor_set_usize(v_reuseFailAlloc_4570_, 4, v_shift_4559_);
v___x_4569_ = v_reuseFailAlloc_4570_;
goto v_reusejp_4568_;
}
v_reusejp_4568_:
{
return v___x_4569_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1___boxed(lean_object* v_fvarId_4572_, lean_object* v_e_4573_, lean_object* v_t_4574_){
_start:
{
lean_object* v_res_4575_; 
v_res_4575_ = l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1(v_fvarId_4572_, v_e_4573_, v_t_4574_);
lean_dec_ref(v_e_4573_);
return v_res_4575_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0(lean_object* v_f_4576_, lean_object* v_x_4577_){
_start:
{
lean_object* v___x_4578_; 
v___x_4578_ = lean_apply_1(v_f_4576_, v_x_4577_);
return v___x_4578_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(lean_object* v_f_4579_, lean_object* v_as_4580_, lean_object* v_i_4581_, lean_object* v_acc_4582_){
_start:
{
lean_object* v___x_4583_; uint8_t v___x_4584_; 
v___x_4583_ = lean_array_get_size(v_as_4580_);
v___x_4584_ = lean_nat_dec_eq(v_i_4581_, v___x_4583_);
if (v___x_4584_ == 0)
{
lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___x_4589_; 
v___x_4585_ = lean_array_fget_borrowed(v_as_4580_, v_i_4581_);
lean_inc(v_f_4579_);
lean_inc(v___x_4585_);
v___x_4586_ = lean_apply_1(v_f_4579_, v___x_4585_);
v___x_4587_ = lean_unsigned_to_nat(1u);
v___x_4588_ = lean_nat_add(v_i_4581_, v___x_4587_);
lean_dec(v_i_4581_);
v___x_4589_ = lean_array_push(v_acc_4582_, v___x_4586_);
v_i_4581_ = v___x_4588_;
v_acc_4582_ = v___x_4589_;
goto _start;
}
else
{
lean_dec(v_i_4581_);
lean_dec(v_f_4579_);
return v_acc_4582_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg___boxed(lean_object* v_f_4591_, lean_object* v_as_4592_, lean_object* v_i_4593_, lean_object* v_acc_4594_){
_start:
{
lean_object* v_res_4595_; 
v_res_4595_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(v_f_4591_, v_as_4592_, v_i_4593_, v_acc_4594_);
lean_dec_ref(v_as_4592_);
return v_res_4595_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_f_4596_, lean_object* v_as_4597_){
_start:
{
lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; 
v___x_4598_ = lean_unsigned_to_nat(0u);
v___x_4599_ = lean_array_get_size(v_as_4597_);
v___x_4600_ = lean_mk_empty_array_with_capacity(v___x_4599_);
v___x_4601_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(v_f_4596_, v_as_4597_, v___x_4598_, v___x_4600_);
return v___x_4601_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_f_4602_, lean_object* v_as_4603_){
_start:
{
lean_object* v_res_4604_; 
v_res_4604_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4602_, v_as_4603_);
lean_dec_ref(v_as_4603_);
return v_res_4604_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_4605_, size_t v_sz_4606_, size_t v_i_4607_, lean_object* v_bs_4608_){
_start:
{
uint8_t v___x_4609_; 
v___x_4609_ = lean_usize_dec_lt(v_i_4607_, v_sz_4606_);
if (v___x_4609_ == 0)
{
lean_dec(v_f_4605_);
return v_bs_4608_;
}
else
{
lean_object* v_v_4610_; lean_object* v___x_4611_; lean_object* v_bs_x27_4612_; lean_object* v___y_4614_; 
v_v_4610_ = lean_array_uget(v_bs_4608_, v_i_4607_);
v___x_4611_ = lean_unsigned_to_nat(0u);
v_bs_x27_4612_ = lean_array_uset(v_bs_4608_, v_i_4607_, v___x_4611_);
switch(lean_obj_tag(v_v_4610_))
{
case 0:
{
lean_object* v_key_4619_; lean_object* v_val_4620_; lean_object* v___x_4622_; uint8_t v_isShared_4623_; uint8_t v_isSharedCheck_4628_; 
v_key_4619_ = lean_ctor_get(v_v_4610_, 0);
v_val_4620_ = lean_ctor_get(v_v_4610_, 1);
v_isSharedCheck_4628_ = !lean_is_exclusive(v_v_4610_);
if (v_isSharedCheck_4628_ == 0)
{
v___x_4622_ = v_v_4610_;
v_isShared_4623_ = v_isSharedCheck_4628_;
goto v_resetjp_4621_;
}
else
{
lean_inc(v_val_4620_);
lean_inc(v_key_4619_);
lean_dec(v_v_4610_);
v___x_4622_ = lean_box(0);
v_isShared_4623_ = v_isSharedCheck_4628_;
goto v_resetjp_4621_;
}
v_resetjp_4621_:
{
lean_object* v___x_4624_; lean_object* v___x_4626_; 
lean_inc(v_f_4605_);
v___x_4624_ = lean_apply_1(v_f_4605_, v_val_4620_);
if (v_isShared_4623_ == 0)
{
lean_ctor_set(v___x_4622_, 1, v___x_4624_);
v___x_4626_ = v___x_4622_;
goto v_reusejp_4625_;
}
else
{
lean_object* v_reuseFailAlloc_4627_; 
v_reuseFailAlloc_4627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4627_, 0, v_key_4619_);
lean_ctor_set(v_reuseFailAlloc_4627_, 1, v___x_4624_);
v___x_4626_ = v_reuseFailAlloc_4627_;
goto v_reusejp_4625_;
}
v_reusejp_4625_:
{
v___y_4614_ = v___x_4626_;
goto v___jp_4613_;
}
}
}
case 1:
{
lean_object* v_node_4629_; lean_object* v___x_4631_; uint8_t v_isShared_4632_; uint8_t v_isSharedCheck_4637_; 
v_node_4629_ = lean_ctor_get(v_v_4610_, 0);
v_isSharedCheck_4637_ = !lean_is_exclusive(v_v_4610_);
if (v_isSharedCheck_4637_ == 0)
{
v___x_4631_ = v_v_4610_;
v_isShared_4632_ = v_isSharedCheck_4637_;
goto v_resetjp_4630_;
}
else
{
lean_inc(v_node_4629_);
lean_dec(v_v_4610_);
v___x_4631_ = lean_box(0);
v_isShared_4632_ = v_isSharedCheck_4637_;
goto v_resetjp_4630_;
}
v_resetjp_4630_:
{
lean_object* v___x_4633_; lean_object* v___x_4635_; 
lean_inc(v_f_4605_);
v___x_4633_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4605_, v_node_4629_);
if (v_isShared_4632_ == 0)
{
lean_ctor_set(v___x_4631_, 0, v___x_4633_);
v___x_4635_ = v___x_4631_;
goto v_reusejp_4634_;
}
else
{
lean_object* v_reuseFailAlloc_4636_; 
v_reuseFailAlloc_4636_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4636_, 0, v___x_4633_);
v___x_4635_ = v_reuseFailAlloc_4636_;
goto v_reusejp_4634_;
}
v_reusejp_4634_:
{
v___y_4614_ = v___x_4635_;
goto v___jp_4613_;
}
}
}
default: 
{
lean_object* v___x_4638_; 
v___x_4638_ = lean_box(2);
v___y_4614_ = v___x_4638_;
goto v___jp_4613_;
}
}
v___jp_4613_:
{
size_t v___x_4615_; size_t v___x_4616_; lean_object* v___x_4617_; 
v___x_4615_ = ((size_t)1ULL);
v___x_4616_ = lean_usize_add(v_i_4607_, v___x_4615_);
v___x_4617_ = lean_array_uset(v_bs_x27_4612_, v_i_4607_, v___y_4614_);
v_i_4607_ = v___x_4616_;
v_bs_4608_ = v___x_4617_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(lean_object* v_f_4639_, lean_object* v_n_4640_){
_start:
{
if (lean_obj_tag(v_n_4640_) == 0)
{
lean_object* v_es_4641_; lean_object* v___x_4643_; uint8_t v_isShared_4644_; uint8_t v_isSharedCheck_4651_; 
v_es_4641_ = lean_ctor_get(v_n_4640_, 0);
v_isSharedCheck_4651_ = !lean_is_exclusive(v_n_4640_);
if (v_isSharedCheck_4651_ == 0)
{
v___x_4643_ = v_n_4640_;
v_isShared_4644_ = v_isSharedCheck_4651_;
goto v_resetjp_4642_;
}
else
{
lean_inc(v_es_4641_);
lean_dec(v_n_4640_);
v___x_4643_ = lean_box(0);
v_isShared_4644_ = v_isSharedCheck_4651_;
goto v_resetjp_4642_;
}
v_resetjp_4642_:
{
size_t v_sz_4645_; size_t v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4649_; 
v_sz_4645_ = lean_array_size(v_es_4641_);
v___x_4646_ = ((size_t)0ULL);
v___x_4647_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(v_f_4639_, v_sz_4645_, v___x_4646_, v_es_4641_);
if (v_isShared_4644_ == 0)
{
lean_ctor_set(v___x_4643_, 0, v___x_4647_);
v___x_4649_ = v___x_4643_;
goto v_reusejp_4648_;
}
else
{
lean_object* v_reuseFailAlloc_4650_; 
v_reuseFailAlloc_4650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4650_, 0, v___x_4647_);
v___x_4649_ = v_reuseFailAlloc_4650_;
goto v_reusejp_4648_;
}
v_reusejp_4648_:
{
return v___x_4649_;
}
}
}
else
{
lean_object* v_ks_4652_; lean_object* v_vs_4653_; lean_object* v___x_4655_; uint8_t v_isShared_4656_; uint8_t v_isSharedCheck_4661_; 
v_ks_4652_ = lean_ctor_get(v_n_4640_, 0);
v_vs_4653_ = lean_ctor_get(v_n_4640_, 1);
v_isSharedCheck_4661_ = !lean_is_exclusive(v_n_4640_);
if (v_isSharedCheck_4661_ == 0)
{
v___x_4655_ = v_n_4640_;
v_isShared_4656_ = v_isSharedCheck_4661_;
goto v_resetjp_4654_;
}
else
{
lean_inc(v_vs_4653_);
lean_inc(v_ks_4652_);
lean_dec(v_n_4640_);
v___x_4655_ = lean_box(0);
v_isShared_4656_ = v_isSharedCheck_4661_;
goto v_resetjp_4654_;
}
v_resetjp_4654_:
{
lean_object* v_val_4657_; lean_object* v___x_4659_; 
v_val_4657_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4639_, v_vs_4653_);
lean_dec_ref(v_vs_4653_);
if (v_isShared_4656_ == 0)
{
lean_ctor_set(v___x_4655_, 1, v_val_4657_);
v___x_4659_ = v___x_4655_;
goto v_reusejp_4658_;
}
else
{
lean_object* v_reuseFailAlloc_4660_; 
v_reuseFailAlloc_4660_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4660_, 0, v_ks_4652_);
lean_ctor_set(v_reuseFailAlloc_4660_, 1, v_val_4657_);
v___x_4659_ = v_reuseFailAlloc_4660_;
goto v_reusejp_4658_;
}
v_reusejp_4658_:
{
return v___x_4659_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_4662_, lean_object* v_sz_4663_, lean_object* v_i_4664_, lean_object* v_bs_4665_){
_start:
{
size_t v_sz_boxed_4666_; size_t v_i_boxed_4667_; lean_object* v_res_4668_; 
v_sz_boxed_4666_ = lean_unbox_usize(v_sz_4663_);
lean_dec(v_sz_4663_);
v_i_boxed_4667_ = lean_unbox_usize(v_i_4664_);
lean_dec(v_i_4664_);
v_res_4668_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(v_f_4662_, v_sz_boxed_4666_, v_i_boxed_4667_, v_bs_4665_);
return v_res_4668_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(lean_object* v_pm_4669_, lean_object* v_f_4670_){
_start:
{
lean_object* v___f_4671_; lean_object* v___x_4672_; 
v___f_4671_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4671_, 0, v_f_4670_);
v___x_4672_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v___f_4671_, v_pm_4669_);
return v___x_4672_;
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_replaceFVarId(lean_object* v_fvarId_4673_, lean_object* v_e_4674_, lean_object* v_lctx_4675_){
_start:
{
lean_object* v_lctx_4676_; lean_object* v_fvarIdToDecl_4677_; lean_object* v_decls_4678_; lean_object* v_auxDeclToFullName_4679_; lean_object* v___x_4681_; uint8_t v_isShared_4682_; uint8_t v_isSharedCheck_4689_; 
v_lctx_4676_ = l_Lean_LocalContext_erase(v_lctx_4675_, v_fvarId_4673_);
v_fvarIdToDecl_4677_ = lean_ctor_get(v_lctx_4676_, 0);
v_decls_4678_ = lean_ctor_get(v_lctx_4676_, 1);
v_auxDeclToFullName_4679_ = lean_ctor_get(v_lctx_4676_, 2);
v_isSharedCheck_4689_ = !lean_is_exclusive(v_lctx_4676_);
if (v_isSharedCheck_4689_ == 0)
{
v___x_4681_ = v_lctx_4676_;
v_isShared_4682_ = v_isSharedCheck_4689_;
goto v_resetjp_4680_;
}
else
{
lean_inc(v_auxDeclToFullName_4679_);
lean_inc(v_decls_4678_);
lean_inc(v_fvarIdToDecl_4677_);
lean_dec(v_lctx_4676_);
v___x_4681_ = lean_box(0);
v_isShared_4682_ = v_isSharedCheck_4689_;
goto v_resetjp_4680_;
}
v_resetjp_4680_:
{
lean_object* v___f_4683_; lean_object* v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4687_; 
lean_inc_ref(v_e_4674_);
lean_inc(v_fvarId_4673_);
v___f_4683_ = lean_alloc_closure((void*)(l_Lean_LocalContext_replaceFVarId___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4683_, 0, v_fvarId_4673_);
lean_closure_set(v___f_4683_, 1, v_e_4674_);
v___x_4684_ = l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(v_fvarIdToDecl_4677_, v___f_4683_);
v___x_4685_ = l_Lean_PersistentArray_mapM___at___00Lean_LocalContext_replaceFVarId_spec__1(v_fvarId_4673_, v_e_4674_, v_decls_4678_);
lean_dec_ref(v_e_4674_);
if (v_isShared_4682_ == 0)
{
lean_ctor_set(v___x_4681_, 1, v___x_4685_);
lean_ctor_set(v___x_4681_, 0, v___x_4684_);
v___x_4687_ = v___x_4681_;
goto v_reusejp_4686_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v___x_4684_);
lean_ctor_set(v_reuseFailAlloc_4688_, 1, v___x_4685_);
lean_ctor_set(v_reuseFailAlloc_4688_, 2, v_auxDeclToFullName_4679_);
v___x_4687_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4686_;
}
v_reusejp_4686_:
{
return v___x_4687_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0(lean_object* v_00_u03b2_4690_, lean_object* v_00_u03c3_4691_, lean_object* v_pm_4692_, lean_object* v_f_4693_){
_start:
{
lean_object* v___x_4694_; 
v___x_4694_ = l_Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0___redArg(v_pm_4692_, v_f_4693_);
return v___x_4694_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0___redArg(lean_object* v_pm_4695_, lean_object* v_f_4696_){
_start:
{
lean_object* v___x_4697_; 
v___x_4697_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4696_, v_pm_4695_);
return v___x_4697_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0(lean_object* v_00_u03b2_4698_, lean_object* v_00_u03c3_4699_, lean_object* v_pm_4700_, lean_object* v_f_4701_){
_start:
{
lean_object* v___x_4702_; 
v___x_4702_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4701_, v_pm_4700_);
return v___x_4702_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4703_, lean_object* v_00_u03b2_4704_, lean_object* v_00_u03c3_4705_, lean_object* v_f_4706_, lean_object* v_n_4707_){
_start:
{
lean_object* v___x_4708_; 
v___x_4708_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1___redArg(v_f_4706_, v_n_4707_);
return v___x_4708_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_4709_, lean_object* v_00_u03b2_4710_, lean_object* v_00_u03c3_4711_, lean_object* v_f_4712_, size_t v_sz_4713_, size_t v_i_4714_, lean_object* v_bs_4715_){
_start:
{
lean_object* v___x_4716_; 
v___x_4716_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___redArg(v_f_4712_, v_sz_4713_, v_i_4714_, v_bs_4715_);
return v___x_4716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_4717_, lean_object* v_00_u03b2_4718_, lean_object* v_00_u03c3_4719_, lean_object* v_f_4720_, lean_object* v_sz_4721_, lean_object* v_i_4722_, lean_object* v_bs_4723_){
_start:
{
size_t v_sz_boxed_4724_; size_t v_i_boxed_4725_; lean_object* v_res_4726_; 
v_sz_boxed_4724_ = lean_unbox_usize(v_sz_4721_);
lean_dec(v_sz_4721_);
v_i_boxed_4725_ = lean_unbox_usize(v_i_4722_);
lean_dec(v_i_4722_);
v_res_4726_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_4717_, v_00_u03b2_4718_, v_00_u03c3_4719_, v_f_4720_, v_sz_boxed_4724_, v_i_boxed_4725_, v_bs_4723_);
return v_res_4726_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_4727_, lean_object* v_00_u03b2_4728_, lean_object* v_f_4729_, lean_object* v_as_4730_){
_start:
{
lean_object* v___x_4731_; 
v___x_4731_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___redArg(v_f_4729_, v_as_4730_);
return v___x_4731_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_4732_, lean_object* v_00_u03b2_4733_, lean_object* v_f_4734_, lean_object* v_as_4735_){
_start:
{
lean_object* v_res_4736_; 
v_res_4736_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4(v_00_u03b1_4732_, v_00_u03b2_4733_, v_f_4734_, v_as_4735_);
lean_dec_ref(v_as_4735_);
return v_res_4736_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7(lean_object* v_00_u03b1_4737_, lean_object* v_00_u03b2_4738_, lean_object* v_f_4739_, lean_object* v_as_4740_, lean_object* v_i_4741_, lean_object* v_acc_4742_, lean_object* v_hle_4743_){
_start:
{
lean_object* v___x_4744_; 
v___x_4744_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___redArg(v_f_4739_, v_as_4740_, v_i_4741_, v_acc_4742_);
return v___x_4744_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7___boxed(lean_object* v_00_u03b1_4745_, lean_object* v_00_u03b2_4746_, lean_object* v_f_4747_, lean_object* v_as_4748_, lean_object* v_i_4749_, lean_object* v_acc_4750_, lean_object* v_hle_4751_){
_start:
{
lean_object* v_res_4752_; 
v_res_4752_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_LocalContext_replaceFVarId_spec__0_spec__0_spec__1_spec__4_spec__7(v_00_u03b1_4745_, v_00_u03b2_4746_, v_f_4747_, v_as_4748_, v_i_4749_, v_acc_4750_, v_hle_4751_);
lean_dec_ref(v_as_4748_);
return v_res_4752_;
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
