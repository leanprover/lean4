// Lean compiler output
// Module: Lean.Meta.Sym.Arith.Functions
// Imports: public import Lean.Meta.Sym.Arith.MonadRing public import Lean.Meta.Sym.Arith.MonadSemiring import Init.Grind.Ring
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
extern lean_object* l_Lean_Nat_mkType;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
uint8_t l_Lean_Expr_hasLevelParam(lean_object*);
uint8_t l_Lean_Environment_isImportedConst(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__2_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__2_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__2_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__3_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__3_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__3_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__4_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Arith"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__4_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__4_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__5_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "checkedInstsExt"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__5_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__5_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__2_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__3_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(243, 157, 148, 19, 62, 70, 252, 55)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__4_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(199, 78, 101, 187, 224, 73, 195, 34)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__5_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(14, 148, 45, 23, 72, 132, 114, 16)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_checkedInstsExt;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "error while initializing arithmetic operators:\ninstance for `"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "` "};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "\nis not definitionally equal to the expected one "};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "\nwhen only reducible definitions and instances are reduced"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Semiring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "npow"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 91, 39, 101, 227, 157, 49, 255)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "natCast"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 97, 73, 37, 143, 22, 233, 204)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NatCast"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hSMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instHSMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(131, 168, 246, 170, 1, 89, 173, 16)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "HSMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(226, 107, 25, 48, 80, 144, 236, 217)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "zsmul"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNeg"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "IntModule"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "toAddCommGroup"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHSub"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__6_value),LEAN_SCALAR_PTR_LITERAL(32, 225, 92, 14, 170, 61, 170, 140)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "AddCommGroup"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__8 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__8_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toSub"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__9 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toOfNat0"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__1_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toZero"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Zero"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__1_value),LEAN_SCALAR_PTR_LITERAL(192, 171, 244, 106, 217, 72, 118, 253)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "nsmul"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "NatModule"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "toAddCommMonoid"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(134, 252, 171, 186, 15, 174, 251, 179)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(121, 103, 52, 4, 112, 64, 137, 253)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(229, 81, 239, 34, 203, 244, 36, 133)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "AddCommMonoid"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__9_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(28, 233, 202, 97, 203, 184, 134, 106)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(85, 115, 161, 225, 76, 32, 159, 151)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "toNatModule"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__12_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(213, 222, 29, 190, 100, 148, 154, 48)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___closed__0_value),LEAN_SCALAR_PTR_LITERAL(201, 91, 174, 144, 107, 56, 221, 203)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Ring"};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(150, 37, 191, 247, 137, 26, 61, 190)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(7, 205, 186, 60, 7, 38, 135, 75)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMul"};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 107, 107, 59, 202, 230, 169, 251)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toMul"};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(232, 23, 103, 115, 5, 120, 143, 98)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__6_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__9_value),LEAN_SCALAR_PTR_LITERAL(8, 241, 181, 204, 215, 46, 40, 252)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__4_value),LEAN_SCALAR_PTR_LITERAL(100, 233, 103, 154, 53, 22, 86, 139)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cast"};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__1_value),LEAN_SCALAR_PTR_LITERAL(181, 4, 252, 84, 28, 16, 24, 6)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "intCast"};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 189, 244, 99, 68, 50, 19, 202)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "IntCast"};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(63, 186, 193, 83, 149, 255, 18, 69)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Field"};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toInv"};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 164, 44, 189, 207, 226, 143, 119)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 152, 64, 108, 234, 163, 46, 107)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Inv"};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__3_value),LEAN_SCALAR_PTR_LITERAL(142, 68, 231, 210, 96, 163, 154, 19)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__4_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inv"};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__3_value),LEAN_SCALAR_PTR_LITERAL(142, 68, 231, 210, 96, 163, 154, 19)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__5_value),LEAN_SCALAR_PTR_LITERAL(63, 31, 248, 222, 13, 64, 40, 141)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__6_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "internal error: type is not a field"};
static const lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHDiv"};
static const lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 70, 113, 198, 157, 211, 131, 18)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toDiv"};
static const lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 164, 44, 189, 207, 226, 143, 119)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 88, 233, 125, 69, 12, 189, 21)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__5_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__6_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zpow"};
static const lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 164, 44, 189, 207, 226, 143, 119)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 220, 161, 90, 16, 219, 47, 173)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "OfSemiring"};
static const lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "toQ"};
static const lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 53, 64, 113, 205, 30, 141, 114)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2_value_aux_3),((lean_object*)&l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__1_value),LEAN_SCALAR_PTR_LITERAL(232, 146, 236, 221, 122, 127, 105, 70)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__3(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "AddRightCancel"};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 101, 175, 31, 110, 234, 168, 33)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Add"};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(123, 91, 0, 102, 155, 93, 69, 240)}};
static const lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__0);
v___x_3_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg(){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___closed__1);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v___dummy_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg();
return v_res_7_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___closed__0(void){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___redArg();
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b2_9_){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___closed__0);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_(lean_object* v___x_11_){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_13_ = lean_st_mk_ref(v___x_11_);
v___x_14_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_14_, 0, v___x_13_);
v___x_15_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_15_, 0, v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2____boxed(lean_object* v___x_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_(v___x_16_);
return v_res_18_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_19_; lean_object* v___f_20_; 
v___x_19_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__spec__0___closed__0);
v___f_20_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_20_, 0, v___x_19_);
return v___f_20_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; lean_object* v___x_38_; 
v___f_33_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_);
v___x_34_ = lean_box(0);
v___x_35_ = lean_box(2);
v___x_36_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_));
v___x_37_ = 0;
v___x_38_ = l_Lean_registerEnvExtension___redArg(v___f_33_, v___x_34_, v___x_35_, v___x_36_, v___x_37_, v___x_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2____boxed(lean_object* v_a_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_();
return v_res_40_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___lam__0(lean_object* v_env_41_, uint8_t v___x_42_, lean_object* v_e_43_){
_start:
{
if (lean_ptr_tag(v_e_43_) == 4)
{
lean_object* v_declName_44_; uint8_t v___x_45_; 
v_declName_44_ = lean_ctor_get(v_e_43_, 0);
v___x_45_ = l_Lean_Environment_isImportedConst(v_env_41_, v_declName_44_);
if (v___x_45_ == 0)
{
uint8_t v___x_46_; 
v___x_46_ = 1;
return v___x_46_;
}
else
{
return v___x_42_;
}
}
else
{
return v___x_42_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___lam__0___boxed(lean_object* v_env_47_, lean_object* v___x_48_, lean_object* v_e_49_){
_start:
{
uint8_t v___x_182__boxed_50_; uint8_t v_res_51_; lean_object* v_r_52_; 
v___x_182__boxed_50_ = lean_unbox(v___x_48_);
v_res_51_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___lam__0(v_env_47_, v___x_182__boxed_50_, v_e_49_);
lean_dec_ref(v_e_49_);
lean_dec_ref(v_env_47_);
v_r_52_ = lean_box(v_res_51_);
return v_r_52_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(lean_object* v_env_53_, lean_object* v_e_54_){
_start:
{
uint8_t v___x_55_; 
v___x_55_ = l_Lean_Expr_hasFVar(v_e_54_);
if (v___x_55_ == 0)
{
uint8_t v___x_56_; 
v___x_56_ = l_Lean_Expr_hasMVar(v_e_54_);
if (v___x_56_ == 0)
{
uint8_t v___x_57_; 
v___x_57_ = l_Lean_Expr_hasLevelParam(v_e_54_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; lean_object* v___f_59_; lean_object* v___x_60_; 
v___x_58_ = lean_box(v___x_57_);
v___f_59_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___lam__0___boxed), 3, 2);
lean_closure_set(v___f_59_, 0, v_env_53_);
lean_closure_set(v___f_59_, 1, v___x_58_);
v___x_60_ = lean_find_expr(v___f_59_, v_e_54_);
lean_dec_ref(v___f_59_);
if (!lean_is_scalar(v___x_60_))
{
lean_dec_ref_known(v___x_60_, 1);
return v___x_57_;
}
else
{
uint8_t v___x_61_; 
v___x_61_ = 1;
return v___x_61_;
}
}
else
{
lean_dec_ref(v_env_53_);
return v___x_56_;
}
}
else
{
lean_dec_ref(v_env_53_);
return v___x_55_;
}
}
else
{
uint8_t v___x_62_; 
lean_dec_ref(v_env_53_);
v___x_62_ = 0;
return v___x_62_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___boxed(lean_object* v_env_63_, lean_object* v_e_64_){
_start:
{
uint8_t v_res_65_; lean_object* v_r_66_; 
v_res_65_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(v_env_63_, v_e_64_);
lean_dec_ref(v_e_64_);
v_r_66_ = lean_box(v_res_65_);
return v_r_66_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(lean_object* v_keys_67_, lean_object* v_i_68_, lean_object* v_k_69_){
_start:
{
lean_object* v___x_74_; uint8_t v___x_75_; 
v___x_74_ = lean_array_get_size(v_keys_67_);
v___x_75_ = lean_nat_dec_lt(v_i_68_, v___x_74_);
if (v___x_75_ == 0)
{
lean_dec(v_i_68_);
return v___x_75_;
}
else
{
lean_object* v_fst_76_; lean_object* v_snd_77_; lean_object* v_k_x27_78_; lean_object* v_fst_79_; lean_object* v_snd_80_; uint8_t v___x_81_; 
v_fst_76_ = lean_ctor_get(v_k_69_, 0);
v_snd_77_ = lean_ctor_get(v_k_69_, 1);
v_k_x27_78_ = lean_array_fget_borrowed(v_keys_67_, v_i_68_);
v_fst_79_ = lean_ctor_get(v_k_x27_78_, 0);
v_snd_80_ = lean_ctor_get(v_k_x27_78_, 1);
v___x_81_ = lean_expr_eqv(v_fst_76_, v_fst_79_);
if (v___x_81_ == 0)
{
goto v___jp_70_;
}
else
{
uint8_t v___x_82_; 
v___x_82_ = lean_expr_eqv(v_snd_77_, v_snd_80_);
if (v___x_82_ == 0)
{
goto v___jp_70_;
}
else
{
lean_dec(v_i_68_);
return v___x_75_;
}
}
}
v___jp_70_:
{
lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_71_ = lean_unsigned_to_nat(1u);
v___x_72_ = lean_nat_add(v_i_68_, v___x_71_);
lean_dec(v_i_68_);
v_i_68_ = v___x_72_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_keys_83_, lean_object* v_i_84_, lean_object* v_k_85_){
_start:
{
uint8_t v_res_86_; lean_object* v_r_87_; 
v_res_86_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(v_keys_83_, v_i_84_, v_k_85_);
lean_dec_ref(v_k_85_);
lean_dec_ref(v_keys_83_);
v_r_87_ = lean_box(v_res_86_);
return v_r_87_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(lean_object* v_x_88_, size_t v_x_89_, lean_object* v_x_90_){
_start:
{
if (lean_ptr_tag(v_x_88_) == 0)
{
lean_object* v_es_91_; lean_object* v___x_92_; size_t v___x_93_; size_t v___x_94_; lean_object* v_j_95_; lean_object* v___x_96_; 
v_es_91_ = lean_ctor_get(v_x_88_, 0);
v___x_92_ = lean_box(2);
v___x_93_ = ((size_t)31ULL);
v___x_94_ = lean_usize_land(v_x_89_, v___x_93_);
v_j_95_ = lean_usize_to_nat(v___x_94_);
v___x_96_ = lean_array_get_borrowed(v___x_92_, v_es_91_, v_j_95_);
lean_dec(v_j_95_);
switch(lean_obj_tag(v___x_96_))
{
case 0:
{
lean_object* v_key_97_; lean_object* v_fst_98_; lean_object* v_snd_99_; lean_object* v_fst_100_; lean_object* v_snd_101_; uint8_t v___x_102_; 
v_key_97_ = lean_ctor_get(v___x_96_, 0);
v_fst_98_ = lean_ctor_get(v_x_90_, 0);
v_snd_99_ = lean_ctor_get(v_x_90_, 1);
v_fst_100_ = lean_ctor_get(v_key_97_, 0);
v_snd_101_ = lean_ctor_get(v_key_97_, 1);
v___x_102_ = lean_expr_eqv(v_fst_98_, v_fst_100_);
if (v___x_102_ == 0)
{
return v___x_102_;
}
else
{
uint8_t v___x_103_; 
v___x_103_ = lean_expr_eqv(v_snd_99_, v_snd_101_);
return v___x_103_;
}
}
case 1:
{
lean_object* v_node_104_; size_t v___x_105_; size_t v___x_106_; 
v_node_104_ = lean_ctor_get(v___x_96_, 0);
v___x_105_ = ((size_t)5ULL);
v___x_106_ = lean_usize_shift_right(v_x_89_, v___x_105_);
v_x_88_ = v_node_104_;
v_x_89_ = v___x_106_;
goto _start;
}
default: 
{
uint8_t v___x_108_; 
v___x_108_ = 0;
return v___x_108_;
}
}
}
else
{
lean_object* v_ks_109_; lean_object* v___x_110_; uint8_t v___x_111_; 
v_ks_109_ = lean_ctor_get(v_x_88_, 0);
v___x_110_ = lean_unsigned_to_nat(0u);
v___x_111_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(v_ks_109_, v___x_110_, v_x_90_);
return v___x_111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg___boxed(lean_object* v_x_112_, lean_object* v_x_113_, lean_object* v_x_114_){
_start:
{
size_t v_x_3056__boxed_115_; uint8_t v_res_116_; lean_object* v_r_117_; 
v_x_3056__boxed_115_ = lean_unbox_usize(v_x_113_);
lean_dec(v_x_113_);
v_res_116_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_112_, v_x_3056__boxed_115_, v_x_114_);
lean_dec_ref(v_x_114_);
lean_dec_ref(v_x_112_);
v_r_117_ = lean_box(v_res_116_);
return v_r_117_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(lean_object* v_x_118_, lean_object* v_x_119_){
_start:
{
lean_object* v_fst_120_; lean_object* v_snd_121_; uint64_t v___x_122_; uint64_t v___x_123_; uint64_t v___x_124_; size_t v___x_125_; uint8_t v___x_126_; 
v_fst_120_ = lean_ctor_get(v_x_119_, 0);
v_snd_121_ = lean_ctor_get(v_x_119_, 1);
v___x_122_ = l_Lean_Expr_hash(v_fst_120_);
v___x_123_ = l_Lean_Expr_hash(v_snd_121_);
v___x_124_ = lean_uint64_mix_hash(v___x_122_, v___x_123_);
v___x_125_ = lean_uint64_to_usize(v___x_124_);
v___x_126_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_118_, v___x_125_, v_x_119_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg___boxed(lean_object* v_x_127_, lean_object* v_x_128_){
_start:
{
uint8_t v_res_129_; lean_object* v_r_130_; 
v_res_129_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v_x_127_, v_x_128_);
lean_dec_ref(v_x_128_);
lean_dec_ref(v_x_127_);
v_r_130_ = lean_box(v_res_129_);
return v_r_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(lean_object* v_msgData_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v___x_137_; lean_object* v_env_138_; uint8_t v___x_139_; lean_object* v_env_140_; lean_object* v___x_141_; lean_object* v_toCold_142_; lean_object* v_mctx_143_; lean_object* v_lctx_144_; lean_object* v_options_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_137_ = lean_st_ref_get(v___y_135_);
v_env_138_ = lean_ctor_get(v___x_137_, 0);
lean_inc_ref(v_env_138_);
lean_dec(v___x_137_);
v___x_139_ = 0;
v_env_140_ = l_Lean_Environment_setRecordingDeps(v_env_138_, v___x_139_);
v___x_141_ = lean_st_ref_get(v___y_133_);
v_toCold_142_ = lean_ctor_get(v___y_134_, 0);
v_mctx_143_ = lean_ctor_get(v___x_141_, 0);
lean_inc_ref(v_mctx_143_);
lean_dec(v___x_141_);
v_lctx_144_ = lean_ctor_get(v___y_132_, 2);
v_options_145_ = lean_ctor_get(v_toCold_142_, 2);
lean_inc_ref(v_options_145_);
lean_inc_ref(v_lctx_144_);
v___x_146_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_146_, 0, v_env_140_);
lean_ctor_set(v___x_146_, 1, v_mctx_143_);
lean_ctor_set(v___x_146_, 2, v_lctx_144_);
lean_ctor_set(v___x_146_, 3, v_options_145_);
v___x_147_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
lean_ctor_set(v___x_147_, 1, v_msgData_131_);
v___x_148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_148_, 0, v___x_147_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2___boxed(lean_object* v_msgData_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(v_msgData_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_);
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(lean_object* v_msg_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_){
_start:
{
lean_object* v_ref_162_; lean_object* v___x_163_; lean_object* v_a_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_172_; 
v_ref_162_ = lean_ctor_get(v___y_159_, 2);
v___x_163_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(v_msg_156_, v___y_157_, v___y_158_, v___y_159_, v___y_160_);
v_a_164_ = lean_ctor_get(v___x_163_, 0);
v_isSharedCheck_172_ = !lean_is_exclusive(v___x_163_);
if (v_isSharedCheck_172_ == 0)
{
v___x_166_ = v___x_163_;
v_isShared_167_ = v_isSharedCheck_172_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_a_164_);
lean_dec(v___x_163_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_172_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_168_; lean_object* v___x_170_; 
lean_inc(v_ref_162_);
v___x_168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_168_, 0, v_ref_162_);
lean_ctor_set(v___x_168_, 1, v_a_164_);
if (v_isShared_167_ == 0)
{
lean_ctor_set_tag(v___x_166_, 1);
lean_ctor_set(v___x_166_, 0, v___x_168_);
v___x_170_ = v___x_166_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v___x_168_);
v___x_170_ = v_reuseFailAlloc_171_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
return v___x_170_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg___boxed(lean_object* v_msg_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v_res_179_; 
v_res_179_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v_msg_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_);
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_x_180_, lean_object* v_x_181_, lean_object* v_x_182_, lean_object* v_x_183_){
_start:
{
lean_object* v_ks_184_; lean_object* v_vs_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_217_; 
v_ks_184_ = lean_ctor_get(v_x_180_, 0);
v_vs_185_ = lean_ctor_get(v_x_180_, 1);
v_isSharedCheck_217_ = !lean_is_exclusive(v_x_180_);
if (v_isSharedCheck_217_ == 0)
{
v___x_187_ = v_x_180_;
v_isShared_188_ = v_isSharedCheck_217_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_vs_185_);
lean_inc(v_ks_184_);
lean_dec(v_x_180_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_217_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_196_; uint8_t v___x_197_; 
v___x_196_ = lean_array_get_size(v_ks_184_);
v___x_197_ = lean_nat_dec_lt(v_x_181_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
lean_del_object(v___x_187_);
lean_dec(v_x_181_);
v___x_198_ = lean_array_push(v_ks_184_, v_x_182_);
v___x_199_ = lean_array_push(v_vs_185_, v_x_183_);
v___x_200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_198_);
lean_ctor_set(v___x_200_, 1, v___x_199_);
return v___x_200_;
}
else
{
lean_object* v_fst_201_; lean_object* v_snd_202_; lean_object* v_k_x27_203_; lean_object* v_fst_204_; lean_object* v_snd_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_216_; 
v_fst_201_ = lean_ctor_get(v_x_182_, 0);
v_snd_202_ = lean_ctor_get(v_x_182_, 1);
v_k_x27_203_ = lean_array_fget(v_ks_184_, v_x_181_);
v_fst_204_ = lean_ctor_get(v_k_x27_203_, 0);
v_snd_205_ = lean_ctor_get(v_k_x27_203_, 1);
v_isSharedCheck_216_ = !lean_is_exclusive(v_k_x27_203_);
if (v_isSharedCheck_216_ == 0)
{
v___x_207_ = v_k_x27_203_;
v_isShared_208_ = v_isSharedCheck_216_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_snd_205_);
lean_inc(v_fst_204_);
lean_dec(v_k_x27_203_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_216_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
uint8_t v___x_209_; 
v___x_209_ = lean_expr_eqv(v_fst_201_, v_fst_204_);
lean_dec(v_fst_204_);
if (v___x_209_ == 0)
{
lean_del_object(v___x_207_);
lean_dec(v_snd_205_);
goto v___jp_189_;
}
else
{
uint8_t v___x_210_; 
v___x_210_ = lean_expr_eqv(v_snd_202_, v_snd_205_);
lean_dec(v_snd_205_);
if (v___x_210_ == 0)
{
lean_del_object(v___x_207_);
goto v___jp_189_;
}
else
{
lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_214_; 
lean_del_object(v___x_187_);
v___x_211_ = lean_array_fset(v_ks_184_, v_x_181_, v_x_182_);
v___x_212_ = lean_array_fset(v_vs_185_, v_x_181_, v_x_183_);
lean_dec(v_x_181_);
if (v_isShared_208_ == 0)
{
lean_ctor_set_tag(v___x_207_, 1);
lean_ctor_set(v___x_207_, 1, v___x_212_);
lean_ctor_set(v___x_207_, 0, v___x_211_);
v___x_214_ = v___x_207_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v___x_212_);
v___x_214_ = v_reuseFailAlloc_215_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
return v___x_214_;
}
}
}
}
}
v___jp_189_:
{
lean_object* v___x_191_; 
if (v_isShared_188_ == 0)
{
v___x_191_ = v___x_187_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_ks_184_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_vs_185_);
v___x_191_ = v_reuseFailAlloc_195_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_192_ = lean_unsigned_to_nat(1u);
v___x_193_ = lean_nat_add(v_x_181_, v___x_192_);
lean_dec(v_x_181_);
v_x_180_ = v___x_191_;
v_x_181_ = v___x_193_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1___redArg(lean_object* v_n_218_, lean_object* v_k_219_, lean_object* v_v_220_){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_221_ = lean_unsigned_to_nat(0u);
v___x_222_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5___redArg(v_n_218_, v___x_221_, v_k_219_, v_v_220_);
return v___x_222_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_223_; 
v___x_223_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(lean_object* v_x_224_, size_t v_x_225_, size_t v_x_226_, lean_object* v_x_227_, lean_object* v_x_228_){
_start:
{
if (lean_ptr_tag(v_x_224_) == 0)
{
lean_object* v_es_229_; size_t v___x_230_; size_t v___x_231_; lean_object* v_j_232_; lean_object* v___x_233_; uint8_t v___x_234_; 
v_es_229_ = lean_ctor_get(v_x_224_, 0);
v___x_230_ = ((size_t)31ULL);
v___x_231_ = lean_usize_land(v_x_225_, v___x_230_);
v_j_232_ = lean_usize_to_nat(v___x_231_);
v___x_233_ = lean_array_get_size(v_es_229_);
v___x_234_ = lean_nat_dec_lt(v_j_232_, v___x_233_);
if (v___x_234_ == 0)
{
lean_dec(v_j_232_);
lean_dec(v_x_228_);
lean_dec_ref(v_x_227_);
return v_x_224_;
}
else
{
lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_280_; 
lean_inc_ref(v_es_229_);
v_isSharedCheck_280_ = !lean_is_exclusive(v_x_224_);
if (v_isSharedCheck_280_ == 0)
{
lean_object* v_unused_281_; 
v_unused_281_ = lean_ctor_get(v_x_224_, 0);
lean_dec(v_unused_281_);
v___x_236_ = v_x_224_;
v_isShared_237_ = v_isSharedCheck_280_;
goto v_resetjp_235_;
}
else
{
lean_dec(v_x_224_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_280_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v_xs_238_; lean_object* v_v_239_; lean_object* v___x_240_; lean_object* v_xs_x27_241_; lean_object* v___y_243_; 
v_xs_238_ = lean_ensure_exclusive_array(v_es_229_);
v_v_239_ = lean_array_fget_borrowed(v_xs_238_, v_j_232_);
v___x_240_ = lean_box(0);
v_xs_x27_241_ = lean_array_fset_exclusive_no_dec(v_xs_238_, v_j_232_, v___x_240_);
switch(lean_obj_tag(v_v_239_))
{
case 0:
{
lean_object* v_key_248_; lean_object* v_val_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_265_; 
v_key_248_ = lean_ctor_get(v_v_239_, 0);
v_val_249_ = lean_ctor_get(v_v_239_, 1);
v_isSharedCheck_265_ = !lean_is_exclusive(v_v_239_);
if (v_isSharedCheck_265_ == 0)
{
v___x_251_ = v_v_239_;
v_isShared_252_ = v_isSharedCheck_265_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_val_249_);
lean_inc(v_key_248_);
lean_dec(v_v_239_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_265_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v_fst_256_; lean_object* v_snd_257_; lean_object* v_fst_258_; lean_object* v_snd_259_; uint8_t v___x_260_; 
v_fst_256_ = lean_ctor_get(v_x_227_, 0);
v_snd_257_ = lean_ctor_get(v_x_227_, 1);
v_fst_258_ = lean_ctor_get(v_key_248_, 0);
v_snd_259_ = lean_ctor_get(v_key_248_, 1);
v___x_260_ = lean_expr_eqv(v_fst_256_, v_fst_258_);
if (v___x_260_ == 0)
{
lean_del_object(v___x_251_);
goto v___jp_253_;
}
else
{
uint8_t v___x_261_; 
v___x_261_ = lean_expr_eqv(v_snd_257_, v_snd_259_);
if (v___x_261_ == 0)
{
lean_del_object(v___x_251_);
goto v___jp_253_;
}
else
{
lean_object* v___x_263_; 
lean_dec(v_val_249_);
lean_dec(v_key_248_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 1, v_x_228_);
lean_ctor_set(v___x_251_, 0, v_x_227_);
v___x_263_ = v___x_251_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_x_227_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v_x_228_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
v___y_243_ = v___x_263_;
goto v___jp_242_;
}
}
}
v___jp_253_:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_248_, v_val_249_, v_x_227_, v_x_228_);
v___x_255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_255_, 0, v___x_254_);
v___y_243_ = v___x_255_;
goto v___jp_242_;
}
}
}
case 1:
{
lean_object* v_node_266_; lean_object* v___x_268_; uint8_t v_isShared_269_; uint8_t v_isSharedCheck_278_; 
v_node_266_ = lean_ctor_get(v_v_239_, 0);
v_isSharedCheck_278_ = !lean_is_exclusive(v_v_239_);
if (v_isSharedCheck_278_ == 0)
{
v___x_268_ = v_v_239_;
v_isShared_269_ = v_isSharedCheck_278_;
goto v_resetjp_267_;
}
else
{
lean_inc(v_node_266_);
lean_dec(v_v_239_);
v___x_268_ = lean_box(0);
v_isShared_269_ = v_isSharedCheck_278_;
goto v_resetjp_267_;
}
v_resetjp_267_:
{
size_t v___x_270_; size_t v___x_271_; size_t v___x_272_; size_t v___x_273_; lean_object* v___x_274_; lean_object* v___x_276_; 
v___x_270_ = ((size_t)5ULL);
v___x_271_ = lean_usize_shift_right(v_x_225_, v___x_270_);
v___x_272_ = ((size_t)1ULL);
v___x_273_ = lean_usize_add(v_x_226_, v___x_272_);
v___x_274_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_node_266_, v___x_271_, v___x_273_, v_x_227_, v_x_228_);
if (v_isShared_269_ == 0)
{
lean_ctor_set(v___x_268_, 0, v___x_274_);
v___x_276_ = v___x_268_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_274_);
v___x_276_ = v_reuseFailAlloc_277_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
v___y_243_ = v___x_276_;
goto v___jp_242_;
}
}
}
default: 
{
lean_object* v___x_279_; 
v___x_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_279_, 0, v_x_227_);
lean_ctor_set(v___x_279_, 1, v_x_228_);
v___y_243_ = v___x_279_;
goto v___jp_242_;
}
}
v___jp_242_:
{
lean_object* v___x_244_; lean_object* v___x_246_; 
v___x_244_ = lean_array_fset(v_xs_x27_241_, v_j_232_, v___y_243_);
lean_dec(v_j_232_);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 0, v___x_244_);
v___x_246_ = v___x_236_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v___x_244_);
v___x_246_ = v_reuseFailAlloc_247_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
return v___x_246_;
}
}
}
}
}
else
{
lean_object* v_ks_282_; lean_object* v_vs_283_; lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_301_; 
v_ks_282_ = lean_ctor_get(v_x_224_, 0);
v_vs_283_ = lean_ctor_get(v_x_224_, 1);
v_isSharedCheck_301_ = !lean_is_exclusive(v_x_224_);
if (v_isSharedCheck_301_ == 0)
{
v___x_285_ = v_x_224_;
v_isShared_286_ = v_isSharedCheck_301_;
goto v_resetjp_284_;
}
else
{
lean_inc(v_vs_283_);
lean_inc(v_ks_282_);
lean_dec(v_x_224_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_301_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v___x_288_; 
if (v_isShared_286_ == 0)
{
v___x_288_ = v___x_285_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v_ks_282_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_vs_283_);
v___x_288_ = v_reuseFailAlloc_300_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
lean_object* v_newNode_289_; size_t v___x_290_; uint8_t v___x_291_; 
v_newNode_289_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1___redArg(v___x_288_, v_x_227_, v_x_228_);
v___x_290_ = ((size_t)7ULL);
v___x_291_ = lean_usize_dec_le(v___x_290_, v_x_226_);
if (v___x_291_ == 0)
{
lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_292_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_289_);
v___x_293_ = lean_unsigned_to_nat(4u);
v___x_294_ = lean_nat_dec_lt(v___x_292_, v___x_293_);
lean_dec(v___x_292_);
if (v___x_294_ == 0)
{
lean_object* v_ks_295_; lean_object* v_vs_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v_ks_295_ = lean_ctor_get(v_newNode_289_, 0);
lean_inc_ref(v_ks_295_);
v_vs_296_ = lean_ctor_get(v_newNode_289_, 1);
lean_inc_ref(v_vs_296_);
lean_dec_ref(v_newNode_289_);
v___x_297_ = lean_unsigned_to_nat(0u);
v___x_298_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0);
v___x_299_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(v_x_226_, v_ks_295_, v_vs_296_, v___x_297_, v___x_298_);
lean_dec_ref(v_vs_296_);
lean_dec_ref(v_ks_295_);
return v___x_299_;
}
else
{
return v_newNode_289_;
}
}
else
{
return v_newNode_289_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(size_t v_depth_302_, lean_object* v_keys_303_, lean_object* v_vals_304_, lean_object* v_i_305_, lean_object* v_entries_306_){
_start:
{
lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_307_ = lean_array_get_size(v_keys_303_);
v___x_308_ = lean_nat_dec_lt(v_i_305_, v___x_307_);
if (v___x_308_ == 0)
{
lean_dec(v_i_305_);
return v_entries_306_;
}
else
{
lean_object* v_k_309_; lean_object* v_fst_310_; lean_object* v_snd_311_; lean_object* v_v_312_; uint64_t v___x_313_; uint64_t v___x_314_; uint64_t v___x_315_; size_t v_h_316_; size_t v___x_317_; lean_object* v___x_318_; size_t v___x_319_; size_t v___x_320_; size_t v___x_321_; size_t v_h_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v_k_309_ = lean_array_fget_borrowed(v_keys_303_, v_i_305_);
v_fst_310_ = lean_ctor_get(v_k_309_, 0);
v_snd_311_ = lean_ctor_get(v_k_309_, 1);
v_v_312_ = lean_array_fget_borrowed(v_vals_304_, v_i_305_);
v___x_313_ = l_Lean_Expr_hash(v_fst_310_);
v___x_314_ = l_Lean_Expr_hash(v_snd_311_);
v___x_315_ = lean_uint64_mix_hash(v___x_313_, v___x_314_);
v_h_316_ = lean_uint64_to_usize(v___x_315_);
v___x_317_ = ((size_t)5ULL);
v___x_318_ = lean_unsigned_to_nat(1u);
v___x_319_ = ((size_t)1ULL);
v___x_320_ = lean_usize_sub(v_depth_302_, v___x_319_);
v___x_321_ = lean_usize_mul(v___x_317_, v___x_320_);
v_h_322_ = lean_usize_shift_right(v_h_316_, v___x_321_);
v___x_323_ = lean_nat_add(v_i_305_, v___x_318_);
lean_dec(v_i_305_);
lean_inc(v_v_312_);
lean_inc(v_k_309_);
v___x_324_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_entries_306_, v_h_322_, v_depth_302_, v_k_309_, v_v_312_);
v_i_305_ = v___x_323_;
v_entries_306_ = v___x_324_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_326_, lean_object* v_keys_327_, lean_object* v_vals_328_, lean_object* v_i_329_, lean_object* v_entries_330_){
_start:
{
size_t v_depth_boxed_331_; lean_object* v_res_332_; 
v_depth_boxed_331_ = lean_unbox_usize(v_depth_326_);
lean_dec(v_depth_326_);
v_res_332_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(v_depth_boxed_331_, v_keys_327_, v_vals_328_, v_i_329_, v_entries_330_);
lean_dec_ref(v_vals_328_);
lean_dec_ref(v_keys_327_);
return v_res_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___boxed(lean_object* v_x_333_, lean_object* v_x_334_, lean_object* v_x_335_, lean_object* v_x_336_, lean_object* v_x_337_){
_start:
{
size_t v_x_3285__boxed_338_; size_t v_x_3286__boxed_339_; lean_object* v_res_340_; 
v_x_3285__boxed_338_ = lean_unbox_usize(v_x_334_);
lean_dec(v_x_334_);
v_x_3286__boxed_339_ = lean_unbox_usize(v_x_335_);
lean_dec(v_x_335_);
v_res_340_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_333_, v_x_3285__boxed_338_, v_x_3286__boxed_339_, v_x_336_, v_x_337_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(lean_object* v_x_341_, lean_object* v_x_342_, lean_object* v_x_343_){
_start:
{
lean_object* v_fst_344_; lean_object* v_snd_345_; uint64_t v___x_346_; uint64_t v___x_347_; uint64_t v___x_348_; size_t v___x_349_; size_t v___x_350_; lean_object* v___x_351_; 
v_fst_344_ = lean_ctor_get(v_x_342_, 0);
v_snd_345_ = lean_ctor_get(v_x_342_, 1);
v___x_346_ = l_Lean_Expr_hash(v_fst_344_);
v___x_347_ = l_Lean_Expr_hash(v_snd_345_);
v___x_348_ = lean_uint64_mix_hash(v___x_346_, v___x_347_);
v___x_349_ = lean_uint64_to_usize(v___x_348_);
v___x_350_ = ((size_t)1ULL);
v___x_351_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_341_, v___x_349_, v___x_350_, v_x_342_, v_x_343_);
return v___x_351_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1(void){
_start:
{
lean_object* v___x_353_; lean_object* v___x_354_; 
v___x_353_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__0));
v___x_354_ = l_Lean_stringToMessageData(v___x_353_);
return v___x_354_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3(void){
_start:
{
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__2));
v___x_357_ = l_Lean_stringToMessageData(v___x_356_);
return v___x_357_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5(void){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__4));
v___x_360_ = l_Lean_stringToMessageData(v___x_359_);
return v___x_360_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7(void){
_start:
{
lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_362_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__6));
v___x_363_ = l_Lean_stringToMessageData(v___x_362_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object* v_declName_364_, lean_object* v_inst_365_, lean_object* v_inst_x27_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
uint8_t v___y_376_; lean_object* v___y_377_; lean_object* v___y_392_; uint8_t v___y_393_; lean_object* v___y_394_; lean_object* v___y_395_; lean_object* v___y_396_; lean_object* v___y_397_; lean_object* v___y_398_; uint8_t v___y_424_; lean_object* v___y_425_; lean_object* v___y_426_; lean_object* v___y_427_; lean_object* v___y_428_; lean_object* v___y_429_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v_env_451_; uint8_t v___y_453_; uint8_t v___x_472_; 
v___x_449_ = lean_box(0);
v___x_450_ = lean_st_ref_get(v_a_370_);
v_env_451_ = lean_ctor_get(v___x_450_, 0);
lean_inc_ref_n(v_env_451_, 2);
lean_dec(v___x_450_);
v___x_472_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(v_env_451_, v_inst_365_);
if (v___x_472_ == 0)
{
v___y_453_ = v___x_472_;
goto v___jp_452_;
}
else
{
uint8_t v___x_473_; 
lean_inc_ref(v_env_451_);
v___x_473_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(v_env_451_, v_inst_x27_366_);
v___y_453_ = v___x_473_;
goto v___jp_452_;
}
v___jp_372_:
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = lean_box(0);
v___x_374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_374_, 0, v___x_373_);
return v___x_374_;
}
v___jp_375_:
{
if (v___y_376_ == 1)
{
if (lean_obj_tag(v___y_377_) == 1)
{
lean_object* v_val_378_; lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_390_; 
v_val_378_ = lean_ctor_get(v___y_377_, 0);
v_isSharedCheck_390_ = !lean_is_exclusive(v___y_377_);
if (v_isSharedCheck_390_ == 0)
{
v___x_380_ = v___y_377_;
v_isShared_381_ = v_isSharedCheck_390_;
goto v_resetjp_379_;
}
else
{
lean_inc(v_val_378_);
lean_dec(v___y_377_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_390_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_388_; 
v___x_382_ = lean_st_ref_take(v_val_378_);
v___x_383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_383_, 0, v_inst_365_);
lean_ctor_set(v___x_383_, 1, v_inst_x27_366_);
v___x_384_ = lean_box(0);
v___x_385_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(v___x_382_, v___x_383_, v___x_384_);
v___x_386_ = lean_st_ref_put(v_val_378_, v___x_385_);
lean_dec(v_val_378_);
if (v_isShared_381_ == 0)
{
lean_ctor_set_tag(v___x_380_, 0);
lean_ctor_set(v___x_380_, 0, v___x_386_);
v___x_388_ = v___x_380_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v___x_386_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
return v___x_388_;
}
}
}
else
{
lean_dec(v___y_377_);
lean_dec_ref(v_inst_x27_366_);
lean_dec_ref(v_inst_365_);
goto v___jp_372_;
}
}
else
{
lean_dec(v___y_377_);
lean_dec_ref(v_inst_x27_366_);
lean_dec_ref(v_inst_365_);
goto v___jp_372_;
}
}
v___jp_391_:
{
if (lean_ptr_tag(v___y_398_) == 0)
{
lean_object* v_a_399_; uint8_t v___x_400_; 
v_a_399_ = lean_ctor_get(v___y_398_, 0);
lean_inc(v_a_399_);
lean_dec_ref_known(v___y_398_, 1);
v___x_400_ = lean_unbox(v_a_399_);
lean_dec(v_a_399_);
if (v___x_400_ == 0)
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
lean_dec(v___y_395_);
v___x_401_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1);
v___x_402_ = l_Lean_MessageData_ofName(v_declName_364_);
v___x_403_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_403_, 0, v___x_401_);
lean_ctor_set(v___x_403_, 1, v___x_402_);
v___x_404_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3);
v___x_405_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_405_, 0, v___x_403_);
lean_ctor_set(v___x_405_, 1, v___x_404_);
v___x_406_ = l_Lean_indentExpr(v_inst_365_);
v___x_407_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_405_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
v___x_408_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5);
v___x_409_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_407_);
lean_ctor_set(v___x_409_, 1, v___x_408_);
v___x_410_ = l_Lean_indentExpr(v_inst_x27_366_);
v___x_411_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_411_, 0, v___x_409_);
lean_ctor_set(v___x_411_, 1, v___x_410_);
v___x_412_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7);
v___x_413_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_413_, 0, v___x_411_);
lean_ctor_set(v___x_413_, 1, v___x_412_);
v___x_414_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v___x_413_, v___y_392_, v___y_394_, v___y_397_, v___y_396_);
return v___x_414_;
}
else
{
lean_dec(v_declName_364_);
v___y_376_ = v___y_393_;
v___y_377_ = v___y_395_;
goto v___jp_375_;
}
}
else
{
lean_object* v_a_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_422_; 
lean_dec(v___y_395_);
lean_dec_ref(v_inst_x27_366_);
lean_dec_ref(v_inst_365_);
lean_dec(v_declName_364_);
v_a_415_ = lean_ctor_get(v___y_398_, 0);
v_isSharedCheck_422_ = !lean_is_exclusive(v___y_398_);
if (v_isSharedCheck_422_ == 0)
{
v___x_417_ = v___y_398_;
v_isShared_418_ = v_isSharedCheck_422_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_a_415_);
lean_dec(v___y_398_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_422_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v___x_420_; 
if (v_isShared_418_ == 0)
{
v___x_420_ = v___x_417_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v_a_415_);
v___x_420_ = v_reuseFailAlloc_421_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
return v___x_420_;
}
}
}
}
v___jp_423_:
{
lean_object* v___x_430_; uint8_t v_transparency_431_; uint8_t v___x_432_; uint8_t v___x_433_; 
v___x_430_ = l_Lean_Meta_Context_config(v___y_426_);
v_transparency_431_ = lean_ctor_get_uint8(v___x_430_, 9);
lean_dec_ref(v___x_430_);
v___x_432_ = 3;
v___x_433_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_431_, v___x_432_);
if (v___x_433_ == 0)
{
lean_object* v_keyedConfig_434_; uint8_t v_trackZetaDelta_435_; lean_object* v_zetaDeltaSet_436_; lean_object* v_lctx_437_; lean_object* v_localInstances_438_; lean_object* v_defEqCtx_x3f_439_; lean_object* v_synthPendingDepth_440_; lean_object* v_customCanUnfoldPredicate_x3f_441_; uint8_t v_univApprox_442_; uint8_t v_inTypeClassResolution_443_; uint8_t v_cacheInferType_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v_keyedConfig_434_ = lean_ctor_get(v___y_426_, 0);
v_trackZetaDelta_435_ = lean_ctor_get_uint8(v___y_426_, sizeof(void*)*7);
v_zetaDeltaSet_436_ = lean_ctor_get(v___y_426_, 1);
v_lctx_437_ = lean_ctor_get(v___y_426_, 2);
v_localInstances_438_ = lean_ctor_get(v___y_426_, 3);
v_defEqCtx_x3f_439_ = lean_ctor_get(v___y_426_, 4);
v_synthPendingDepth_440_ = lean_ctor_get(v___y_426_, 5);
v_customCanUnfoldPredicate_x3f_441_ = lean_ctor_get(v___y_426_, 6);
v_univApprox_442_ = lean_ctor_get_uint8(v___y_426_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_443_ = lean_ctor_get_uint8(v___y_426_, sizeof(void*)*7 + 2);
v_cacheInferType_444_ = lean_ctor_get_uint8(v___y_426_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_434_);
v___x_445_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_432_, v_keyedConfig_434_);
lean_inc(v_customCanUnfoldPredicate_x3f_441_);
lean_inc(v_synthPendingDepth_440_);
lean_inc(v_defEqCtx_x3f_439_);
lean_inc_ref(v_localInstances_438_);
lean_inc_ref(v_lctx_437_);
lean_inc(v_zetaDeltaSet_436_);
v___x_446_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_446_, 0, v___x_445_);
lean_ctor_set(v___x_446_, 1, v_zetaDeltaSet_436_);
lean_ctor_set(v___x_446_, 2, v_lctx_437_);
lean_ctor_set(v___x_446_, 3, v_localInstances_438_);
lean_ctor_set(v___x_446_, 4, v_defEqCtx_x3f_439_);
lean_ctor_set(v___x_446_, 5, v_synthPendingDepth_440_);
lean_ctor_set(v___x_446_, 6, v_customCanUnfoldPredicate_x3f_441_);
lean_ctor_set_uint8(v___x_446_, sizeof(void*)*7, v_trackZetaDelta_435_);
lean_ctor_set_uint8(v___x_446_, sizeof(void*)*7 + 1, v_univApprox_442_);
lean_ctor_set_uint8(v___x_446_, sizeof(void*)*7 + 2, v_inTypeClassResolution_443_);
lean_ctor_set_uint8(v___x_446_, sizeof(void*)*7 + 3, v_cacheInferType_444_);
lean_inc_ref(v_inst_x27_366_);
lean_inc_ref(v_inst_365_);
v___x_447_ = l_Lean_Meta_isExprDefEq(v_inst_365_, v_inst_x27_366_, v___x_446_, v___y_427_, v___y_428_, v___y_429_);
lean_dec_ref_known(v___x_446_, 7);
v___y_392_ = v___y_426_;
v___y_393_ = v___y_424_;
v___y_394_ = v___y_427_;
v___y_395_ = v___y_425_;
v___y_396_ = v___y_429_;
v___y_397_ = v___y_428_;
v___y_398_ = v___x_447_;
goto v___jp_391_;
}
else
{
lean_object* v___x_448_; 
lean_inc_ref(v_inst_x27_366_);
lean_inc_ref(v_inst_365_);
v___x_448_ = l_Lean_Meta_isExprDefEq(v_inst_365_, v_inst_x27_366_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
v___y_392_ = v___y_426_;
v___y_393_ = v___y_424_;
v___y_394_ = v___y_427_;
v___y_395_ = v___y_425_;
v___y_396_ = v___y_429_;
v___y_397_ = v___y_428_;
v___y_398_ = v___x_448_;
goto v___jp_391_;
}
}
v___jp_452_:
{
lean_object* v___x_454_; lean_object* v_asyncMode_455_; lean_object* v___x_456_; uint8_t v___x_457_; lean_object* v___x_458_; 
v___x_454_ = l_Lean_Meta_Sym_Arith_checkedInstsExt;
v_asyncMode_455_ = lean_ctor_get(v___x_454_, 2);
v___x_456_ = lean_box(0);
v___x_457_ = 0;
v___x_458_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_449_, v___x_454_, v_env_451_, v_asyncMode_455_, v___x_456_, v___x_457_);
lean_dec_ref(v_env_451_);
if (v___y_453_ == 1)
{
if (lean_obj_tag(v___x_458_) == 1)
{
lean_object* v_val_459_; lean_object* v___x_460_; lean_object* v___x_461_; uint8_t v___x_462_; 
v_val_459_ = lean_ctor_get(v___x_458_, 0);
v___x_460_ = lean_st_ref_get(v_val_459_);
lean_inc_ref(v_inst_x27_366_);
lean_inc_ref(v_inst_365_);
v___x_461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_461_, 0, v_inst_365_);
lean_ctor_set(v___x_461_, 1, v_inst_x27_366_);
v___x_462_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v___x_460_, v___x_461_);
lean_dec_ref_known(v___x_461_, 2);
lean_dec(v___x_460_);
if (v___x_462_ == 0)
{
v___y_424_ = v___y_453_;
v___y_425_ = v___x_458_;
v___y_426_ = v_a_367_;
v___y_427_ = v_a_368_;
v___y_428_ = v_a_369_;
v___y_429_ = v_a_370_;
goto v___jp_423_;
}
else
{
lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_470_; 
lean_dec_ref(v_inst_x27_366_);
lean_dec_ref(v_inst_365_);
lean_dec(v_declName_364_);
v_isSharedCheck_470_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_470_ == 0)
{
lean_object* v_unused_471_; 
v_unused_471_ = lean_ctor_get(v___x_458_, 0);
lean_dec(v_unused_471_);
v___x_464_ = v___x_458_;
v_isShared_465_ = v_isSharedCheck_470_;
goto v_resetjp_463_;
}
else
{
lean_dec(v___x_458_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_470_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___x_466_; lean_object* v___x_468_; 
v___x_466_ = lean_box(0);
if (v_isShared_465_ == 0)
{
lean_ctor_set_tag(v___x_464_, 0);
lean_ctor_set(v___x_464_, 0, v___x_466_);
v___x_468_ = v___x_464_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___x_466_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
}
}
else
{
v___y_424_ = v___y_453_;
v___y_425_ = v___x_458_;
v___y_426_ = v_a_367_;
v___y_427_ = v_a_368_;
v___y_428_ = v_a_369_;
v___y_429_ = v_a_370_;
goto v___jp_423_;
}
}
else
{
v___y_424_ = v___y_453_;
v___y_425_ = v___x_458_;
v___y_426_ = v_a_367_;
v___y_427_ = v_a_368_;
v___y_428_ = v_a_369_;
v___y_429_ = v_a_370_;
goto v___jp_423_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed(lean_object* v_declName_474_, lean_object* v_inst_475_, lean_object* v_inst_x27_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_474_, v_inst_475_, v_inst_x27_476_, v_a_477_, v_a_478_, v_a_479_, v_a_480_);
lean_dec(v_a_480_);
lean_dec_ref(v_a_479_);
lean_dec(v_a_478_);
lean_dec_ref(v_a_477_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0(lean_object* v_00_u03b2_483_, lean_object* v_x_484_, lean_object* v_x_485_, lean_object* v_x_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(v_x_484_, v_x_485_, v_x_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1(lean_object* v_00_u03b1_488_, lean_object* v_msg_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_){
_start:
{
lean_object* v___x_495_; 
v___x_495_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v_msg_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___boxed(lean_object* v_00_u03b1_496_, lean_object* v_msg_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1(v_00_u03b1_496_, v_msg_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_);
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
return v_res_503_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2(lean_object* v_00_u03b2_504_, lean_object* v_x_505_, lean_object* v_x_506_){
_start:
{
uint8_t v___x_507_; 
v___x_507_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v_x_505_, v_x_506_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___boxed(lean_object* v_00_u03b2_508_, lean_object* v_x_509_, lean_object* v_x_510_){
_start:
{
uint8_t v_res_511_; lean_object* v_r_512_; 
v_res_511_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2(v_00_u03b2_508_, v_x_509_, v_x_510_);
lean_dec_ref(v_x_510_);
lean_dec_ref(v_x_509_);
v_r_512_ = lean_box(v_res_511_);
return v_r_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0(lean_object* v_00_u03b2_513_, lean_object* v_x_514_, size_t v_x_515_, size_t v_x_516_, lean_object* v_x_517_, lean_object* v_x_518_){
_start:
{
lean_object* v___x_519_; 
v___x_519_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_514_, v_x_515_, v_x_516_, v_x_517_, v_x_518_);
return v___x_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___boxed(lean_object* v_00_u03b2_520_, lean_object* v_x_521_, lean_object* v_x_522_, lean_object* v_x_523_, lean_object* v_x_524_, lean_object* v_x_525_){
_start:
{
size_t v_x_3727__boxed_526_; size_t v_x_3728__boxed_527_; lean_object* v_res_528_; 
v_x_3727__boxed_526_ = lean_unbox_usize(v_x_522_);
lean_dec(v_x_522_);
v_x_3728__boxed_527_ = lean_unbox_usize(v_x_523_);
lean_dec(v_x_523_);
v_res_528_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0(v_00_u03b2_520_, v_x_521_, v_x_3727__boxed_526_, v_x_3728__boxed_527_, v_x_524_, v_x_525_);
return v_res_528_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4(lean_object* v_00_u03b2_529_, lean_object* v_x_530_, size_t v_x_531_, lean_object* v_x_532_){
_start:
{
uint8_t v___x_533_; 
v___x_533_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_530_, v_x_531_, v_x_532_);
return v___x_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___boxed(lean_object* v_00_u03b2_534_, lean_object* v_x_535_, lean_object* v_x_536_, lean_object* v_x_537_){
_start:
{
size_t v_x_3744__boxed_538_; uint8_t v_res_539_; lean_object* v_r_540_; 
v_x_3744__boxed_538_ = lean_unbox_usize(v_x_536_);
lean_dec(v_x_536_);
v_res_539_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4(v_00_u03b2_534_, v_x_535_, v_x_3744__boxed_538_, v_x_537_);
lean_dec_ref(v_x_537_);
lean_dec_ref(v_x_535_);
v_r_540_ = lean_box(v_res_539_);
return v_r_540_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_541_, lean_object* v_n_542_, lean_object* v_k_543_, lean_object* v_v_544_){
_start:
{
lean_object* v___x_545_; 
v___x_545_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1___redArg(v_n_542_, v_k_543_, v_v_544_);
return v___x_545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_546_, size_t v_depth_547_, lean_object* v_keys_548_, lean_object* v_vals_549_, lean_object* v_heq_550_, lean_object* v_i_551_, lean_object* v_entries_552_){
_start:
{
lean_object* v___x_553_; 
v___x_553_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(v_depth_547_, v_keys_548_, v_vals_549_, v_i_551_, v_entries_552_);
return v___x_553_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_554_, lean_object* v_depth_555_, lean_object* v_keys_556_, lean_object* v_vals_557_, lean_object* v_heq_558_, lean_object* v_i_559_, lean_object* v_entries_560_){
_start:
{
size_t v_depth_boxed_561_; lean_object* v_res_562_; 
v_depth_boxed_561_ = lean_unbox_usize(v_depth_555_);
lean_dec(v_depth_555_);
v_res_562_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2(v_00_u03b2_554_, v_depth_boxed_561_, v_keys_556_, v_vals_557_, v_heq_558_, v_i_559_, v_entries_560_);
lean_dec_ref(v_vals_557_);
lean_dec_ref(v_keys_556_);
return v_res_562_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_563_, lean_object* v_keys_564_, lean_object* v_vals_565_, lean_object* v_heq_566_, lean_object* v_i_567_, lean_object* v_k_568_){
_start:
{
uint8_t v___x_569_; 
v___x_569_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(v_keys_564_, v_i_567_, v_k_568_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b2_570_, lean_object* v_keys_571_, lean_object* v_vals_572_, lean_object* v_heq_573_, lean_object* v_i_574_, lean_object* v_k_575_){
_start:
{
uint8_t v_res_576_; lean_object* v_r_577_; 
v_res_576_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7(v_00_u03b2_570_, v_keys_571_, v_vals_572_, v_heq_573_, v_i_574_, v_k_575_);
lean_dec_ref(v_k_575_);
lean_dec_ref(v_vals_572_);
lean_dec_ref(v_keys_571_);
v_r_577_ = lean_box(v_res_576_);
return v_r_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_578_, lean_object* v_x_579_, lean_object* v_x_580_, lean_object* v_x_581_, lean_object* v_x_582_){
_start:
{
lean_object* v___x_583_; 
v___x_583_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5___redArg(v_x_579_, v_x_580_, v_x_581_, v_x_582_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__0(lean_object* v_inst_584_, lean_object* v_declName_585_, lean_object* v___x_586_, lean_object* v_type_587_, lean_object* v_inst_588_, lean_object* v_____r_589_){
_start:
{
lean_object* v_canonExpr_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; 
v_canonExpr_590_ = lean_ctor_get(v_inst_584_, 0);
lean_inc(v_canonExpr_590_);
lean_dec_ref(v_inst_584_);
v___x_591_ = l_Lean_mkConst(v_declName_585_, v___x_586_);
v___x_592_ = l_Lean_mkAppB(v___x_591_, v_type_587_, v_inst_588_);
v___x_593_ = lean_apply_1(v_canonExpr_590_, v___x_592_);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__1(lean_object* v_inst_594_, lean_object* v_declName_595_, lean_object* v___x_596_, lean_object* v_type_597_, lean_object* v_expectedInst_598_, lean_object* v_inst_599_, lean_object* v_toBind_600_, lean_object* v_inst_601_){
_start:
{
lean_object* v___f_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
lean_inc_ref(v_inst_601_);
lean_inc(v_declName_595_);
v___f_602_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_602_, 0, v_inst_594_);
lean_closure_set(v___f_602_, 1, v_declName_595_);
lean_closure_set(v___f_602_, 2, v___x_596_);
lean_closure_set(v___f_602_, 3, v_type_597_);
lean_closure_set(v___f_602_, 4, v_inst_601_);
v___x_603_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_603_, 0, v_declName_595_);
lean_closure_set(v___x_603_, 1, v_inst_601_);
lean_closure_set(v___x_603_, 2, v_expectedInst_598_);
v___x_604_ = lean_apply_2(v_inst_599_, lean_box(0), v___x_603_);
v___x_605_ = lean_apply_4(v_toBind_600_, lean_box(0), lean_box(0), v___x_604_, v___f_602_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(lean_object* v_inst_606_, lean_object* v_inst_607_, lean_object* v_inst_608_, lean_object* v_inst_609_, lean_object* v_type_610_, lean_object* v_u_611_, lean_object* v_instDeclName_612_, lean_object* v_declName_613_, lean_object* v_expectedInst_614_){
_start:
{
lean_object* v_toBind_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___f_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
v_toBind_615_ = lean_ctor_get(v_inst_608_, 1);
lean_inc_n(v_toBind_615_, 2);
v___x_616_ = lean_box(0);
v___x_617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_617_, 0, v_u_611_);
lean_ctor_set(v___x_617_, 1, v___x_616_);
lean_inc_ref(v_type_610_);
lean_inc_ref(v___x_617_);
lean_inc_ref(v_inst_609_);
v___f_618_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__1), 8, 7);
lean_closure_set(v___f_618_, 0, v_inst_609_);
lean_closure_set(v___f_618_, 1, v_declName_613_);
lean_closure_set(v___f_618_, 2, v___x_617_);
lean_closure_set(v___f_618_, 3, v_type_610_);
lean_closure_set(v___f_618_, 4, v_expectedInst_614_);
lean_closure_set(v___f_618_, 5, v_inst_606_);
lean_closure_set(v___f_618_, 6, v_toBind_615_);
v___x_619_ = l_Lean_mkConst(v_instDeclName_612_, v___x_617_);
v___x_620_ = l_Lean_Expr_app___override(v___x_619_, v_type_610_);
v___x_621_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_608_, v_inst_607_, v_inst_609_, v___x_620_);
v___x_622_ = lean_apply_4(v_toBind_615_, lean_box(0), lean_box(0), v___x_621_, v___f_618_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn(lean_object* v_m_623_, lean_object* v_inst_624_, lean_object* v_inst_625_, lean_object* v_inst_626_, lean_object* v_inst_627_, lean_object* v_type_628_, lean_object* v_u_629_, lean_object* v_instDeclName_630_, lean_object* v_declName_631_, lean_object* v_expectedInst_632_){
_start:
{
lean_object* v___x_633_; 
v___x_633_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_624_, v_inst_625_, v_inst_626_, v_inst_627_, v_type_628_, v_u_629_, v_instDeclName_630_, v_declName_631_, v_expectedInst_632_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__0(lean_object* v_inst_634_, lean_object* v_declName_635_, lean_object* v___x_636_, lean_object* v_type_637_, lean_object* v_inst_638_, lean_object* v_____r_639_){
_start:
{
lean_object* v_canonExpr_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
v_canonExpr_640_ = lean_ctor_get(v_inst_634_, 0);
lean_inc(v_canonExpr_640_);
lean_dec_ref(v_inst_634_);
v___x_641_ = l_Lean_mkConst(v_declName_635_, v___x_636_);
lean_inc_ref_n(v_type_637_, 2);
v___x_642_ = l_Lean_mkApp4(v___x_641_, v_type_637_, v_type_637_, v_type_637_, v_inst_638_);
v___x_643_ = lean_apply_1(v_canonExpr_640_, v___x_642_);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__1(lean_object* v_inst_644_, lean_object* v_declName_645_, lean_object* v___x_646_, lean_object* v_type_647_, lean_object* v_expectedInst_648_, lean_object* v_inst_649_, lean_object* v_toBind_650_, lean_object* v_inst_651_){
_start:
{
lean_object* v___f_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
lean_inc_ref(v_inst_651_);
lean_inc(v_declName_645_);
v___f_652_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_652_, 0, v_inst_644_);
lean_closure_set(v___f_652_, 1, v_declName_645_);
lean_closure_set(v___f_652_, 2, v___x_646_);
lean_closure_set(v___f_652_, 3, v_type_647_);
lean_closure_set(v___f_652_, 4, v_inst_651_);
v___x_653_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_653_, 0, v_declName_645_);
lean_closure_set(v___x_653_, 1, v_inst_651_);
lean_closure_set(v___x_653_, 2, v_expectedInst_648_);
v___x_654_ = lean_apply_2(v_inst_649_, lean_box(0), v___x_653_);
v___x_655_ = lean_apply_4(v_toBind_650_, lean_box(0), lean_box(0), v___x_654_, v___f_652_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(lean_object* v_inst_656_, lean_object* v_inst_657_, lean_object* v_inst_658_, lean_object* v_inst_659_, lean_object* v_type_660_, lean_object* v_u_661_, lean_object* v_instDeclName_662_, lean_object* v_declName_663_, lean_object* v_expectedInst_664_){
_start:
{
lean_object* v_toBind_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___f_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v_toBind_665_ = lean_ctor_get(v_inst_658_, 1);
lean_inc_n(v_toBind_665_, 2);
v___x_666_ = lean_box(0);
lean_inc_n(v_u_661_, 2);
v___x_667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_667_, 0, v_u_661_);
lean_ctor_set(v___x_667_, 1, v___x_666_);
v___x_668_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_668_, 0, v_u_661_);
lean_ctor_set(v___x_668_, 1, v___x_667_);
v___x_669_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_669_, 0, v_u_661_);
lean_ctor_set(v___x_669_, 1, v___x_668_);
lean_inc_ref_n(v_type_660_, 3);
lean_inc_ref(v___x_669_);
lean_inc_ref(v_inst_659_);
v___f_670_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__1), 8, 7);
lean_closure_set(v___f_670_, 0, v_inst_659_);
lean_closure_set(v___f_670_, 1, v_declName_663_);
lean_closure_set(v___f_670_, 2, v___x_669_);
lean_closure_set(v___f_670_, 3, v_type_660_);
lean_closure_set(v___f_670_, 4, v_expectedInst_664_);
lean_closure_set(v___f_670_, 5, v_inst_656_);
lean_closure_set(v___f_670_, 6, v_toBind_665_);
v___x_671_ = l_Lean_mkConst(v_instDeclName_662_, v___x_669_);
v___x_672_ = l_Lean_mkApp3(v___x_671_, v_type_660_, v_type_660_, v_type_660_);
v___x_673_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_658_, v_inst_657_, v_inst_659_, v___x_672_);
v___x_674_ = lean_apply_4(v_toBind_665_, lean_box(0), lean_box(0), v___x_673_, v___f_670_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn(lean_object* v_m_675_, lean_object* v_inst_676_, lean_object* v_inst_677_, lean_object* v_inst_678_, lean_object* v_inst_679_, lean_object* v_type_680_, lean_object* v_u_681_, lean_object* v_instDeclName_682_, lean_object* v_declName_683_, lean_object* v_expectedInst_684_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_676_, v_inst_677_, v_inst_678_, v_inst_679_, v_type_680_, v_u_681_, v_instDeclName_682_, v_declName_683_, v_expectedInst_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__0(lean_object* v_inst_686_, lean_object* v___x_687_, lean_object* v___x_688_, lean_object* v_type_689_, lean_object* v___x_690_, lean_object* v_inst_691_, lean_object* v_____r_692_){
_start:
{
lean_object* v_canonExpr_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; 
v_canonExpr_693_ = lean_ctor_get(v_inst_686_, 0);
lean_inc(v_canonExpr_693_);
lean_dec_ref(v_inst_686_);
v___x_694_ = l_Lean_mkConst(v___x_687_, v___x_688_);
lean_inc_ref(v_type_689_);
v___x_695_ = l_Lean_mkApp4(v___x_694_, v_type_689_, v___x_690_, v_type_689_, v_inst_691_);
v___x_696_ = lean_apply_1(v_canonExpr_693_, v___x_695_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1(lean_object* v___x_706_, lean_object* v_type_707_, lean_object* v_semiringInst_708_, lean_object* v___x_709_, lean_object* v_inst_710_, lean_object* v___x_711_, lean_object* v___x_712_, lean_object* v_inst_713_, lean_object* v_toBind_714_, lean_object* v_inst_715_){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v_inst_x27_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___f_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_716_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3));
v___x_717_ = l_Lean_mkConst(v___x_716_, v___x_706_);
lean_inc_ref(v_type_707_);
v_inst_x27_718_ = l_Lean_mkAppB(v___x_717_, v_type_707_, v_semiringInst_708_);
v___x_719_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4));
v___x_720_ = l_Lean_Name_mkStr2(v___x_709_, v___x_719_);
lean_inc_ref(v_inst_715_);
lean_inc(v___x_720_);
v___f_721_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__0), 7, 6);
lean_closure_set(v___f_721_, 0, v_inst_710_);
lean_closure_set(v___f_721_, 1, v___x_720_);
lean_closure_set(v___f_721_, 2, v___x_711_);
lean_closure_set(v___f_721_, 3, v_type_707_);
lean_closure_set(v___f_721_, 4, v___x_712_);
lean_closure_set(v___f_721_, 5, v_inst_715_);
v___x_722_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_722_, 0, v___x_720_);
lean_closure_set(v___x_722_, 1, v_inst_715_);
lean_closure_set(v___x_722_, 2, v_inst_x27_718_);
v___x_723_ = lean_apply_2(v_inst_713_, lean_box(0), v___x_722_);
v___x_724_ = lean_apply_4(v_toBind_714_, lean_box(0), lean_box(0), v___x_723_, v___f_721_);
return v___x_724_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2(void){
_start:
{
lean_object* v___x_728_; lean_object* v___x_729_; 
v___x_728_ = lean_unsigned_to_nat(0u);
v___x_729_ = l_Lean_Level_ofNat(v___x_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(lean_object* v_inst_730_, lean_object* v_inst_731_, lean_object* v_inst_732_, lean_object* v_inst_733_, lean_object* v_u_734_, lean_object* v_type_735_, lean_object* v_semiringInst_736_){
_start:
{
lean_object* v_toBind_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___f_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
v_toBind_737_ = lean_ctor_get(v_inst_732_, 1);
lean_inc_n(v_toBind_737_, 2);
v___x_738_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0));
v___x_739_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1));
v___x_740_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_741_ = lean_box(0);
lean_inc(v_u_734_);
v___x_742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_742_, 0, v_u_734_);
lean_ctor_set(v___x_742_, 1, v___x_741_);
lean_inc_ref(v___x_742_);
v___x_743_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_743_, 0, v___x_740_);
lean_ctor_set(v___x_743_, 1, v___x_742_);
v___x_744_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_744_, 0, v_u_734_);
lean_ctor_set(v___x_744_, 1, v___x_743_);
lean_inc_ref(v___x_744_);
v___x_745_ = l_Lean_mkConst(v___x_739_, v___x_744_);
v___x_746_ = l_Lean_Nat_mkType;
lean_inc_ref(v_inst_733_);
lean_inc_ref_n(v_type_735_, 2);
v___f_747_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1), 10, 9);
lean_closure_set(v___f_747_, 0, v___x_742_);
lean_closure_set(v___f_747_, 1, v_type_735_);
lean_closure_set(v___f_747_, 2, v_semiringInst_736_);
lean_closure_set(v___f_747_, 3, v___x_738_);
lean_closure_set(v___f_747_, 4, v_inst_733_);
lean_closure_set(v___f_747_, 5, v___x_744_);
lean_closure_set(v___f_747_, 6, v___x_746_);
lean_closure_set(v___f_747_, 7, v_inst_730_);
lean_closure_set(v___f_747_, 8, v_toBind_737_);
v___x_748_ = l_Lean_mkApp3(v___x_745_, v_type_735_, v___x_746_, v_type_735_);
v___x_749_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_732_, v_inst_731_, v_inst_733_, v___x_748_);
v___x_750_ = lean_apply_4(v_toBind_737_, lean_box(0), lean_box(0), v___x_749_, v___f_747_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn(lean_object* v_m_751_, lean_object* v_inst_752_, lean_object* v_inst_753_, lean_object* v_inst_754_, lean_object* v_inst_755_, lean_object* v_u_756_, lean_object* v_type_757_, lean_object* v_semiringInst_758_){
_start:
{
lean_object* v___x_759_; 
v___x_759_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_752_, v_inst_753_, v_inst_754_, v_inst_755_, v_u_756_, v_type_757_, v_semiringInst_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__0(lean_object* v___x_760_, lean_object* v___x_761_, lean_object* v___x_762_, lean_object* v_type_763_, lean_object* v_canonExpr_764_, lean_object* v_inst_765_){
_start:
{
lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; 
v___x_766_ = l_Lean_Name_mkStr2(v___x_760_, v___x_761_);
v___x_767_ = l_Lean_mkConst(v___x_766_, v___x_762_);
v___x_768_ = l_Lean_mkAppB(v___x_767_, v_type_763_, v_inst_765_);
v___x_769_ = lean_apply_1(v_canonExpr_764_, v___x_768_);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1(lean_object* v___f_770_, lean_object* v_inst_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = lean_apply_1(v___f_770_, v_inst_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3(lean_object* v_toPure_773_, lean_object* v_val_774_, lean_object* v_toBind_775_, lean_object* v___f_776_, lean_object* v_____r_777_){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = lean_apply_2(v_toPure_773_, lean_box(0), v_val_774_);
v___x_779_ = lean_apply_4(v_toBind_775_, lean_box(0), lean_box(0), v___x_778_, v___f_776_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__2(lean_object* v_toPure_780_, lean_object* v_inst_x27_781_, lean_object* v_toBind_782_, lean_object* v___f_783_, lean_object* v___f_784_, lean_object* v___x_785_, lean_object* v___x_786_, lean_object* v_inst_787_, lean_object* v_____do__lift_788_){
_start:
{
if (!lean_is_scalar(v_____do__lift_788_))
{
lean_object* v_val_791_; lean_object* v___f_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
lean_dec(v___f_783_);
v_val_791_ = lean_ctor_get(v_____do__lift_788_, 0);
lean_inc_n(v_val_791_, 2);
lean_dec_ref_known(v_____do__lift_788_, 1);
lean_inc(v_toBind_782_);
v___f_792_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_792_, 0, v_toPure_780_);
lean_closure_set(v___f_792_, 1, v_val_791_);
lean_closure_set(v___f_792_, 2, v_toBind_782_);
lean_closure_set(v___f_792_, 3, v___f_784_);
v___x_793_ = l_Lean_Name_mkStr2(v___x_785_, v___x_786_);
v___x_794_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_794_, 0, v___x_793_);
lean_closure_set(v___x_794_, 1, v_val_791_);
lean_closure_set(v___x_794_, 2, v_inst_x27_781_);
v___x_795_ = lean_apply_2(v_inst_787_, lean_box(0), v___x_794_);
v___x_796_ = lean_apply_4(v_toBind_782_, lean_box(0), lean_box(0), v___x_795_, v___f_792_);
return v___x_796_;
}
else
{
lean_object* v___x_789_; lean_object* v___x_790_; 
lean_dec(v_inst_787_);
lean_dec_ref(v___x_786_);
lean_dec_ref(v___x_785_);
lean_dec(v___f_784_);
v___x_789_ = lean_apply_2(v_toPure_780_, lean_box(0), v_inst_x27_781_);
v___x_790_ = lean_apply_4(v_toBind_782_, lean_box(0), lean_box(0), v___x_789_, v___f_783_);
return v___x_790_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(lean_object* v_inst_806_, lean_object* v_inst_807_, lean_object* v_inst_808_, lean_object* v_u_809_, lean_object* v_type_810_, lean_object* v_semiringInst_811_){
_start:
{
lean_object* v_toApplicative_812_; lean_object* v_toBind_813_; lean_object* v_canonExpr_814_; lean_object* v_synthInstance_x3f_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_837_; 
v_toApplicative_812_ = lean_ctor_get(v_inst_807_, 0);
lean_inc_ref(v_toApplicative_812_);
v_toBind_813_ = lean_ctor_get(v_inst_807_, 1);
lean_inc(v_toBind_813_);
lean_dec_ref(v_inst_807_);
v_canonExpr_814_ = lean_ctor_get(v_inst_808_, 0);
v_synthInstance_x3f_815_ = lean_ctor_get(v_inst_808_, 1);
v_isSharedCheck_837_ = !lean_is_exclusive(v_inst_808_);
if (v_isSharedCheck_837_ == 0)
{
v___x_817_ = v_inst_808_;
v_isShared_818_ = v_isSharedCheck_837_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_synthInstance_x3f_815_);
lean_inc(v_canonExpr_814_);
lean_dec(v_inst_808_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_837_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v_toPure_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_824_; 
v_toPure_819_ = lean_ctor_get(v_toApplicative_812_, 1);
lean_inc(v_toPure_819_);
lean_dec_ref(v_toApplicative_812_);
v___x_820_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__0));
v___x_821_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1));
v___x_822_ = lean_box(0);
if (v_isShared_818_ == 0)
{
lean_ctor_set_tag(v___x_817_, 1);
lean_ctor_set(v___x_817_, 1, v___x_822_);
lean_ctor_set(v___x_817_, 0, v_u_809_);
v___x_824_ = v___x_817_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v_u_809_);
lean_ctor_set(v_reuseFailAlloc_836_, 1, v___x_822_);
v___x_824_ = v_reuseFailAlloc_836_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
lean_object* v___x_825_; lean_object* v_inst_x27_826_; lean_object* v___x_827_; lean_object* v___f_828_; lean_object* v___f_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v_instType_832_; lean_object* v___x_833_; lean_object* v___f_834_; lean_object* v___x_835_; 
lean_inc_ref_n(v___x_824_, 2);
v___x_825_ = l_Lean_mkConst(v___x_821_, v___x_824_);
lean_inc_ref_n(v_type_810_, 2);
v_inst_x27_826_ = l_Lean_mkAppB(v___x_825_, v_type_810_, v_semiringInst_811_);
v___x_827_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__2));
v___f_828_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_828_, 0, v___x_827_);
lean_closure_set(v___f_828_, 1, v___x_820_);
lean_closure_set(v___f_828_, 2, v___x_824_);
lean_closure_set(v___f_828_, 3, v_type_810_);
lean_closure_set(v___f_828_, 4, v_canonExpr_814_);
v___f_829_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_829_, 0, v___f_828_);
v___x_830_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__3));
v___x_831_ = l_Lean_mkConst(v___x_830_, v___x_824_);
v_instType_832_ = l_Lean_Expr_app___override(v___x_831_, v_type_810_);
v___x_833_ = lean_apply_1(v_synthInstance_x3f_815_, v_instType_832_);
lean_inc_ref(v___f_829_);
lean_inc(v_toBind_813_);
v___f_834_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__2), 9, 8);
lean_closure_set(v___f_834_, 0, v_toPure_819_);
lean_closure_set(v___f_834_, 1, v_inst_x27_826_);
lean_closure_set(v___f_834_, 2, v_toBind_813_);
lean_closure_set(v___f_834_, 3, v___f_829_);
lean_closure_set(v___f_834_, 4, v___f_829_);
lean_closure_set(v___f_834_, 5, v___x_827_);
lean_closure_set(v___f_834_, 6, v___x_820_);
lean_closure_set(v___f_834_, 7, v_inst_806_);
v___x_835_ = lean_apply_4(v_toBind_813_, lean_box(0), lean_box(0), v___x_833_, v___f_834_);
return v___x_835_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn(lean_object* v_m_838_, lean_object* v_inst_839_, lean_object* v_inst_840_, lean_object* v_inst_841_, lean_object* v_u_842_, lean_object* v_type_843_, lean_object* v_semiringInst_844_){
_start:
{
lean_object* v___x_845_; 
v___x_845_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_839_, v_inst_840_, v_inst_841_, v_u_842_, v_type_843_, v_semiringInst_844_);
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0(lean_object* v___x_847_, lean_object* v___x_848_, lean_object* v_scalar_849_, lean_object* v_type_850_, lean_object* v_canonExpr_851_, lean_object* v_inst_852_){
_start:
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_853_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0));
v___x_854_ = l_Lean_Name_mkStr2(v___x_847_, v___x_853_);
v___x_855_ = l_Lean_mkConst(v___x_854_, v___x_848_);
lean_inc_ref(v_type_850_);
v___x_856_ = l_Lean_mkApp4(v___x_855_, v_scalar_849_, v_type_850_, v_type_850_, v_inst_852_);
v___x_857_ = lean_apply_1(v_canonExpr_851_, v___x_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__4(lean_object* v_toPure_858_, lean_object* v_inst_x27_859_, lean_object* v_toBind_860_, lean_object* v___f_861_, lean_object* v___f_862_, lean_object* v___x_863_, lean_object* v_inst_864_, lean_object* v_____do__lift_865_){
_start:
{
if (!lean_is_scalar(v_____do__lift_865_))
{
lean_object* v_val_868_; lean_object* v___f_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; 
lean_dec(v___f_861_);
v_val_868_ = lean_ctor_get(v_____do__lift_865_, 0);
lean_inc_n(v_val_868_, 2);
lean_dec_ref_known(v_____do__lift_865_, 1);
lean_inc(v_toBind_860_);
v___f_869_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_869_, 0, v_toPure_858_);
lean_closure_set(v___f_869_, 1, v_val_868_);
lean_closure_set(v___f_869_, 2, v_toBind_860_);
lean_closure_set(v___f_869_, 3, v___f_862_);
v___x_870_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0));
v___x_871_ = l_Lean_Name_mkStr2(v___x_863_, v___x_870_);
v___x_872_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_872_, 0, v___x_871_);
lean_closure_set(v___x_872_, 1, v_val_868_);
lean_closure_set(v___x_872_, 2, v_inst_x27_859_);
v___x_873_ = lean_apply_2(v_inst_864_, lean_box(0), v___x_872_);
v___x_874_ = lean_apply_4(v_toBind_860_, lean_box(0), lean_box(0), v___x_873_, v___f_869_);
return v___x_874_;
}
else
{
lean_object* v___x_866_; lean_object* v___x_867_; 
lean_dec(v_inst_864_);
lean_dec_ref(v___x_863_);
lean_dec(v___f_862_);
v___x_866_ = lean_apply_2(v_toPure_858_, lean_box(0), v_inst_x27_859_);
v___x_867_ = lean_apply_4(v_toBind_860_, lean_box(0), lean_box(0), v___x_866_, v___f_861_);
return v___x_867_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(lean_object* v_inst_881_, lean_object* v_inst_882_, lean_object* v_inst_883_, lean_object* v_u_884_, lean_object* v_type_885_, lean_object* v_scalar_886_, lean_object* v_expectedSMulInst_887_){
_start:
{
lean_object* v_toApplicative_888_; lean_object* v_toBind_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_922_; 
v_toApplicative_888_ = lean_ctor_get(v_inst_882_, 0);
v_toBind_889_ = lean_ctor_get(v_inst_882_, 1);
v_isSharedCheck_922_ = !lean_is_exclusive(v_inst_882_);
if (v_isSharedCheck_922_ == 0)
{
v___x_891_ = v_inst_882_;
v_isShared_892_ = v_isSharedCheck_922_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_toBind_889_);
lean_inc(v_toApplicative_888_);
lean_dec(v_inst_882_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_922_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v_canonExpr_893_; lean_object* v_synthInstance_x3f_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_921_; 
v_canonExpr_893_ = lean_ctor_get(v_inst_883_, 0);
v_synthInstance_x3f_894_ = lean_ctor_get(v_inst_883_, 1);
v_isSharedCheck_921_ = !lean_is_exclusive(v_inst_883_);
if (v_isSharedCheck_921_ == 0)
{
v___x_896_ = v_inst_883_;
v_isShared_897_ = v_isSharedCheck_921_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_synthInstance_x3f_894_);
lean_inc(v_canonExpr_893_);
lean_dec(v_inst_883_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_921_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_902_; 
v___x_898_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__1));
v___x_899_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_900_ = lean_box(0);
lean_inc(v_u_884_);
if (v_isShared_897_ == 0)
{
lean_ctor_set_tag(v___x_896_, 1);
lean_ctor_set(v___x_896_, 1, v___x_900_);
lean_ctor_set(v___x_896_, 0, v_u_884_);
v___x_902_ = v___x_896_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_920_; 
v_reuseFailAlloc_920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_920_, 0, v_u_884_);
lean_ctor_set(v_reuseFailAlloc_920_, 1, v___x_900_);
v___x_902_ = v_reuseFailAlloc_920_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
lean_object* v___x_904_; 
lean_inc_ref(v___x_902_);
if (v_isShared_892_ == 0)
{
lean_ctor_set_tag(v___x_891_, 1);
lean_ctor_set(v___x_891_, 1, v___x_902_);
lean_ctor_set(v___x_891_, 0, v___x_899_);
v___x_904_ = v___x_891_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v___x_899_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v___x_902_);
v___x_904_ = v_reuseFailAlloc_919_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
lean_object* v___x_905_; lean_object* v_inst_x27_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v_toPure_913_; lean_object* v___f_914_; lean_object* v___f_915_; lean_object* v___x_916_; lean_object* v___f_917_; lean_object* v___x_918_; 
v___x_905_ = l_Lean_mkConst(v___x_898_, v___x_904_);
lean_inc_ref_n(v_type_885_, 3);
lean_inc_ref_n(v_scalar_886_, 2);
v_inst_x27_906_ = l_Lean_mkApp3(v___x_905_, v_scalar_886_, v_type_885_, v_expectedSMulInst_887_);
v___x_907_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__2));
v___x_908_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__3));
v___x_909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_909_, 0, v_u_884_);
lean_ctor_set(v___x_909_, 1, v___x_902_);
v___x_910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_899_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
lean_inc_ref(v___x_910_);
v___x_911_ = l_Lean_mkConst(v___x_908_, v___x_910_);
v___x_912_ = l_Lean_mkApp3(v___x_911_, v_scalar_886_, v_type_885_, v_type_885_);
v_toPure_913_ = lean_ctor_get(v_toApplicative_888_, 1);
lean_inc(v_toPure_913_);
lean_dec_ref(v_toApplicative_888_);
v___f_914_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_914_, 0, v___x_907_);
lean_closure_set(v___f_914_, 1, v___x_910_);
lean_closure_set(v___f_914_, 2, v_scalar_886_);
lean_closure_set(v___f_914_, 3, v_type_885_);
lean_closure_set(v___f_914_, 4, v_canonExpr_893_);
v___f_915_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_915_, 0, v___f_914_);
v___x_916_ = lean_apply_1(v_synthInstance_x3f_894_, v___x_912_);
lean_inc_ref(v___f_915_);
lean_inc(v_toBind_889_);
v___f_917_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__4), 8, 7);
lean_closure_set(v___f_917_, 0, v_toPure_913_);
lean_closure_set(v___f_917_, 1, v_inst_x27_906_);
lean_closure_set(v___f_917_, 2, v_toBind_889_);
lean_closure_set(v___f_917_, 3, v___f_915_);
lean_closure_set(v___f_917_, 4, v___f_915_);
lean_closure_set(v___f_917_, 5, v___x_907_);
lean_closure_set(v___f_917_, 6, v_inst_881_);
v___x_918_ = lean_apply_4(v_toBind_889_, lean_box(0), lean_box(0), v___x_916_, v___f_917_);
return v___x_918_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn(lean_object* v_m_923_, lean_object* v_inst_924_, lean_object* v_inst_925_, lean_object* v_inst_926_, lean_object* v_u_927_, lean_object* v_type_928_, lean_object* v_scalar_929_, lean_object* v_expectedSMulInst_930_){
_start:
{
lean_object* v___x_931_; 
v___x_931_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_924_, v_inst_925_, v_inst_926_, v_u_927_, v_type_928_, v_scalar_929_, v_expectedSMulInst_930_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0(lean_object* v_subFn_932_, lean_object* v_negFn_933_, lean_object* v___x_934_, lean_object* v_type_935_, lean_object* v_u_936_, uint8_t v_integers_937_, lean_object* v_inst_938_, lean_object* v_addFn_939_, lean_object* v_natSMulFn_940_, lean_object* v_zeroNum_941_, lean_object* v_zeroFn_942_, lean_object* v_toPure_943_, lean_object* v_intSMulFn_944_){
_start:
{
lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_945_, 0, v_subFn_932_);
v___x_946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_946_, 0, v_negFn_933_);
v___x_947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_947_, 0, v_intSMulFn_944_);
v___x_948_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v___x_948_, 0, v___x_934_);
lean_ctor_set(v___x_948_, 1, v_type_935_);
lean_ctor_set(v___x_948_, 2, v_u_936_);
lean_ctor_set(v___x_948_, 3, v_inst_938_);
lean_ctor_set(v___x_948_, 4, v_addFn_939_);
lean_ctor_set(v___x_948_, 5, v_natSMulFn_940_);
lean_ctor_set(v___x_948_, 6, v_zeroNum_941_);
lean_ctor_set(v___x_948_, 7, v_zeroFn_942_);
lean_ctor_set(v___x_948_, 8, v___x_945_);
lean_ctor_set(v___x_948_, 9, v___x_946_);
lean_ctor_set(v___x_948_, 10, v___x_947_);
lean_ctor_set_uint8(v___x_948_, sizeof(void*)*11, v_integers_937_);
v___x_949_ = lean_apply_2(v_toPure_943_, lean_box(0), v___x_948_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0___boxed(lean_object* v_subFn_950_, lean_object* v_negFn_951_, lean_object* v___x_952_, lean_object* v_type_953_, lean_object* v_u_954_, lean_object* v_integers_955_, lean_object* v_inst_956_, lean_object* v_addFn_957_, lean_object* v_natSMulFn_958_, lean_object* v_zeroNum_959_, lean_object* v_zeroFn_960_, lean_object* v_toPure_961_, lean_object* v_intSMulFn_962_){
_start:
{
uint8_t v_integers_boxed_963_; lean_object* v_res_964_; 
v_integers_boxed_963_ = lean_unbox(v_integers_955_);
v_res_964_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0(v_subFn_950_, v_negFn_951_, v___x_952_, v_type_953_, v_u_954_, v_integers_boxed_963_, v_inst_956_, v_addFn_957_, v_natSMulFn_958_, v_zeroNum_959_, v_zeroFn_960_, v_toPure_961_, v_intSMulFn_962_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1(lean_object* v_subFn_966_, lean_object* v___x_967_, lean_object* v_type_968_, lean_object* v_u_969_, uint8_t v_integers_970_, lean_object* v_inst_971_, lean_object* v_addFn_972_, lean_object* v_natSMulFn_973_, lean_object* v_zeroNum_974_, lean_object* v_zeroFn_975_, lean_object* v_toPure_976_, lean_object* v___x_977_, lean_object* v___x_978_, lean_object* v___x_979_, lean_object* v___x_980_, lean_object* v_inst_981_, lean_object* v_inst_982_, lean_object* v_inst_983_, lean_object* v_toBind_984_, lean_object* v_negFn_985_){
_start:
{
lean_object* v___x_986_; lean_object* v___f_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_986_ = lean_box(v_integers_970_);
lean_inc_ref(v_inst_971_);
lean_inc(v_u_969_);
lean_inc_ref_n(v_type_968_, 2);
v___f_987_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0___boxed), 13, 12);
lean_closure_set(v___f_987_, 0, v_subFn_966_);
lean_closure_set(v___f_987_, 1, v_negFn_985_);
lean_closure_set(v___f_987_, 2, v___x_967_);
lean_closure_set(v___f_987_, 3, v_type_968_);
lean_closure_set(v___f_987_, 4, v_u_969_);
lean_closure_set(v___f_987_, 5, v___x_986_);
lean_closure_set(v___f_987_, 6, v_inst_971_);
lean_closure_set(v___f_987_, 7, v_addFn_972_);
lean_closure_set(v___f_987_, 8, v_natSMulFn_973_);
lean_closure_set(v___f_987_, 9, v_zeroNum_974_);
lean_closure_set(v___f_987_, 10, v_zeroFn_975_);
lean_closure_set(v___f_987_, 11, v_toPure_976_);
v___x_988_ = l_Lean_Int_mkType;
v___x_989_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___closed__0));
v___x_990_ = l_Lean_Name_mkStr4(v___x_977_, v___x_978_, v___x_979_, v___x_989_);
v___x_991_ = l_Lean_mkConst(v___x_990_, v___x_980_);
v___x_992_ = l_Lean_mkAppB(v___x_991_, v_type_968_, v_inst_971_);
v___x_993_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_981_, v_inst_982_, v_inst_983_, v_u_969_, v_type_968_, v___x_988_, v___x_992_);
v___x_994_ = lean_apply_4(v_toBind_984_, lean_box(0), lean_box(0), v___x_993_, v___f_987_);
return v___x_994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___boxed(lean_object** _args){
lean_object* v_subFn_995_ = _args[0];
lean_object* v___x_996_ = _args[1];
lean_object* v_type_997_ = _args[2];
lean_object* v_u_998_ = _args[3];
lean_object* v_integers_999_ = _args[4];
lean_object* v_inst_1000_ = _args[5];
lean_object* v_addFn_1001_ = _args[6];
lean_object* v_natSMulFn_1002_ = _args[7];
lean_object* v_zeroNum_1003_ = _args[8];
lean_object* v_zeroFn_1004_ = _args[9];
lean_object* v_toPure_1005_ = _args[10];
lean_object* v___x_1006_ = _args[11];
lean_object* v___x_1007_ = _args[12];
lean_object* v___x_1008_ = _args[13];
lean_object* v___x_1009_ = _args[14];
lean_object* v_inst_1010_ = _args[15];
lean_object* v_inst_1011_ = _args[16];
lean_object* v_inst_1012_ = _args[17];
lean_object* v_toBind_1013_ = _args[18];
lean_object* v_negFn_1014_ = _args[19];
_start:
{
uint8_t v_integers_boxed_1015_; lean_object* v_res_1016_; 
v_integers_boxed_1015_ = lean_unbox(v_integers_999_);
v_res_1016_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1(v_subFn_995_, v___x_996_, v_type_997_, v_u_998_, v_integers_boxed_1015_, v_inst_1000_, v_addFn_1001_, v_natSMulFn_1002_, v_zeroNum_1003_, v_zeroFn_1004_, v_toPure_1005_, v___x_1006_, v___x_1007_, v___x_1008_, v___x_1009_, v_inst_1010_, v_inst_1011_, v_inst_1012_, v_toBind_1013_, v_negFn_1014_);
return v_res_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2(lean_object* v___x_1025_, lean_object* v_type_1026_, lean_object* v_u_1027_, uint8_t v_integers_1028_, lean_object* v_inst_1029_, lean_object* v_addFn_1030_, lean_object* v_natSMulFn_1031_, lean_object* v_zeroNum_1032_, lean_object* v_zeroFn_1033_, lean_object* v_toPure_1034_, lean_object* v___x_1035_, lean_object* v___x_1036_, lean_object* v___x_1037_, lean_object* v___x_1038_, lean_object* v_inst_1039_, lean_object* v_inst_1040_, lean_object* v_inst_1041_, lean_object* v_toBind_1042_, lean_object* v___x_1043_, lean_object* v_group_1044_, lean_object* v_inst_1045_, lean_object* v_subFn_1046_){
_start:
{
lean_object* v___x_1047_; lean_object* v___f_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1047_ = lean_box(v_integers_1028_);
lean_inc(v_toBind_1042_);
lean_inc_ref(v_inst_1041_);
lean_inc_ref(v_inst_1040_);
lean_inc(v_inst_1039_);
lean_inc(v___x_1038_);
lean_inc_ref(v___x_1036_);
lean_inc_ref(v___x_1035_);
lean_inc(v_u_1027_);
lean_inc_ref_n(v_type_1026_, 2);
v___f_1048_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___boxed), 20, 19);
lean_closure_set(v___f_1048_, 0, v_subFn_1046_);
lean_closure_set(v___f_1048_, 1, v___x_1025_);
lean_closure_set(v___f_1048_, 2, v_type_1026_);
lean_closure_set(v___f_1048_, 3, v_u_1027_);
lean_closure_set(v___f_1048_, 4, v___x_1047_);
lean_closure_set(v___f_1048_, 5, v_inst_1029_);
lean_closure_set(v___f_1048_, 6, v_addFn_1030_);
lean_closure_set(v___f_1048_, 7, v_natSMulFn_1031_);
lean_closure_set(v___f_1048_, 8, v_zeroNum_1032_);
lean_closure_set(v___f_1048_, 9, v_zeroFn_1033_);
lean_closure_set(v___f_1048_, 10, v_toPure_1034_);
lean_closure_set(v___f_1048_, 11, v___x_1035_);
lean_closure_set(v___f_1048_, 12, v___x_1036_);
lean_closure_set(v___f_1048_, 13, v___x_1037_);
lean_closure_set(v___f_1048_, 14, v___x_1038_);
lean_closure_set(v___f_1048_, 15, v_inst_1039_);
lean_closure_set(v___f_1048_, 16, v_inst_1040_);
lean_closure_set(v___f_1048_, 17, v_inst_1041_);
lean_closure_set(v___f_1048_, 18, v_toBind_1042_);
v___x_1049_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1));
v___x_1050_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3));
v___x_1051_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__4));
v___x_1052_ = l_Lean_Name_mkStr4(v___x_1035_, v___x_1036_, v___x_1043_, v___x_1051_);
v___x_1053_ = l_Lean_mkConst(v___x_1052_, v___x_1038_);
v___x_1054_ = l_Lean_mkAppB(v___x_1053_, v_type_1026_, v_group_1044_);
v___x_1055_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_1039_, v_inst_1045_, v_inst_1040_, v_inst_1041_, v_type_1026_, v_u_1027_, v___x_1049_, v___x_1050_, v___x_1054_);
v___x_1056_ = lean_apply_4(v_toBind_1042_, lean_box(0), lean_box(0), v___x_1055_, v___f_1048_);
return v___x_1056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_1057_ = _args[0];
lean_object* v_type_1058_ = _args[1];
lean_object* v_u_1059_ = _args[2];
lean_object* v_integers_1060_ = _args[3];
lean_object* v_inst_1061_ = _args[4];
lean_object* v_addFn_1062_ = _args[5];
lean_object* v_natSMulFn_1063_ = _args[6];
lean_object* v_zeroNum_1064_ = _args[7];
lean_object* v_zeroFn_1065_ = _args[8];
lean_object* v_toPure_1066_ = _args[9];
lean_object* v___x_1067_ = _args[10];
lean_object* v___x_1068_ = _args[11];
lean_object* v___x_1069_ = _args[12];
lean_object* v___x_1070_ = _args[13];
lean_object* v_inst_1071_ = _args[14];
lean_object* v_inst_1072_ = _args[15];
lean_object* v_inst_1073_ = _args[16];
lean_object* v_toBind_1074_ = _args[17];
lean_object* v___x_1075_ = _args[18];
lean_object* v_group_1076_ = _args[19];
lean_object* v_inst_1077_ = _args[20];
lean_object* v_subFn_1078_ = _args[21];
_start:
{
uint8_t v_integers_boxed_1079_; lean_object* v_res_1080_; 
v_integers_boxed_1079_ = lean_unbox(v_integers_1060_);
v_res_1080_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2(v___x_1057_, v_type_1058_, v_u_1059_, v_integers_boxed_1079_, v_inst_1061_, v_addFn_1062_, v_natSMulFn_1063_, v_zeroNum_1064_, v_zeroFn_1065_, v_toPure_1066_, v___x_1067_, v___x_1068_, v___x_1069_, v___x_1070_, v_inst_1071_, v_inst_1072_, v_inst_1073_, v_toBind_1074_, v___x_1075_, v_group_1076_, v_inst_1077_, v_subFn_1078_);
return v_res_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3(lean_object* v___x_1095_, lean_object* v_type_1096_, lean_object* v_u_1097_, uint8_t v_integers_1098_, lean_object* v_inst_1099_, lean_object* v_addFn_1100_, lean_object* v_natSMulFn_1101_, lean_object* v_zeroFn_1102_, lean_object* v_toPure_1103_, lean_object* v___x_1104_, lean_object* v___x_1105_, lean_object* v___x_1106_, lean_object* v_inst_1107_, lean_object* v_inst_1108_, lean_object* v_inst_1109_, lean_object* v_toBind_1110_, lean_object* v_inst_1111_, lean_object* v_zeroNum_1112_){
_start:
{
lean_object* v___x_1113_; lean_object* v_mod_1114_; 
v___x_1113_ = lean_box(0);
lean_inc_ref(v_zeroFn_1102_);
lean_inc_ref(v_zeroNum_1112_);
lean_inc_ref(v_natSMulFn_1101_);
lean_inc_ref(v_addFn_1100_);
lean_inc_ref(v_inst_1099_);
lean_inc(v_u_1097_);
lean_inc_ref(v_type_1096_);
lean_inc(v___x_1095_);
v_mod_1114_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v_mod_1114_, 0, v___x_1095_);
lean_ctor_set(v_mod_1114_, 1, v_type_1096_);
lean_ctor_set(v_mod_1114_, 2, v_u_1097_);
lean_ctor_set(v_mod_1114_, 3, v_inst_1099_);
lean_ctor_set(v_mod_1114_, 4, v_addFn_1100_);
lean_ctor_set(v_mod_1114_, 5, v_natSMulFn_1101_);
lean_ctor_set(v_mod_1114_, 6, v_zeroNum_1112_);
lean_ctor_set(v_mod_1114_, 7, v_zeroFn_1102_);
lean_ctor_set(v_mod_1114_, 8, v___x_1113_);
lean_ctor_set(v_mod_1114_, 9, v___x_1113_);
lean_ctor_set(v_mod_1114_, 10, v___x_1113_);
lean_ctor_set_uint8(v_mod_1114_, sizeof(void*)*11, v_integers_1098_);
if (v_integers_1098_ == 0)
{
lean_object* v___x_1115_; 
lean_dec_ref(v_zeroNum_1112_);
lean_dec_ref(v_inst_1111_);
lean_dec(v_toBind_1110_);
lean_dec_ref(v_inst_1109_);
lean_dec_ref(v_inst_1108_);
lean_dec(v_inst_1107_);
lean_dec(v___x_1106_);
lean_dec_ref(v___x_1105_);
lean_dec_ref(v___x_1104_);
lean_dec_ref(v_zeroFn_1102_);
lean_dec_ref(v_natSMulFn_1101_);
lean_dec_ref(v_addFn_1100_);
lean_dec_ref(v_inst_1099_);
lean_dec(v_u_1097_);
lean_dec_ref(v_type_1096_);
lean_dec(v___x_1095_);
v___x_1115_ = lean_apply_2(v_toPure_1103_, lean_box(0), v_mod_1114_);
return v___x_1115_;
}
else
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v_group_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___f_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; 
lean_dec_ref_known(v_mod_1114_, 11);
v___x_1116_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__0));
v___x_1117_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__1));
lean_inc_ref_n(v___x_1105_, 2);
lean_inc_ref_n(v___x_1104_, 2);
v___x_1118_ = l_Lean_Name_mkStr4(v___x_1104_, v___x_1105_, v___x_1116_, v___x_1117_);
lean_inc_n(v___x_1106_, 3);
v___x_1119_ = l_Lean_mkConst(v___x_1118_, v___x_1106_);
lean_inc_ref(v_inst_1099_);
lean_inc_ref_n(v_type_1096_, 4);
v_group_1120_ = l_Lean_mkAppB(v___x_1119_, v_type_1096_, v_inst_1099_);
v___x_1121_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3));
v___x_1122_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5));
v___x_1123_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7));
v___x_1124_ = l_Lean_mkConst(v___x_1123_, v___x_1106_);
v___x_1125_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__8));
v___x_1126_ = lean_box(v_integers_1098_);
lean_inc_ref(v_inst_1111_);
lean_inc_ref(v_group_1120_);
lean_inc(v_toBind_1110_);
lean_inc_ref(v_inst_1109_);
lean_inc_ref(v_inst_1108_);
lean_inc(v_inst_1107_);
lean_inc(v_u_1097_);
v___f_1127_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___boxed), 22, 21);
lean_closure_set(v___f_1127_, 0, v___x_1095_);
lean_closure_set(v___f_1127_, 1, v_type_1096_);
lean_closure_set(v___f_1127_, 2, v_u_1097_);
lean_closure_set(v___f_1127_, 3, v___x_1126_);
lean_closure_set(v___f_1127_, 4, v_inst_1099_);
lean_closure_set(v___f_1127_, 5, v_addFn_1100_);
lean_closure_set(v___f_1127_, 6, v_natSMulFn_1101_);
lean_closure_set(v___f_1127_, 7, v_zeroNum_1112_);
lean_closure_set(v___f_1127_, 8, v_zeroFn_1102_);
lean_closure_set(v___f_1127_, 9, v_toPure_1103_);
lean_closure_set(v___f_1127_, 10, v___x_1104_);
lean_closure_set(v___f_1127_, 11, v___x_1105_);
lean_closure_set(v___f_1127_, 12, v___x_1116_);
lean_closure_set(v___f_1127_, 13, v___x_1106_);
lean_closure_set(v___f_1127_, 14, v_inst_1107_);
lean_closure_set(v___f_1127_, 15, v_inst_1108_);
lean_closure_set(v___f_1127_, 16, v_inst_1109_);
lean_closure_set(v___f_1127_, 17, v_toBind_1110_);
lean_closure_set(v___f_1127_, 18, v___x_1125_);
lean_closure_set(v___f_1127_, 19, v_group_1120_);
lean_closure_set(v___f_1127_, 20, v_inst_1111_);
v___x_1128_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__9));
v___x_1129_ = l_Lean_Name_mkStr4(v___x_1104_, v___x_1105_, v___x_1125_, v___x_1128_);
v___x_1130_ = l_Lean_mkConst(v___x_1129_, v___x_1106_);
v___x_1131_ = l_Lean_mkAppB(v___x_1130_, v_type_1096_, v_group_1120_);
v___x_1132_ = l_Lean_mkAppB(v___x_1124_, v_type_1096_, v___x_1131_);
v___x_1133_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1107_, v_inst_1111_, v_inst_1108_, v_inst_1109_, v_type_1096_, v_u_1097_, v___x_1121_, v___x_1122_, v___x_1132_);
v___x_1134_ = lean_apply_4(v_toBind_1110_, lean_box(0), lean_box(0), v___x_1133_, v___f_1127_);
return v___x_1134_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_1135_ = _args[0];
lean_object* v_type_1136_ = _args[1];
lean_object* v_u_1137_ = _args[2];
lean_object* v_integers_1138_ = _args[3];
lean_object* v_inst_1139_ = _args[4];
lean_object* v_addFn_1140_ = _args[5];
lean_object* v_natSMulFn_1141_ = _args[6];
lean_object* v_zeroFn_1142_ = _args[7];
lean_object* v_toPure_1143_ = _args[8];
lean_object* v___x_1144_ = _args[9];
lean_object* v___x_1145_ = _args[10];
lean_object* v___x_1146_ = _args[11];
lean_object* v_inst_1147_ = _args[12];
lean_object* v_inst_1148_ = _args[13];
lean_object* v_inst_1149_ = _args[14];
lean_object* v_toBind_1150_ = _args[15];
lean_object* v_inst_1151_ = _args[16];
lean_object* v_zeroNum_1152_ = _args[17];
_start:
{
uint8_t v_integers_boxed_1153_; lean_object* v_res_1154_; 
v_integers_boxed_1153_ = lean_unbox(v_integers_1138_);
v_res_1154_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3(v___x_1135_, v_type_1136_, v_u_1137_, v_integers_boxed_1153_, v_inst_1139_, v_addFn_1140_, v_natSMulFn_1141_, v_zeroFn_1142_, v_toPure_1143_, v___x_1144_, v___x_1145_, v___x_1146_, v_inst_1147_, v_inst_1148_, v_inst_1149_, v_toBind_1150_, v_inst_1151_, v_zeroNum_1152_);
return v_res_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4(lean_object* v___x_1156_, lean_object* v___x_1157_, lean_object* v_type_1158_, lean_object* v___x_1159_, lean_object* v_canonExpr_1160_, lean_object* v_toBind_1161_, lean_object* v___f_1162_, lean_object* v_ofNatInst_1163_){
_start:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
v___x_1164_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0));
v___x_1165_ = l_Lean_Name_mkStr2(v___x_1156_, v___x_1164_);
v___x_1166_ = l_Lean_mkConst(v___x_1165_, v___x_1157_);
v___x_1167_ = l_Lean_mkApp3(v___x_1166_, v_type_1158_, v___x_1159_, v_ofNatInst_1163_);
v___x_1168_ = lean_apply_1(v_canonExpr_1160_, v___x_1167_);
v___x_1169_ = lean_apply_4(v_toBind_1161_, lean_box(0), lean_box(0), v___x_1168_, v___f_1162_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__5(lean_object* v___f_1170_, lean_object* v_ofNatInst_1171_){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = lean_apply_1(v___f_1170_, v_ofNatInst_1171_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__8(lean_object* v_toPure_1173_, lean_object* v_ofNatInst_x27_1174_, lean_object* v_toBind_1175_, lean_object* v___f_1176_, lean_object* v___f_1177_, lean_object* v___x_1178_, lean_object* v_inst_1179_, lean_object* v_____do__lift_1180_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1180_))
{
lean_object* v_val_1183_; lean_object* v___f_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
lean_dec(v___f_1176_);
v_val_1183_ = lean_ctor_get(v_____do__lift_1180_, 0);
lean_inc_n(v_val_1183_, 2);
lean_dec_ref_known(v_____do__lift_1180_, 1);
lean_inc(v_toBind_1175_);
v___f_1184_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1184_, 0, v_toPure_1173_);
lean_closure_set(v___f_1184_, 1, v_val_1183_);
lean_closure_set(v___f_1184_, 2, v_toBind_1175_);
lean_closure_set(v___f_1184_, 3, v___f_1177_);
v___x_1185_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0));
v___x_1186_ = l_Lean_Name_mkStr2(v___x_1178_, v___x_1185_);
v___x_1187_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_1187_, 0, v___x_1186_);
lean_closure_set(v___x_1187_, 1, v_val_1183_);
lean_closure_set(v___x_1187_, 2, v_ofNatInst_x27_1174_);
v___x_1188_ = lean_apply_2(v_inst_1179_, lean_box(0), v___x_1187_);
v___x_1189_ = lean_apply_4(v_toBind_1175_, lean_box(0), lean_box(0), v___x_1188_, v___f_1184_);
return v___x_1189_;
}
else
{
lean_object* v___x_1181_; lean_object* v___x_1182_; 
lean_dec(v_inst_1179_);
lean_dec_ref(v___x_1178_);
lean_dec(v___f_1177_);
v___x_1181_ = lean_apply_2(v_toPure_1173_, lean_box(0), v_ofNatInst_x27_1174_);
v___x_1182_ = lean_apply_4(v_toBind_1175_, lean_box(0), lean_box(0), v___x_1181_, v___f_1176_);
return v___x_1182_;
}
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3(void){
_start:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___x_1194_ = lean_unsigned_to_nat(0u);
v___x_1195_ = l_Lean_mkRawNatLit(v___x_1194_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6(lean_object* v___x_1196_, lean_object* v___x_1197_, lean_object* v_type_1198_, lean_object* v_zeroInst_1199_, lean_object* v_u_1200_, uint8_t v_integers_1201_, lean_object* v_inst_1202_, lean_object* v_addFn_1203_, lean_object* v_natSMulFn_1204_, lean_object* v_toPure_1205_, lean_object* v___x_1206_, lean_object* v___x_1207_, lean_object* v_inst_1208_, lean_object* v_inst_1209_, lean_object* v_inst_1210_, lean_object* v_toBind_1211_, lean_object* v_inst_1212_, lean_object* v_canonExpr_1213_, lean_object* v_synthInstance_x3f_1214_, lean_object* v_zeroFn_1215_){
_start:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v_ofNatInst_x27_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___f_1225_; lean_object* v___x_1226_; lean_object* v___f_1227_; lean_object* v___f_1228_; lean_object* v___f_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1216_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__0));
v___x_1217_ = l_Lean_Name_mkStr2(v___x_1196_, v___x_1216_);
lean_inc_n(v___x_1197_, 3);
v___x_1218_ = l_Lean_mkConst(v___x_1217_, v___x_1197_);
lean_inc_ref_n(v_type_1198_, 3);
v_ofNatInst_x27_1219_ = l_Lean_mkAppB(v___x_1218_, v_type_1198_, v_zeroInst_1199_);
v___x_1220_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__1));
v___x_1221_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__2));
v___x_1222_ = l_Lean_mkConst(v___x_1221_, v___x_1197_);
v___x_1223_ = lean_unsigned_to_nat(0u);
v___x_1224_ = lean_box(v_integers_1201_);
lean_inc_n(v_toBind_1211_, 3);
lean_inc(v_inst_1208_);
lean_inc(v_toPure_1205_);
v___f_1225_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_1225_, 0, v___x_1223_);
lean_closure_set(v___f_1225_, 1, v_type_1198_);
lean_closure_set(v___f_1225_, 2, v_u_1200_);
lean_closure_set(v___f_1225_, 3, v___x_1224_);
lean_closure_set(v___f_1225_, 4, v_inst_1202_);
lean_closure_set(v___f_1225_, 5, v_addFn_1203_);
lean_closure_set(v___f_1225_, 6, v_natSMulFn_1204_);
lean_closure_set(v___f_1225_, 7, v_zeroFn_1215_);
lean_closure_set(v___f_1225_, 8, v_toPure_1205_);
lean_closure_set(v___f_1225_, 9, v___x_1206_);
lean_closure_set(v___f_1225_, 10, v___x_1207_);
lean_closure_set(v___f_1225_, 11, v___x_1197_);
lean_closure_set(v___f_1225_, 12, v_inst_1208_);
lean_closure_set(v___f_1225_, 13, v_inst_1209_);
lean_closure_set(v___f_1225_, 14, v_inst_1210_);
lean_closure_set(v___f_1225_, 15, v_toBind_1211_);
lean_closure_set(v___f_1225_, 16, v_inst_1212_);
v___x_1226_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3, &l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3_once, _init_l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3);
v___f_1227_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4), 8, 7);
lean_closure_set(v___f_1227_, 0, v___x_1220_);
lean_closure_set(v___f_1227_, 1, v___x_1197_);
lean_closure_set(v___f_1227_, 2, v_type_1198_);
lean_closure_set(v___f_1227_, 3, v___x_1226_);
lean_closure_set(v___f_1227_, 4, v_canonExpr_1213_);
lean_closure_set(v___f_1227_, 5, v_toBind_1211_);
lean_closure_set(v___f_1227_, 6, v___f_1225_);
v___f_1228_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1228_, 0, v___f_1227_);
lean_inc_ref(v___f_1228_);
v___f_1229_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__8), 8, 7);
lean_closure_set(v___f_1229_, 0, v_toPure_1205_);
lean_closure_set(v___f_1229_, 1, v_ofNatInst_x27_1219_);
lean_closure_set(v___f_1229_, 2, v_toBind_1211_);
lean_closure_set(v___f_1229_, 3, v___f_1228_);
lean_closure_set(v___f_1229_, 4, v___f_1228_);
lean_closure_set(v___f_1229_, 5, v___x_1220_);
lean_closure_set(v___f_1229_, 6, v_inst_1208_);
v___x_1230_ = l_Lean_mkAppB(v___x_1222_, v_type_1198_, v___x_1226_);
v___x_1231_ = lean_apply_1(v_synthInstance_x3f_1214_, v___x_1230_);
v___x_1232_ = lean_apply_4(v_toBind_1211_, lean_box(0), lean_box(0), v___x_1231_, v___f_1229_);
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___boxed(lean_object** _args){
lean_object* v___x_1233_ = _args[0];
lean_object* v___x_1234_ = _args[1];
lean_object* v_type_1235_ = _args[2];
lean_object* v_zeroInst_1236_ = _args[3];
lean_object* v_u_1237_ = _args[4];
lean_object* v_integers_1238_ = _args[5];
lean_object* v_inst_1239_ = _args[6];
lean_object* v_addFn_1240_ = _args[7];
lean_object* v_natSMulFn_1241_ = _args[8];
lean_object* v_toPure_1242_ = _args[9];
lean_object* v___x_1243_ = _args[10];
lean_object* v___x_1244_ = _args[11];
lean_object* v_inst_1245_ = _args[12];
lean_object* v_inst_1246_ = _args[13];
lean_object* v_inst_1247_ = _args[14];
lean_object* v_toBind_1248_ = _args[15];
lean_object* v_inst_1249_ = _args[16];
lean_object* v_canonExpr_1250_ = _args[17];
lean_object* v_synthInstance_x3f_1251_ = _args[18];
lean_object* v_zeroFn_1252_ = _args[19];
_start:
{
uint8_t v_integers_boxed_1253_; lean_object* v_res_1254_; 
v_integers_boxed_1253_ = lean_unbox(v_integers_1238_);
v_res_1254_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6(v___x_1233_, v___x_1234_, v_type_1235_, v_zeroInst_1236_, v_u_1237_, v_integers_boxed_1253_, v_inst_1239_, v_addFn_1240_, v_natSMulFn_1241_, v_toPure_1242_, v___x_1243_, v___x_1244_, v_inst_1245_, v_inst_1246_, v_inst_1247_, v_toBind_1248_, v_inst_1249_, v_canonExpr_1250_, v_synthInstance_x3f_1251_, v_zeroFn_1252_);
return v_res_1254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7(lean_object* v___x_1256_, lean_object* v___x_1257_, lean_object* v_type_1258_, lean_object* v_u_1259_, uint8_t v_integers_1260_, lean_object* v_inst_1261_, lean_object* v_addFn_1262_, lean_object* v_natSMulFn_1263_, lean_object* v_toPure_1264_, lean_object* v___x_1265_, lean_object* v___x_1266_, lean_object* v_inst_1267_, lean_object* v_inst_1268_, lean_object* v_inst_1269_, lean_object* v_toBind_1270_, lean_object* v_inst_1271_, lean_object* v_canonExpr_1272_, lean_object* v_synthInstance_x3f_1273_, lean_object* v_zeroInst_1274_){
_start:
{
lean_object* v___x_1275_; lean_object* v___f_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; 
v___x_1275_ = lean_box(v_integers_1260_);
lean_inc(v_canonExpr_1272_);
lean_inc(v_toBind_1270_);
lean_inc_ref(v_zeroInst_1274_);
lean_inc_ref(v_type_1258_);
lean_inc(v___x_1257_);
lean_inc_ref(v___x_1256_);
v___f_1276_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___boxed), 20, 19);
lean_closure_set(v___f_1276_, 0, v___x_1256_);
lean_closure_set(v___f_1276_, 1, v___x_1257_);
lean_closure_set(v___f_1276_, 2, v_type_1258_);
lean_closure_set(v___f_1276_, 3, v_zeroInst_1274_);
lean_closure_set(v___f_1276_, 4, v_u_1259_);
lean_closure_set(v___f_1276_, 5, v___x_1275_);
lean_closure_set(v___f_1276_, 6, v_inst_1261_);
lean_closure_set(v___f_1276_, 7, v_addFn_1262_);
lean_closure_set(v___f_1276_, 8, v_natSMulFn_1263_);
lean_closure_set(v___f_1276_, 9, v_toPure_1264_);
lean_closure_set(v___f_1276_, 10, v___x_1265_);
lean_closure_set(v___f_1276_, 11, v___x_1266_);
lean_closure_set(v___f_1276_, 12, v_inst_1267_);
lean_closure_set(v___f_1276_, 13, v_inst_1268_);
lean_closure_set(v___f_1276_, 14, v_inst_1269_);
lean_closure_set(v___f_1276_, 15, v_toBind_1270_);
lean_closure_set(v___f_1276_, 16, v_inst_1271_);
lean_closure_set(v___f_1276_, 17, v_canonExpr_1272_);
lean_closure_set(v___f_1276_, 18, v_synthInstance_x3f_1273_);
v___x_1277_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0));
v___x_1278_ = l_Lean_Name_mkStr2(v___x_1256_, v___x_1277_);
v___x_1279_ = l_Lean_mkConst(v___x_1278_, v___x_1257_);
v___x_1280_ = l_Lean_mkAppB(v___x_1279_, v_type_1258_, v_zeroInst_1274_);
v___x_1281_ = lean_apply_1(v_canonExpr_1272_, v___x_1280_);
v___x_1282_ = lean_apply_4(v_toBind_1270_, lean_box(0), lean_box(0), v___x_1281_, v___f_1276_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___boxed(lean_object** _args){
lean_object* v___x_1283_ = _args[0];
lean_object* v___x_1284_ = _args[1];
lean_object* v_type_1285_ = _args[2];
lean_object* v_u_1286_ = _args[3];
lean_object* v_integers_1287_ = _args[4];
lean_object* v_inst_1288_ = _args[5];
lean_object* v_addFn_1289_ = _args[6];
lean_object* v_natSMulFn_1290_ = _args[7];
lean_object* v_toPure_1291_ = _args[8];
lean_object* v___x_1292_ = _args[9];
lean_object* v___x_1293_ = _args[10];
lean_object* v_inst_1294_ = _args[11];
lean_object* v_inst_1295_ = _args[12];
lean_object* v_inst_1296_ = _args[13];
lean_object* v_toBind_1297_ = _args[14];
lean_object* v_inst_1298_ = _args[15];
lean_object* v_canonExpr_1299_ = _args[16];
lean_object* v_synthInstance_x3f_1300_ = _args[17];
lean_object* v_zeroInst_1301_ = _args[18];
_start:
{
uint8_t v_integers_boxed_1302_; lean_object* v_res_1303_; 
v_integers_boxed_1302_ = lean_unbox(v_integers_1287_);
v_res_1303_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7(v___x_1283_, v___x_1284_, v_type_1285_, v_u_1286_, v_integers_boxed_1302_, v_inst_1288_, v_addFn_1289_, v_natSMulFn_1290_, v_toPure_1291_, v___x_1292_, v___x_1293_, v_inst_1294_, v_inst_1295_, v_inst_1296_, v_toBind_1297_, v_inst_1298_, v_canonExpr_1299_, v_synthInstance_x3f_1300_, v_zeroInst_1301_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__9(lean_object* v___f_1304_, lean_object* v_zeroInst_1305_){
_start:
{
lean_object* v___x_1306_; 
v___x_1306_ = lean_apply_1(v___f_1304_, v_zeroInst_1305_);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__12(lean_object* v_toPure_1307_, lean_object* v_zeroInst_x27_1308_, lean_object* v_toBind_1309_, lean_object* v___f_1310_, lean_object* v___f_1311_, lean_object* v___x_1312_, lean_object* v_inst_1313_, lean_object* v_____do__lift_1314_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1314_))
{
lean_object* v_val_1317_; lean_object* v___f_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; 
lean_dec(v___f_1310_);
v_val_1317_ = lean_ctor_get(v_____do__lift_1314_, 0);
lean_inc_n(v_val_1317_, 2);
lean_dec_ref_known(v_____do__lift_1314_, 1);
lean_inc(v_toBind_1309_);
v___f_1318_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1318_, 0, v_toPure_1307_);
lean_closure_set(v___f_1318_, 1, v_val_1317_);
lean_closure_set(v___f_1318_, 2, v_toBind_1309_);
lean_closure_set(v___f_1318_, 3, v___f_1311_);
v___x_1319_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0));
v___x_1320_ = l_Lean_Name_mkStr2(v___x_1312_, v___x_1319_);
v___x_1321_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_1321_, 0, v___x_1320_);
lean_closure_set(v___x_1321_, 1, v_val_1317_);
lean_closure_set(v___x_1321_, 2, v_zeroInst_x27_1308_);
v___x_1322_ = lean_apply_2(v_inst_1313_, lean_box(0), v___x_1321_);
v___x_1323_ = lean_apply_4(v_toBind_1309_, lean_box(0), lean_box(0), v___x_1322_, v___f_1318_);
return v___x_1323_;
}
else
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
lean_dec(v_inst_1313_);
lean_dec_ref(v___x_1312_);
lean_dec(v___f_1311_);
v___x_1315_ = lean_apply_2(v_toPure_1307_, lean_box(0), v_zeroInst_x27_1308_);
v___x_1316_ = lean_apply_4(v_toBind_1309_, lean_box(0), lean_box(0), v___x_1315_, v___f_1310_);
return v___x_1316_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10(lean_object* v_inst_1328_, lean_object* v___x_1329_, lean_object* v___x_1330_, lean_object* v___x_1331_, lean_object* v___x_1332_, lean_object* v_type_1333_, lean_object* v_monoid_1334_, lean_object* v_u_1335_, uint8_t v_integers_1336_, lean_object* v_inst_1337_, lean_object* v_addFn_1338_, lean_object* v_toPure_1339_, lean_object* v_inst_1340_, lean_object* v_inst_1341_, lean_object* v_toBind_1342_, lean_object* v_inst_1343_, lean_object* v_natSMulFn_1344_){
_start:
{
lean_object* v_canonExpr_1345_; lean_object* v_synthInstance_x3f_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v_zeroInst_x27_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___f_1353_; lean_object* v___f_1354_; lean_object* v___f_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v_canonExpr_1345_ = lean_ctor_get(v_inst_1328_, 0);
lean_inc(v_canonExpr_1345_);
v_synthInstance_x3f_1346_ = lean_ctor_get(v_inst_1328_, 1);
lean_inc_n(v_synthInstance_x3f_1346_, 2);
v___x_1347_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__0));
lean_inc_ref(v___x_1330_);
lean_inc_ref(v___x_1329_);
v___x_1348_ = l_Lean_Name_mkStr4(v___x_1329_, v___x_1330_, v___x_1331_, v___x_1347_);
lean_inc_n(v___x_1332_, 2);
v___x_1349_ = l_Lean_mkConst(v___x_1348_, v___x_1332_);
lean_inc_ref_n(v_type_1333_, 2);
v_zeroInst_x27_1350_ = l_Lean_mkAppB(v___x_1349_, v_type_1333_, v_monoid_1334_);
v___x_1351_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__1));
v___x_1352_ = lean_box(v_integers_1336_);
lean_inc_n(v_toBind_1342_, 2);
lean_inc(v_inst_1340_);
lean_inc(v_toPure_1339_);
v___f_1353_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___boxed), 19, 18);
lean_closure_set(v___f_1353_, 0, v___x_1351_);
lean_closure_set(v___f_1353_, 1, v___x_1332_);
lean_closure_set(v___f_1353_, 2, v_type_1333_);
lean_closure_set(v___f_1353_, 3, v_u_1335_);
lean_closure_set(v___f_1353_, 4, v___x_1352_);
lean_closure_set(v___f_1353_, 5, v_inst_1337_);
lean_closure_set(v___f_1353_, 6, v_addFn_1338_);
lean_closure_set(v___f_1353_, 7, v_natSMulFn_1344_);
lean_closure_set(v___f_1353_, 8, v_toPure_1339_);
lean_closure_set(v___f_1353_, 9, v___x_1329_);
lean_closure_set(v___f_1353_, 10, v___x_1330_);
lean_closure_set(v___f_1353_, 11, v_inst_1340_);
lean_closure_set(v___f_1353_, 12, v_inst_1341_);
lean_closure_set(v___f_1353_, 13, v_inst_1328_);
lean_closure_set(v___f_1353_, 14, v_toBind_1342_);
lean_closure_set(v___f_1353_, 15, v_inst_1343_);
lean_closure_set(v___f_1353_, 16, v_canonExpr_1345_);
lean_closure_set(v___f_1353_, 17, v_synthInstance_x3f_1346_);
v___f_1354_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__9), 2, 1);
lean_closure_set(v___f_1354_, 0, v___f_1353_);
lean_inc_ref(v___f_1354_);
v___f_1355_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__12), 8, 7);
lean_closure_set(v___f_1355_, 0, v_toPure_1339_);
lean_closure_set(v___f_1355_, 1, v_zeroInst_x27_1350_);
lean_closure_set(v___f_1355_, 2, v_toBind_1342_);
lean_closure_set(v___f_1355_, 3, v___f_1354_);
lean_closure_set(v___f_1355_, 4, v___f_1354_);
lean_closure_set(v___f_1355_, 5, v___x_1351_);
lean_closure_set(v___f_1355_, 6, v_inst_1340_);
v___x_1356_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__2));
v___x_1357_ = l_Lean_mkConst(v___x_1356_, v___x_1332_);
v___x_1358_ = l_Lean_Expr_app___override(v___x_1357_, v_type_1333_);
v___x_1359_ = lean_apply_1(v_synthInstance_x3f_1346_, v___x_1358_);
v___x_1360_ = lean_apply_4(v_toBind_1342_, lean_box(0), lean_box(0), v___x_1359_, v___f_1355_);
return v___x_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_inst_1361_ = _args[0];
lean_object* v___x_1362_ = _args[1];
lean_object* v___x_1363_ = _args[2];
lean_object* v___x_1364_ = _args[3];
lean_object* v___x_1365_ = _args[4];
lean_object* v_type_1366_ = _args[5];
lean_object* v_monoid_1367_ = _args[6];
lean_object* v_u_1368_ = _args[7];
lean_object* v_integers_1369_ = _args[8];
lean_object* v_inst_1370_ = _args[9];
lean_object* v_addFn_1371_ = _args[10];
lean_object* v_toPure_1372_ = _args[11];
lean_object* v_inst_1373_ = _args[12];
lean_object* v_inst_1374_ = _args[13];
lean_object* v_toBind_1375_ = _args[14];
lean_object* v_inst_1376_ = _args[15];
lean_object* v_natSMulFn_1377_ = _args[16];
_start:
{
uint8_t v_integers_boxed_1378_; lean_object* v_res_1379_; 
v_integers_boxed_1378_ = lean_unbox(v_integers_1369_);
v_res_1379_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10(v_inst_1361_, v___x_1362_, v___x_1363_, v___x_1364_, v___x_1365_, v_type_1366_, v_monoid_1367_, v_u_1368_, v_integers_boxed_1378_, v_inst_1370_, v_addFn_1371_, v_toPure_1372_, v_inst_1373_, v_inst_1374_, v_toBind_1375_, v_inst_1376_, v_natSMulFn_1377_);
return v_res_1379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11(lean_object* v_inst_1381_, lean_object* v___x_1382_, lean_object* v___x_1383_, lean_object* v___x_1384_, lean_object* v___x_1385_, lean_object* v_type_1386_, lean_object* v_monoid_1387_, lean_object* v_u_1388_, uint8_t v_integers_1389_, lean_object* v_inst_1390_, lean_object* v_toPure_1391_, lean_object* v_inst_1392_, lean_object* v_inst_1393_, lean_object* v_toBind_1394_, lean_object* v_inst_1395_, lean_object* v___x_1396_, lean_object* v___y_1397_, lean_object* v_addFn_1398_){
_start:
{
lean_object* v___x_1399_; lean_object* v___f_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1399_ = lean_box(v_integers_1389_);
lean_inc(v_toBind_1394_);
lean_inc_ref(v_inst_1393_);
lean_inc(v_inst_1392_);
lean_inc(v_u_1388_);
lean_inc_ref_n(v_type_1386_, 2);
lean_inc(v___x_1385_);
lean_inc_ref(v___x_1383_);
lean_inc_ref(v___x_1382_);
lean_inc_ref(v_inst_1381_);
v___f_1400_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_1400_, 0, v_inst_1381_);
lean_closure_set(v___f_1400_, 1, v___x_1382_);
lean_closure_set(v___f_1400_, 2, v___x_1383_);
lean_closure_set(v___f_1400_, 3, v___x_1384_);
lean_closure_set(v___f_1400_, 4, v___x_1385_);
lean_closure_set(v___f_1400_, 5, v_type_1386_);
lean_closure_set(v___f_1400_, 6, v_monoid_1387_);
lean_closure_set(v___f_1400_, 7, v_u_1388_);
lean_closure_set(v___f_1400_, 8, v___x_1399_);
lean_closure_set(v___f_1400_, 9, v_inst_1390_);
lean_closure_set(v___f_1400_, 10, v_addFn_1398_);
lean_closure_set(v___f_1400_, 11, v_toPure_1391_);
lean_closure_set(v___f_1400_, 12, v_inst_1392_);
lean_closure_set(v___f_1400_, 13, v_inst_1393_);
lean_closure_set(v___f_1400_, 14, v_toBind_1394_);
lean_closure_set(v___f_1400_, 15, v_inst_1395_);
v___x_1401_ = l_Lean_Nat_mkType;
v___x_1402_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___closed__0));
v___x_1403_ = l_Lean_Name_mkStr4(v___x_1382_, v___x_1383_, v___x_1396_, v___x_1402_);
v___x_1404_ = l_Lean_mkConst(v___x_1403_, v___x_1385_);
v___x_1405_ = l_Lean_mkAppB(v___x_1404_, v_type_1386_, v___y_1397_);
v___x_1406_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1392_, v_inst_1393_, v_inst_1381_, v_u_1388_, v_type_1386_, v___x_1401_, v___x_1405_);
v___x_1407_ = lean_apply_4(v_toBind_1394_, lean_box(0), lean_box(0), v___x_1406_, v___f_1400_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_inst_1408_ = _args[0];
lean_object* v___x_1409_ = _args[1];
lean_object* v___x_1410_ = _args[2];
lean_object* v___x_1411_ = _args[3];
lean_object* v___x_1412_ = _args[4];
lean_object* v_type_1413_ = _args[5];
lean_object* v_monoid_1414_ = _args[6];
lean_object* v_u_1415_ = _args[7];
lean_object* v_integers_1416_ = _args[8];
lean_object* v_inst_1417_ = _args[9];
lean_object* v_toPure_1418_ = _args[10];
lean_object* v_inst_1419_ = _args[11];
lean_object* v_inst_1420_ = _args[12];
lean_object* v_toBind_1421_ = _args[13];
lean_object* v_inst_1422_ = _args[14];
lean_object* v___x_1423_ = _args[15];
lean_object* v___y_1424_ = _args[16];
lean_object* v_addFn_1425_ = _args[17];
_start:
{
uint8_t v_integers_boxed_1426_; lean_object* v_res_1427_; 
v_integers_boxed_1426_ = lean_unbox(v_integers_1416_);
v_res_1427_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11(v_inst_1408_, v___x_1409_, v___x_1410_, v___x_1411_, v___x_1412_, v_type_1413_, v_monoid_1414_, v_u_1415_, v_integers_boxed_1426_, v_inst_1417_, v_toPure_1418_, v_inst_1419_, v_inst_1420_, v_toBind_1421_, v_inst_1422_, v___x_1423_, v___y_1424_, v_addFn_1425_);
return v_res_1427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg(lean_object* v_inst_1458_, lean_object* v_inst_1459_, lean_object* v_inst_1460_, lean_object* v_inst_1461_, lean_object* v_type_1462_, lean_object* v_u_1463_, lean_object* v_inst_1464_, uint8_t v_integers_1465_){
_start:
{
lean_object* v_toApplicative_1466_; lean_object* v_toBind_1467_; lean_object* v_toPure_1468_; lean_object* v___y_1470_; 
v_toApplicative_1466_ = lean_ctor_get(v_inst_1460_, 0);
v_toBind_1467_ = lean_ctor_get(v_inst_1460_, 1);
lean_inc(v_toBind_1467_);
v_toPure_1468_ = lean_ctor_get(v_toApplicative_1466_, 1);
if (v_integers_1465_ == 0)
{
lean_inc_ref(v_inst_1464_);
v___y_1470_ = v_inst_1464_;
goto v___jp_1469_;
}
else
{
lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1492_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13));
v___x_1493_ = lean_box(0);
lean_inc(v_u_1463_);
v___x_1494_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1494_, 0, v_u_1463_);
lean_ctor_set(v___x_1494_, 1, v___x_1493_);
v___x_1495_ = l_Lean_mkConst(v___x_1492_, v___x_1494_);
lean_inc_ref(v_inst_1464_);
lean_inc_ref(v_type_1462_);
v___x_1496_ = l_Lean_mkAppB(v___x_1495_, v_type_1462_, v_inst_1464_);
v___y_1470_ = v___x_1496_;
goto v___jp_1469_;
}
v___jp_1469_:
{
lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v_monoid_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___f_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1471_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_));
v___x_1472_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0));
v___x_1473_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__0));
v___x_1474_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2));
v___x_1475_ = lean_box(0);
lean_inc_n(v_u_1463_, 2);
v___x_1476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1476_, 0, v_u_1463_);
lean_ctor_set(v___x_1476_, 1, v___x_1475_);
lean_inc_ref_n(v___x_1476_, 3);
v___x_1477_ = l_Lean_mkConst(v___x_1474_, v___x_1476_);
lean_inc_ref(v___y_1470_);
lean_inc_ref_n(v_type_1462_, 4);
v_monoid_1478_ = l_Lean_mkAppB(v___x_1477_, v_type_1462_, v___y_1470_);
v___x_1479_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_1480_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_1481_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_1482_ = l_Lean_mkConst(v___x_1481_, v___x_1476_);
v___x_1483_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__9));
v___x_1484_ = lean_box(v_integers_1465_);
lean_inc_ref(v_inst_1459_);
lean_inc(v_toBind_1467_);
lean_inc_ref(v_inst_1460_);
lean_inc(v_inst_1458_);
lean_inc(v_toPure_1468_);
lean_inc_ref(v_monoid_1478_);
lean_inc_ref(v_inst_1461_);
v___f_1485_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___boxed), 18, 17);
lean_closure_set(v___f_1485_, 0, v_inst_1461_);
lean_closure_set(v___f_1485_, 1, v___x_1471_);
lean_closure_set(v___f_1485_, 2, v___x_1472_);
lean_closure_set(v___f_1485_, 3, v___x_1483_);
lean_closure_set(v___f_1485_, 4, v___x_1476_);
lean_closure_set(v___f_1485_, 5, v_type_1462_);
lean_closure_set(v___f_1485_, 6, v_monoid_1478_);
lean_closure_set(v___f_1485_, 7, v_u_1463_);
lean_closure_set(v___f_1485_, 8, v___x_1484_);
lean_closure_set(v___f_1485_, 9, v_inst_1464_);
lean_closure_set(v___f_1485_, 10, v_toPure_1468_);
lean_closure_set(v___f_1485_, 11, v_inst_1458_);
lean_closure_set(v___f_1485_, 12, v_inst_1460_);
lean_closure_set(v___f_1485_, 13, v_toBind_1467_);
lean_closure_set(v___f_1485_, 14, v_inst_1459_);
lean_closure_set(v___f_1485_, 15, v___x_1473_);
lean_closure_set(v___f_1485_, 16, v___y_1470_);
v___x_1486_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11));
v___x_1487_ = l_Lean_mkConst(v___x_1486_, v___x_1476_);
v___x_1488_ = l_Lean_mkAppB(v___x_1487_, v_type_1462_, v_monoid_1478_);
v___x_1489_ = l_Lean_mkAppB(v___x_1482_, v_type_1462_, v___x_1488_);
v___x_1490_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1458_, v_inst_1459_, v_inst_1460_, v_inst_1461_, v_type_1462_, v_u_1463_, v___x_1479_, v___x_1480_, v___x_1489_);
v___x_1491_ = lean_apply_4(v_toBind_1467_, lean_box(0), lean_box(0), v___x_1490_, v___f_1485_);
return v___x_1491_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___boxed(lean_object* v_inst_1497_, lean_object* v_inst_1498_, lean_object* v_inst_1499_, lean_object* v_inst_1500_, lean_object* v_type_1501_, lean_object* v_u_1502_, lean_object* v_inst_1503_, lean_object* v_integers_1504_){
_start:
{
uint8_t v_integers_boxed_1505_; lean_object* v_res_1506_; 
v_integers_boxed_1505_ = lean_unbox(v_integers_1504_);
v_res_1506_ = l_Lean_Meta_Sym_Arith_mkModule___redArg(v_inst_1497_, v_inst_1498_, v_inst_1499_, v_inst_1500_, v_type_1501_, v_u_1502_, v_inst_1503_, v_integers_boxed_1505_);
return v_res_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule(lean_object* v_m_1507_, lean_object* v_inst_1508_, lean_object* v_inst_1509_, lean_object* v_inst_1510_, lean_object* v_inst_1511_, lean_object* v_type_1512_, lean_object* v_u_1513_, lean_object* v_inst_1514_, uint8_t v_integers_1515_){
_start:
{
lean_object* v___x_1516_; 
v___x_1516_ = l_Lean_Meta_Sym_Arith_mkModule___redArg(v_inst_1508_, v_inst_1509_, v_inst_1510_, v_inst_1511_, v_type_1512_, v_u_1513_, v_inst_1514_, v_integers_1515_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___boxed(lean_object* v_m_1517_, lean_object* v_inst_1518_, lean_object* v_inst_1519_, lean_object* v_inst_1520_, lean_object* v_inst_1521_, lean_object* v_type_1522_, lean_object* v_u_1523_, lean_object* v_inst_1524_, lean_object* v_integers_1525_){
_start:
{
uint8_t v_integers_boxed_1526_; lean_object* v_res_1527_; 
v_integers_boxed_1526_ = lean_unbox(v_integers_1525_);
v_res_1527_ = l_Lean_Meta_Sym_Arith_mkModule(v_m_1517_, v_inst_1518_, v_inst_1519_, v_inst_1520_, v_inst_1521_, v_type_1522_, v_u_1523_, v_inst_1524_, v_integers_boxed_1526_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__0(lean_object* v_fn_1528_, lean_object* v_s_1529_){
_start:
{
lean_object* v_id_1530_; lean_object* v_type_1531_; lean_object* v_u_1532_; lean_object* v_ringInst_1533_; lean_object* v_semiringInst_1534_; lean_object* v_charInst_x3f_1535_; uint8_t v_symbolicChar_1536_; lean_object* v_addFn_x3f_1537_; lean_object* v_mulFn_x3f_1538_; lean_object* v_subFn_x3f_1539_; lean_object* v_negFn_x3f_1540_; lean_object* v_powFn_x3f_1541_; lean_object* v_intCastFn_x3f_1542_; lean_object* v_natCastFn_x3f_1543_; lean_object* v_intSMulFn_x3f_1544_; lean_object* v_one_x3f_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1553_; 
v_id_1530_ = lean_ctor_get(v_s_1529_, 0);
v_type_1531_ = lean_ctor_get(v_s_1529_, 1);
v_u_1532_ = lean_ctor_get(v_s_1529_, 2);
v_ringInst_1533_ = lean_ctor_get(v_s_1529_, 3);
v_semiringInst_1534_ = lean_ctor_get(v_s_1529_, 4);
v_charInst_x3f_1535_ = lean_ctor_get(v_s_1529_, 5);
v_symbolicChar_1536_ = lean_ctor_get_uint8(v_s_1529_, sizeof(void*)*16);
v_addFn_x3f_1537_ = lean_ctor_get(v_s_1529_, 6);
v_mulFn_x3f_1538_ = lean_ctor_get(v_s_1529_, 7);
v_subFn_x3f_1539_ = lean_ctor_get(v_s_1529_, 8);
v_negFn_x3f_1540_ = lean_ctor_get(v_s_1529_, 9);
v_powFn_x3f_1541_ = lean_ctor_get(v_s_1529_, 10);
v_intCastFn_x3f_1542_ = lean_ctor_get(v_s_1529_, 11);
v_natCastFn_x3f_1543_ = lean_ctor_get(v_s_1529_, 12);
v_intSMulFn_x3f_1544_ = lean_ctor_get(v_s_1529_, 14);
v_one_x3f_1545_ = lean_ctor_get(v_s_1529_, 15);
v_isSharedCheck_1553_ = !lean_is_exclusive(v_s_1529_);
if (v_isSharedCheck_1553_ == 0)
{
lean_object* v_unused_1554_; 
v_unused_1554_ = lean_ctor_get(v_s_1529_, 13);
lean_dec(v_unused_1554_);
v___x_1547_ = v_s_1529_;
v_isShared_1548_ = v_isSharedCheck_1553_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_one_x3f_1545_);
lean_inc(v_intSMulFn_x3f_1544_);
lean_inc(v_natCastFn_x3f_1543_);
lean_inc(v_intCastFn_x3f_1542_);
lean_inc(v_powFn_x3f_1541_);
lean_inc(v_negFn_x3f_1540_);
lean_inc(v_subFn_x3f_1539_);
lean_inc(v_mulFn_x3f_1538_);
lean_inc(v_addFn_x3f_1537_);
lean_inc(v_charInst_x3f_1535_);
lean_inc(v_semiringInst_1534_);
lean_inc(v_ringInst_1533_);
lean_inc(v_u_1532_);
lean_inc(v_type_1531_);
lean_inc(v_id_1530_);
lean_dec(v_s_1529_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1553_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1549_; lean_object* v___x_1551_; 
v___x_1549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1549_, 0, v_fn_1528_);
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 13, v___x_1549_);
v___x_1551_ = v___x_1547_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_id_1530_);
lean_ctor_set(v_reuseFailAlloc_1552_, 1, v_type_1531_);
lean_ctor_set(v_reuseFailAlloc_1552_, 2, v_u_1532_);
lean_ctor_set(v_reuseFailAlloc_1552_, 3, v_ringInst_1533_);
lean_ctor_set(v_reuseFailAlloc_1552_, 4, v_semiringInst_1534_);
lean_ctor_set(v_reuseFailAlloc_1552_, 5, v_charInst_x3f_1535_);
lean_ctor_set(v_reuseFailAlloc_1552_, 6, v_addFn_x3f_1537_);
lean_ctor_set(v_reuseFailAlloc_1552_, 7, v_mulFn_x3f_1538_);
lean_ctor_set(v_reuseFailAlloc_1552_, 8, v_subFn_x3f_1539_);
lean_ctor_set(v_reuseFailAlloc_1552_, 9, v_negFn_x3f_1540_);
lean_ctor_set(v_reuseFailAlloc_1552_, 10, v_powFn_x3f_1541_);
lean_ctor_set(v_reuseFailAlloc_1552_, 11, v_intCastFn_x3f_1542_);
lean_ctor_set(v_reuseFailAlloc_1552_, 12, v_natCastFn_x3f_1543_);
lean_ctor_set(v_reuseFailAlloc_1552_, 13, v___x_1549_);
lean_ctor_set(v_reuseFailAlloc_1552_, 14, v_intSMulFn_x3f_1544_);
lean_ctor_set(v_reuseFailAlloc_1552_, 15, v_one_x3f_1545_);
lean_ctor_set_uint8(v_reuseFailAlloc_1552_, sizeof(void*)*16, v_symbolicChar_1536_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1(lean_object* v_toPure_1555_, lean_object* v_fn_1556_, lean_object* v_____r_1557_){
_start:
{
lean_object* v___x_1558_; 
v___x_1558_ = lean_apply_2(v_toPure_1555_, lean_box(0), v_fn_1556_);
return v___x_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__2(lean_object* v_toPure_1559_, lean_object* v_modifyRing_1560_, lean_object* v_toBind_1561_, lean_object* v_fn_1562_){
_start:
{
lean_object* v___f_1563_; lean_object* v___f_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
lean_inc_ref(v_fn_1562_);
v___f_1563_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1563_, 0, v_fn_1562_);
v___f_1564_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1564_, 0, v_toPure_1559_);
lean_closure_set(v___f_1564_, 1, v_fn_1562_);
v___x_1565_ = lean_apply_1(v_modifyRing_1560_, v___f_1563_);
v___x_1566_ = lean_apply_4(v_toBind_1561_, lean_box(0), lean_box(0), v___x_1565_, v___f_1564_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3(lean_object* v_toPure_1572_, lean_object* v_inst_1573_, lean_object* v_inst_1574_, lean_object* v_inst_1575_, lean_object* v_toBind_1576_, lean_object* v___f_1577_, lean_object* v_ring_1578_){
_start:
{
lean_object* v_natSMulFn_x3f_1579_; 
v_natSMulFn_x3f_1579_ = lean_ctor_get(v_ring_1578_, 13);
if (lean_obj_tag(v_natSMulFn_x3f_1579_) == 1)
{
lean_object* v_val_1580_; lean_object* v___x_1581_; 
lean_inc_ref(v_natSMulFn_x3f_1579_);
lean_dec_ref(v_ring_1578_);
lean_dec(v___f_1577_);
lean_dec(v_toBind_1576_);
lean_dec_ref(v_inst_1575_);
lean_dec_ref(v_inst_1574_);
lean_dec(v_inst_1573_);
v_val_1580_ = lean_ctor_get(v_natSMulFn_x3f_1579_, 0);
lean_inc(v_val_1580_);
lean_dec_ref_known(v_natSMulFn_x3f_1579_, 1);
v___x_1581_ = lean_apply_2(v_toPure_1572_, lean_box(0), v_val_1580_);
return v___x_1581_;
}
else
{
lean_object* v_type_1582_; lean_object* v_u_1583_; lean_object* v_semiringInst_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; 
lean_dec(v_toPure_1572_);
v_type_1582_ = lean_ctor_get(v_ring_1578_, 1);
lean_inc_ref_n(v_type_1582_, 2);
v_u_1583_ = lean_ctor_get(v_ring_1578_, 2);
lean_inc_n(v_u_1583_, 2);
v_semiringInst_1584_ = lean_ctor_get(v_ring_1578_, 4);
lean_inc_ref(v_semiringInst_1584_);
lean_dec_ref(v_ring_1578_);
v___x_1585_ = l_Lean_Nat_mkType;
v___x_1586_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0));
v___x_1587_ = lean_box(0);
v___x_1588_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1588_, 0, v_u_1583_);
lean_ctor_set(v___x_1588_, 1, v___x_1587_);
v___x_1589_ = l_Lean_mkConst(v___x_1586_, v___x_1588_);
v___x_1590_ = l_Lean_mkAppB(v___x_1589_, v_type_1582_, v_semiringInst_1584_);
v___x_1591_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1573_, v_inst_1574_, v_inst_1575_, v_u_1583_, v_type_1582_, v___x_1585_, v___x_1590_);
v___x_1592_ = lean_apply_4(v_toBind_1576_, lean_box(0), lean_box(0), v___x_1591_, v___f_1577_);
return v___x_1592_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg(lean_object* v_inst_1593_, lean_object* v_inst_1594_, lean_object* v_inst_1595_, lean_object* v_inst_1596_){
_start:
{
lean_object* v_toApplicative_1597_; lean_object* v_toBind_1598_; lean_object* v_getRing_1599_; lean_object* v_modifyRing_1600_; lean_object* v_toPure_1601_; lean_object* v___f_1602_; lean_object* v___f_1603_; lean_object* v___x_1604_; 
v_toApplicative_1597_ = lean_ctor_get(v_inst_1594_, 0);
v_toBind_1598_ = lean_ctor_get(v_inst_1594_, 1);
lean_inc_n(v_toBind_1598_, 3);
v_getRing_1599_ = lean_ctor_get(v_inst_1596_, 0);
lean_inc(v_getRing_1599_);
v_modifyRing_1600_ = lean_ctor_get(v_inst_1596_, 1);
lean_inc(v_modifyRing_1600_);
lean_dec_ref(v_inst_1596_);
v_toPure_1601_ = lean_ctor_get(v_toApplicative_1597_, 1);
lean_inc_n(v_toPure_1601_, 2);
v___f_1602_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1602_, 0, v_toPure_1601_);
lean_closure_set(v___f_1602_, 1, v_modifyRing_1600_);
lean_closure_set(v___f_1602_, 2, v_toBind_1598_);
v___f_1603_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3), 7, 6);
lean_closure_set(v___f_1603_, 0, v_toPure_1601_);
lean_closure_set(v___f_1603_, 1, v_inst_1593_);
lean_closure_set(v___f_1603_, 2, v_inst_1594_);
lean_closure_set(v___f_1603_, 3, v_inst_1595_);
lean_closure_set(v___f_1603_, 4, v_toBind_1598_);
lean_closure_set(v___f_1603_, 5, v___f_1602_);
v___x_1604_ = lean_apply_4(v_toBind_1598_, lean_box(0), lean_box(0), v_getRing_1599_, v___f_1603_);
return v___x_1604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn(lean_object* v_m_1605_, lean_object* v_inst_1606_, lean_object* v_inst_1607_, lean_object* v_inst_1608_, lean_object* v_inst_1609_){
_start:
{
lean_object* v___x_1610_; 
v___x_1610_ = l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg(v_inst_1606_, v_inst_1607_, v_inst_1608_, v_inst_1609_);
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__0(lean_object* v_fn_1611_, lean_object* v_s_1612_){
_start:
{
lean_object* v_id_1613_; lean_object* v_type_1614_; lean_object* v_u_1615_; lean_object* v_ringInst_1616_; lean_object* v_semiringInst_1617_; lean_object* v_charInst_x3f_1618_; uint8_t v_symbolicChar_1619_; lean_object* v_addFn_x3f_1620_; lean_object* v_mulFn_x3f_1621_; lean_object* v_subFn_x3f_1622_; lean_object* v_negFn_x3f_1623_; lean_object* v_powFn_x3f_1624_; lean_object* v_intCastFn_x3f_1625_; lean_object* v_natCastFn_x3f_1626_; lean_object* v_natSMulFn_x3f_1627_; lean_object* v_one_x3f_1628_; lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1636_; 
v_id_1613_ = lean_ctor_get(v_s_1612_, 0);
v_type_1614_ = lean_ctor_get(v_s_1612_, 1);
v_u_1615_ = lean_ctor_get(v_s_1612_, 2);
v_ringInst_1616_ = lean_ctor_get(v_s_1612_, 3);
v_semiringInst_1617_ = lean_ctor_get(v_s_1612_, 4);
v_charInst_x3f_1618_ = lean_ctor_get(v_s_1612_, 5);
v_symbolicChar_1619_ = lean_ctor_get_uint8(v_s_1612_, sizeof(void*)*16);
v_addFn_x3f_1620_ = lean_ctor_get(v_s_1612_, 6);
v_mulFn_x3f_1621_ = lean_ctor_get(v_s_1612_, 7);
v_subFn_x3f_1622_ = lean_ctor_get(v_s_1612_, 8);
v_negFn_x3f_1623_ = lean_ctor_get(v_s_1612_, 9);
v_powFn_x3f_1624_ = lean_ctor_get(v_s_1612_, 10);
v_intCastFn_x3f_1625_ = lean_ctor_get(v_s_1612_, 11);
v_natCastFn_x3f_1626_ = lean_ctor_get(v_s_1612_, 12);
v_natSMulFn_x3f_1627_ = lean_ctor_get(v_s_1612_, 13);
v_one_x3f_1628_ = lean_ctor_get(v_s_1612_, 15);
v_isSharedCheck_1636_ = !lean_is_exclusive(v_s_1612_);
if (v_isSharedCheck_1636_ == 0)
{
lean_object* v_unused_1637_; 
v_unused_1637_ = lean_ctor_get(v_s_1612_, 14);
lean_dec(v_unused_1637_);
v___x_1630_ = v_s_1612_;
v_isShared_1631_ = v_isSharedCheck_1636_;
goto v_resetjp_1629_;
}
else
{
lean_inc(v_one_x3f_1628_);
lean_inc(v_natSMulFn_x3f_1627_);
lean_inc(v_natCastFn_x3f_1626_);
lean_inc(v_intCastFn_x3f_1625_);
lean_inc(v_powFn_x3f_1624_);
lean_inc(v_negFn_x3f_1623_);
lean_inc(v_subFn_x3f_1622_);
lean_inc(v_mulFn_x3f_1621_);
lean_inc(v_addFn_x3f_1620_);
lean_inc(v_charInst_x3f_1618_);
lean_inc(v_semiringInst_1617_);
lean_inc(v_ringInst_1616_);
lean_inc(v_u_1615_);
lean_inc(v_type_1614_);
lean_inc(v_id_1613_);
lean_dec(v_s_1612_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1636_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v___x_1632_; lean_object* v___x_1634_; 
v___x_1632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1632_, 0, v_fn_1611_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 14, v___x_1632_);
v___x_1634_ = v___x_1630_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v_id_1613_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v_type_1614_);
lean_ctor_set(v_reuseFailAlloc_1635_, 2, v_u_1615_);
lean_ctor_set(v_reuseFailAlloc_1635_, 3, v_ringInst_1616_);
lean_ctor_set(v_reuseFailAlloc_1635_, 4, v_semiringInst_1617_);
lean_ctor_set(v_reuseFailAlloc_1635_, 5, v_charInst_x3f_1618_);
lean_ctor_set(v_reuseFailAlloc_1635_, 6, v_addFn_x3f_1620_);
lean_ctor_set(v_reuseFailAlloc_1635_, 7, v_mulFn_x3f_1621_);
lean_ctor_set(v_reuseFailAlloc_1635_, 8, v_subFn_x3f_1622_);
lean_ctor_set(v_reuseFailAlloc_1635_, 9, v_negFn_x3f_1623_);
lean_ctor_set(v_reuseFailAlloc_1635_, 10, v_powFn_x3f_1624_);
lean_ctor_set(v_reuseFailAlloc_1635_, 11, v_intCastFn_x3f_1625_);
lean_ctor_set(v_reuseFailAlloc_1635_, 12, v_natCastFn_x3f_1626_);
lean_ctor_set(v_reuseFailAlloc_1635_, 13, v_natSMulFn_x3f_1627_);
lean_ctor_set(v_reuseFailAlloc_1635_, 14, v___x_1632_);
lean_ctor_set(v_reuseFailAlloc_1635_, 15, v_one_x3f_1628_);
lean_ctor_set_uint8(v_reuseFailAlloc_1635_, sizeof(void*)*16, v_symbolicChar_1619_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__2(lean_object* v_toPure_1638_, lean_object* v_modifyRing_1639_, lean_object* v_toBind_1640_, lean_object* v_fn_1641_){
_start:
{
lean_object* v___f_1642_; lean_object* v___f_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
lean_inc_ref(v_fn_1641_);
v___f_1642_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1642_, 0, v_fn_1641_);
v___f_1643_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1643_, 0, v_toPure_1638_);
lean_closure_set(v___f_1643_, 1, v_fn_1641_);
v___x_1644_ = lean_apply_1(v_modifyRing_1639_, v___f_1642_);
v___x_1645_ = lean_apply_4(v_toBind_1640_, lean_box(0), lean_box(0), v___x_1644_, v___f_1643_);
return v___x_1645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1(lean_object* v_toPure_1652_, lean_object* v_inst_1653_, lean_object* v_inst_1654_, lean_object* v_inst_1655_, lean_object* v_toBind_1656_, lean_object* v___f_1657_, lean_object* v_ring_1658_){
_start:
{
lean_object* v_intSMulFn_x3f_1659_; 
v_intSMulFn_x3f_1659_ = lean_ctor_get(v_ring_1658_, 14);
if (lean_obj_tag(v_intSMulFn_x3f_1659_) == 1)
{
lean_object* v_val_1660_; lean_object* v___x_1661_; 
lean_inc_ref(v_intSMulFn_x3f_1659_);
lean_dec_ref(v_ring_1658_);
lean_dec(v___f_1657_);
lean_dec(v_toBind_1656_);
lean_dec_ref(v_inst_1655_);
lean_dec_ref(v_inst_1654_);
lean_dec(v_inst_1653_);
v_val_1660_ = lean_ctor_get(v_intSMulFn_x3f_1659_, 0);
lean_inc(v_val_1660_);
lean_dec_ref_known(v_intSMulFn_x3f_1659_, 1);
v___x_1661_ = lean_apply_2(v_toPure_1652_, lean_box(0), v_val_1660_);
return v___x_1661_;
}
else
{
lean_object* v_type_1662_; lean_object* v_u_1663_; lean_object* v_ringInst_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; 
lean_dec(v_toPure_1652_);
v_type_1662_ = lean_ctor_get(v_ring_1658_, 1);
lean_inc_ref_n(v_type_1662_, 2);
v_u_1663_ = lean_ctor_get(v_ring_1658_, 2);
lean_inc_n(v_u_1663_, 2);
v_ringInst_1664_ = lean_ctor_get(v_ring_1658_, 3);
lean_inc_ref(v_ringInst_1664_);
lean_dec_ref(v_ring_1658_);
v___x_1665_ = l_Lean_Int_mkType;
v___x_1666_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1));
v___x_1667_ = lean_box(0);
v___x_1668_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1668_, 0, v_u_1663_);
lean_ctor_set(v___x_1668_, 1, v___x_1667_);
v___x_1669_ = l_Lean_mkConst(v___x_1666_, v___x_1668_);
v___x_1670_ = l_Lean_mkAppB(v___x_1669_, v_type_1662_, v_ringInst_1664_);
v___x_1671_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1653_, v_inst_1654_, v_inst_1655_, v_u_1663_, v_type_1662_, v___x_1665_, v___x_1670_);
v___x_1672_ = lean_apply_4(v_toBind_1656_, lean_box(0), lean_box(0), v___x_1671_, v___f_1657_);
return v___x_1672_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg(lean_object* v_inst_1673_, lean_object* v_inst_1674_, lean_object* v_inst_1675_, lean_object* v_inst_1676_){
_start:
{
lean_object* v_toApplicative_1677_; lean_object* v_toBind_1678_; lean_object* v_getRing_1679_; lean_object* v_modifyRing_1680_; lean_object* v_toPure_1681_; lean_object* v___f_1682_; lean_object* v___f_1683_; lean_object* v___x_1684_; 
v_toApplicative_1677_ = lean_ctor_get(v_inst_1674_, 0);
v_toBind_1678_ = lean_ctor_get(v_inst_1674_, 1);
lean_inc_n(v_toBind_1678_, 3);
v_getRing_1679_ = lean_ctor_get(v_inst_1676_, 0);
lean_inc(v_getRing_1679_);
v_modifyRing_1680_ = lean_ctor_get(v_inst_1676_, 1);
lean_inc(v_modifyRing_1680_);
lean_dec_ref(v_inst_1676_);
v_toPure_1681_ = lean_ctor_get(v_toApplicative_1677_, 1);
lean_inc_n(v_toPure_1681_, 2);
v___f_1682_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1682_, 0, v_toPure_1681_);
lean_closure_set(v___f_1682_, 1, v_modifyRing_1680_);
lean_closure_set(v___f_1682_, 2, v_toBind_1678_);
v___f_1683_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1), 7, 6);
lean_closure_set(v___f_1683_, 0, v_toPure_1681_);
lean_closure_set(v___f_1683_, 1, v_inst_1673_);
lean_closure_set(v___f_1683_, 2, v_inst_1674_);
lean_closure_set(v___f_1683_, 3, v_inst_1675_);
lean_closure_set(v___f_1683_, 4, v_toBind_1678_);
lean_closure_set(v___f_1683_, 5, v___f_1682_);
v___x_1684_ = lean_apply_4(v_toBind_1678_, lean_box(0), lean_box(0), v_getRing_1679_, v___f_1683_);
return v___x_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn(lean_object* v_m_1685_, lean_object* v_inst_1686_, lean_object* v_inst_1687_, lean_object* v_inst_1688_, lean_object* v_inst_1689_){
_start:
{
lean_object* v___x_1690_; 
v___x_1690_ = l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg(v_inst_1686_, v_inst_1687_, v_inst_1688_, v_inst_1689_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__0(lean_object* v_addFn_1691_, lean_object* v_s_1692_){
_start:
{
lean_object* v_id_1693_; lean_object* v_type_1694_; lean_object* v_u_1695_; lean_object* v_ringInst_1696_; lean_object* v_semiringInst_1697_; lean_object* v_charInst_x3f_1698_; uint8_t v_symbolicChar_1699_; lean_object* v_mulFn_x3f_1700_; lean_object* v_subFn_x3f_1701_; lean_object* v_negFn_x3f_1702_; lean_object* v_powFn_x3f_1703_; lean_object* v_intCastFn_x3f_1704_; lean_object* v_natCastFn_x3f_1705_; lean_object* v_natSMulFn_x3f_1706_; lean_object* v_intSMulFn_x3f_1707_; lean_object* v_one_x3f_1708_; lean_object* v___x_1710_; uint8_t v_isShared_1711_; uint8_t v_isSharedCheck_1716_; 
v_id_1693_ = lean_ctor_get(v_s_1692_, 0);
v_type_1694_ = lean_ctor_get(v_s_1692_, 1);
v_u_1695_ = lean_ctor_get(v_s_1692_, 2);
v_ringInst_1696_ = lean_ctor_get(v_s_1692_, 3);
v_semiringInst_1697_ = lean_ctor_get(v_s_1692_, 4);
v_charInst_x3f_1698_ = lean_ctor_get(v_s_1692_, 5);
v_symbolicChar_1699_ = lean_ctor_get_uint8(v_s_1692_, sizeof(void*)*16);
v_mulFn_x3f_1700_ = lean_ctor_get(v_s_1692_, 7);
v_subFn_x3f_1701_ = lean_ctor_get(v_s_1692_, 8);
v_negFn_x3f_1702_ = lean_ctor_get(v_s_1692_, 9);
v_powFn_x3f_1703_ = lean_ctor_get(v_s_1692_, 10);
v_intCastFn_x3f_1704_ = lean_ctor_get(v_s_1692_, 11);
v_natCastFn_x3f_1705_ = lean_ctor_get(v_s_1692_, 12);
v_natSMulFn_x3f_1706_ = lean_ctor_get(v_s_1692_, 13);
v_intSMulFn_x3f_1707_ = lean_ctor_get(v_s_1692_, 14);
v_one_x3f_1708_ = lean_ctor_get(v_s_1692_, 15);
v_isSharedCheck_1716_ = !lean_is_exclusive(v_s_1692_);
if (v_isSharedCheck_1716_ == 0)
{
lean_object* v_unused_1717_; 
v_unused_1717_ = lean_ctor_get(v_s_1692_, 6);
lean_dec(v_unused_1717_);
v___x_1710_ = v_s_1692_;
v_isShared_1711_ = v_isSharedCheck_1716_;
goto v_resetjp_1709_;
}
else
{
lean_inc(v_one_x3f_1708_);
lean_inc(v_intSMulFn_x3f_1707_);
lean_inc(v_natSMulFn_x3f_1706_);
lean_inc(v_natCastFn_x3f_1705_);
lean_inc(v_intCastFn_x3f_1704_);
lean_inc(v_powFn_x3f_1703_);
lean_inc(v_negFn_x3f_1702_);
lean_inc(v_subFn_x3f_1701_);
lean_inc(v_mulFn_x3f_1700_);
lean_inc(v_charInst_x3f_1698_);
lean_inc(v_semiringInst_1697_);
lean_inc(v_ringInst_1696_);
lean_inc(v_u_1695_);
lean_inc(v_type_1694_);
lean_inc(v_id_1693_);
lean_dec(v_s_1692_);
v___x_1710_ = lean_box(0);
v_isShared_1711_ = v_isSharedCheck_1716_;
goto v_resetjp_1709_;
}
v_resetjp_1709_:
{
lean_object* v___x_1712_; lean_object* v___x_1714_; 
v___x_1712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1712_, 0, v_addFn_1691_);
if (v_isShared_1711_ == 0)
{
lean_ctor_set(v___x_1710_, 6, v___x_1712_);
v___x_1714_ = v___x_1710_;
goto v_reusejp_1713_;
}
else
{
lean_object* v_reuseFailAlloc_1715_; 
v_reuseFailAlloc_1715_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1715_, 0, v_id_1693_);
lean_ctor_set(v_reuseFailAlloc_1715_, 1, v_type_1694_);
lean_ctor_set(v_reuseFailAlloc_1715_, 2, v_u_1695_);
lean_ctor_set(v_reuseFailAlloc_1715_, 3, v_ringInst_1696_);
lean_ctor_set(v_reuseFailAlloc_1715_, 4, v_semiringInst_1697_);
lean_ctor_set(v_reuseFailAlloc_1715_, 5, v_charInst_x3f_1698_);
lean_ctor_set(v_reuseFailAlloc_1715_, 6, v___x_1712_);
lean_ctor_set(v_reuseFailAlloc_1715_, 7, v_mulFn_x3f_1700_);
lean_ctor_set(v_reuseFailAlloc_1715_, 8, v_subFn_x3f_1701_);
lean_ctor_set(v_reuseFailAlloc_1715_, 9, v_negFn_x3f_1702_);
lean_ctor_set(v_reuseFailAlloc_1715_, 10, v_powFn_x3f_1703_);
lean_ctor_set(v_reuseFailAlloc_1715_, 11, v_intCastFn_x3f_1704_);
lean_ctor_set(v_reuseFailAlloc_1715_, 12, v_natCastFn_x3f_1705_);
lean_ctor_set(v_reuseFailAlloc_1715_, 13, v_natSMulFn_x3f_1706_);
lean_ctor_set(v_reuseFailAlloc_1715_, 14, v_intSMulFn_x3f_1707_);
lean_ctor_set(v_reuseFailAlloc_1715_, 15, v_one_x3f_1708_);
lean_ctor_set_uint8(v_reuseFailAlloc_1715_, sizeof(void*)*16, v_symbolicChar_1699_);
v___x_1714_ = v_reuseFailAlloc_1715_;
goto v_reusejp_1713_;
}
v_reusejp_1713_:
{
return v___x_1714_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1(lean_object* v_toPure_1718_, lean_object* v_addFn_1719_, lean_object* v_____r_1720_){
_start:
{
lean_object* v___x_1721_; 
v___x_1721_ = lean_apply_2(v_toPure_1718_, lean_box(0), v_addFn_1719_);
return v___x_1721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__2(lean_object* v_toPure_1722_, lean_object* v_modifyRing_1723_, lean_object* v_toBind_1724_, lean_object* v_addFn_1725_){
_start:
{
lean_object* v___f_1726_; lean_object* v___f_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; 
lean_inc_ref(v_addFn_1725_);
v___f_1726_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1726_, 0, v_addFn_1725_);
v___f_1727_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1727_, 0, v_toPure_1722_);
lean_closure_set(v___f_1727_, 1, v_addFn_1725_);
v___x_1728_ = lean_apply_1(v_modifyRing_1723_, v___f_1726_);
v___x_1729_ = lean_apply_4(v_toBind_1724_, lean_box(0), lean_box(0), v___x_1728_, v___f_1727_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3(lean_object* v_toPure_1735_, lean_object* v_inst_1736_, lean_object* v_inst_1737_, lean_object* v_inst_1738_, lean_object* v_inst_1739_, lean_object* v_toBind_1740_, lean_object* v___f_1741_, lean_object* v_ring_1742_){
_start:
{
lean_object* v_addFn_x3f_1743_; 
v_addFn_x3f_1743_ = lean_ctor_get(v_ring_1742_, 6);
if (lean_obj_tag(v_addFn_x3f_1743_) == 1)
{
lean_object* v_val_1744_; lean_object* v___x_1745_; 
lean_inc_ref(v_addFn_x3f_1743_);
lean_dec_ref(v_ring_1742_);
lean_dec(v___f_1741_);
lean_dec(v_toBind_1740_);
lean_dec_ref(v_inst_1739_);
lean_dec_ref(v_inst_1738_);
lean_dec_ref(v_inst_1737_);
lean_dec(v_inst_1736_);
v_val_1744_ = lean_ctor_get(v_addFn_x3f_1743_, 0);
lean_inc(v_val_1744_);
lean_dec_ref_known(v_addFn_x3f_1743_, 1);
v___x_1745_ = lean_apply_2(v_toPure_1735_, lean_box(0), v_val_1744_);
return v___x_1745_;
}
else
{
lean_object* v_type_1746_; lean_object* v_u_1747_; lean_object* v_semiringInst_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v_expectedInst_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
lean_dec(v_toPure_1735_);
v_type_1746_ = lean_ctor_get(v_ring_1742_, 1);
lean_inc_ref_n(v_type_1746_, 3);
v_u_1747_ = lean_ctor_get(v_ring_1742_, 2);
lean_inc_n(v_u_1747_, 2);
v_semiringInst_1748_ = lean_ctor_get(v_ring_1742_, 4);
lean_inc_ref(v_semiringInst_1748_);
lean_dec_ref(v_ring_1742_);
v___x_1749_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_1750_ = lean_box(0);
v___x_1751_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1751_, 0, v_u_1747_);
lean_ctor_set(v___x_1751_, 1, v___x_1750_);
lean_inc_ref(v___x_1751_);
v___x_1752_ = l_Lean_mkConst(v___x_1749_, v___x_1751_);
v___x_1753_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0));
v___x_1754_ = l_Lean_mkConst(v___x_1753_, v___x_1751_);
v___x_1755_ = l_Lean_mkAppB(v___x_1754_, v_type_1746_, v_semiringInst_1748_);
v_expectedInst_1756_ = l_Lean_mkAppB(v___x_1752_, v_type_1746_, v___x_1755_);
v___x_1757_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_1758_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_1759_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1736_, v_inst_1737_, v_inst_1738_, v_inst_1739_, v_type_1746_, v_u_1747_, v___x_1757_, v___x_1758_, v_expectedInst_1756_);
v___x_1760_ = lean_apply_4(v_toBind_1740_, lean_box(0), lean_box(0), v___x_1759_, v___f_1741_);
return v___x_1760_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg(lean_object* v_inst_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_, lean_object* v_inst_1764_, lean_object* v_inst_1765_){
_start:
{
lean_object* v_toApplicative_1766_; lean_object* v_toBind_1767_; lean_object* v_getRing_1768_; lean_object* v_modifyRing_1769_; lean_object* v_toPure_1770_; lean_object* v___f_1771_; lean_object* v___f_1772_; lean_object* v___x_1773_; 
v_toApplicative_1766_ = lean_ctor_get(v_inst_1763_, 0);
v_toBind_1767_ = lean_ctor_get(v_inst_1763_, 1);
lean_inc_n(v_toBind_1767_, 3);
v_getRing_1768_ = lean_ctor_get(v_inst_1765_, 0);
lean_inc(v_getRing_1768_);
v_modifyRing_1769_ = lean_ctor_get(v_inst_1765_, 1);
lean_inc(v_modifyRing_1769_);
lean_dec_ref(v_inst_1765_);
v_toPure_1770_ = lean_ctor_get(v_toApplicative_1766_, 1);
lean_inc_n(v_toPure_1770_, 2);
v___f_1771_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1771_, 0, v_toPure_1770_);
lean_closure_set(v___f_1771_, 1, v_modifyRing_1769_);
lean_closure_set(v___f_1771_, 2, v_toBind_1767_);
v___f_1772_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1772_, 0, v_toPure_1770_);
lean_closure_set(v___f_1772_, 1, v_inst_1761_);
lean_closure_set(v___f_1772_, 2, v_inst_1762_);
lean_closure_set(v___f_1772_, 3, v_inst_1763_);
lean_closure_set(v___f_1772_, 4, v_inst_1764_);
lean_closure_set(v___f_1772_, 5, v_toBind_1767_);
lean_closure_set(v___f_1772_, 6, v___f_1771_);
v___x_1773_ = lean_apply_4(v_toBind_1767_, lean_box(0), lean_box(0), v_getRing_1768_, v___f_1772_);
return v___x_1773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn(lean_object* v_m_1774_, lean_object* v_inst_1775_, lean_object* v_inst_1776_, lean_object* v_inst_1777_, lean_object* v_inst_1778_, lean_object* v_inst_1779_){
_start:
{
lean_object* v___x_1780_; 
v___x_1780_ = l_Lean_Meta_Sym_Arith_getAddFn___redArg(v_inst_1775_, v_inst_1776_, v_inst_1777_, v_inst_1778_, v_inst_1779_);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__0(lean_object* v_mulFn_1781_, lean_object* v_s_1782_){
_start:
{
lean_object* v_id_1783_; lean_object* v_type_1784_; lean_object* v_u_1785_; lean_object* v_ringInst_1786_; lean_object* v_semiringInst_1787_; lean_object* v_charInst_x3f_1788_; uint8_t v_symbolicChar_1789_; lean_object* v_addFn_x3f_1790_; lean_object* v_subFn_x3f_1791_; lean_object* v_negFn_x3f_1792_; lean_object* v_powFn_x3f_1793_; lean_object* v_intCastFn_x3f_1794_; lean_object* v_natCastFn_x3f_1795_; lean_object* v_natSMulFn_x3f_1796_; lean_object* v_intSMulFn_x3f_1797_; lean_object* v_one_x3f_1798_; lean_object* v___x_1800_; uint8_t v_isShared_1801_; uint8_t v_isSharedCheck_1806_; 
v_id_1783_ = lean_ctor_get(v_s_1782_, 0);
v_type_1784_ = lean_ctor_get(v_s_1782_, 1);
v_u_1785_ = lean_ctor_get(v_s_1782_, 2);
v_ringInst_1786_ = lean_ctor_get(v_s_1782_, 3);
v_semiringInst_1787_ = lean_ctor_get(v_s_1782_, 4);
v_charInst_x3f_1788_ = lean_ctor_get(v_s_1782_, 5);
v_symbolicChar_1789_ = lean_ctor_get_uint8(v_s_1782_, sizeof(void*)*16);
v_addFn_x3f_1790_ = lean_ctor_get(v_s_1782_, 6);
v_subFn_x3f_1791_ = lean_ctor_get(v_s_1782_, 8);
v_negFn_x3f_1792_ = lean_ctor_get(v_s_1782_, 9);
v_powFn_x3f_1793_ = lean_ctor_get(v_s_1782_, 10);
v_intCastFn_x3f_1794_ = lean_ctor_get(v_s_1782_, 11);
v_natCastFn_x3f_1795_ = lean_ctor_get(v_s_1782_, 12);
v_natSMulFn_x3f_1796_ = lean_ctor_get(v_s_1782_, 13);
v_intSMulFn_x3f_1797_ = lean_ctor_get(v_s_1782_, 14);
v_one_x3f_1798_ = lean_ctor_get(v_s_1782_, 15);
v_isSharedCheck_1806_ = !lean_is_exclusive(v_s_1782_);
if (v_isSharedCheck_1806_ == 0)
{
lean_object* v_unused_1807_; 
v_unused_1807_ = lean_ctor_get(v_s_1782_, 7);
lean_dec(v_unused_1807_);
v___x_1800_ = v_s_1782_;
v_isShared_1801_ = v_isSharedCheck_1806_;
goto v_resetjp_1799_;
}
else
{
lean_inc(v_one_x3f_1798_);
lean_inc(v_intSMulFn_x3f_1797_);
lean_inc(v_natSMulFn_x3f_1796_);
lean_inc(v_natCastFn_x3f_1795_);
lean_inc(v_intCastFn_x3f_1794_);
lean_inc(v_powFn_x3f_1793_);
lean_inc(v_negFn_x3f_1792_);
lean_inc(v_subFn_x3f_1791_);
lean_inc(v_addFn_x3f_1790_);
lean_inc(v_charInst_x3f_1788_);
lean_inc(v_semiringInst_1787_);
lean_inc(v_ringInst_1786_);
lean_inc(v_u_1785_);
lean_inc(v_type_1784_);
lean_inc(v_id_1783_);
lean_dec(v_s_1782_);
v___x_1800_ = lean_box(0);
v_isShared_1801_ = v_isSharedCheck_1806_;
goto v_resetjp_1799_;
}
v_resetjp_1799_:
{
lean_object* v___x_1802_; lean_object* v___x_1804_; 
v___x_1802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1802_, 0, v_mulFn_1781_);
if (v_isShared_1801_ == 0)
{
lean_ctor_set(v___x_1800_, 7, v___x_1802_);
v___x_1804_ = v___x_1800_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v_id_1783_);
lean_ctor_set(v_reuseFailAlloc_1805_, 1, v_type_1784_);
lean_ctor_set(v_reuseFailAlloc_1805_, 2, v_u_1785_);
lean_ctor_set(v_reuseFailAlloc_1805_, 3, v_ringInst_1786_);
lean_ctor_set(v_reuseFailAlloc_1805_, 4, v_semiringInst_1787_);
lean_ctor_set(v_reuseFailAlloc_1805_, 5, v_charInst_x3f_1788_);
lean_ctor_set(v_reuseFailAlloc_1805_, 6, v_addFn_x3f_1790_);
lean_ctor_set(v_reuseFailAlloc_1805_, 7, v___x_1802_);
lean_ctor_set(v_reuseFailAlloc_1805_, 8, v_subFn_x3f_1791_);
lean_ctor_set(v_reuseFailAlloc_1805_, 9, v_negFn_x3f_1792_);
lean_ctor_set(v_reuseFailAlloc_1805_, 10, v_powFn_x3f_1793_);
lean_ctor_set(v_reuseFailAlloc_1805_, 11, v_intCastFn_x3f_1794_);
lean_ctor_set(v_reuseFailAlloc_1805_, 12, v_natCastFn_x3f_1795_);
lean_ctor_set(v_reuseFailAlloc_1805_, 13, v_natSMulFn_x3f_1796_);
lean_ctor_set(v_reuseFailAlloc_1805_, 14, v_intSMulFn_x3f_1797_);
lean_ctor_set(v_reuseFailAlloc_1805_, 15, v_one_x3f_1798_);
lean_ctor_set_uint8(v_reuseFailAlloc_1805_, sizeof(void*)*16, v_symbolicChar_1789_);
v___x_1804_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
return v___x_1804_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1(lean_object* v_toPure_1808_, lean_object* v_mulFn_1809_, lean_object* v_____r_1810_){
_start:
{
lean_object* v___x_1811_; 
v___x_1811_ = lean_apply_2(v_toPure_1808_, lean_box(0), v_mulFn_1809_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__2(lean_object* v_toPure_1812_, lean_object* v_modifyRing_1813_, lean_object* v_toBind_1814_, lean_object* v_mulFn_1815_){
_start:
{
lean_object* v___f_1816_; lean_object* v___f_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; 
lean_inc_ref(v_mulFn_1815_);
v___f_1816_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1816_, 0, v_mulFn_1815_);
v___f_1817_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1817_, 0, v_toPure_1812_);
lean_closure_set(v___f_1817_, 1, v_mulFn_1815_);
v___x_1818_ = lean_apply_1(v_modifyRing_1813_, v___f_1816_);
v___x_1819_ = lean_apply_4(v_toBind_1814_, lean_box(0), lean_box(0), v___x_1818_, v___f_1817_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3(lean_object* v_toPure_1836_, lean_object* v_inst_1837_, lean_object* v_inst_1838_, lean_object* v_inst_1839_, lean_object* v_inst_1840_, lean_object* v_toBind_1841_, lean_object* v___f_1842_, lean_object* v_ring_1843_){
_start:
{
lean_object* v_mulFn_x3f_1844_; 
v_mulFn_x3f_1844_ = lean_ctor_get(v_ring_1843_, 7);
if (lean_obj_tag(v_mulFn_x3f_1844_) == 1)
{
lean_object* v_val_1845_; lean_object* v___x_1846_; 
lean_inc_ref(v_mulFn_x3f_1844_);
lean_dec_ref(v_ring_1843_);
lean_dec(v___f_1842_);
lean_dec(v_toBind_1841_);
lean_dec_ref(v_inst_1840_);
lean_dec_ref(v_inst_1839_);
lean_dec_ref(v_inst_1838_);
lean_dec(v_inst_1837_);
v_val_1845_ = lean_ctor_get(v_mulFn_x3f_1844_, 0);
lean_inc(v_val_1845_);
lean_dec_ref_known(v_mulFn_x3f_1844_, 1);
v___x_1846_ = lean_apply_2(v_toPure_1836_, lean_box(0), v_val_1845_);
return v___x_1846_;
}
else
{
lean_object* v_type_1847_; lean_object* v_u_1848_; lean_object* v_semiringInst_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v_expectedInst_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
lean_dec(v_toPure_1836_);
v_type_1847_ = lean_ctor_get(v_ring_1843_, 1);
lean_inc_ref_n(v_type_1847_, 3);
v_u_1848_ = lean_ctor_get(v_ring_1843_, 2);
lean_inc_n(v_u_1848_, 2);
v_semiringInst_1849_ = lean_ctor_get(v_ring_1843_, 4);
lean_inc_ref(v_semiringInst_1849_);
lean_dec_ref(v_ring_1843_);
v___x_1850_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1));
v___x_1851_ = lean_box(0);
v___x_1852_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1852_, 0, v_u_1848_);
lean_ctor_set(v___x_1852_, 1, v___x_1851_);
lean_inc_ref(v___x_1852_);
v___x_1853_ = l_Lean_mkConst(v___x_1850_, v___x_1852_);
v___x_1854_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3));
v___x_1855_ = l_Lean_mkConst(v___x_1854_, v___x_1852_);
v___x_1856_ = l_Lean_mkAppB(v___x_1855_, v_type_1847_, v_semiringInst_1849_);
v_expectedInst_1857_ = l_Lean_mkAppB(v___x_1853_, v_type_1847_, v___x_1856_);
v___x_1858_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5));
v___x_1859_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7));
v___x_1860_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1837_, v_inst_1838_, v_inst_1839_, v_inst_1840_, v_type_1847_, v_u_1848_, v___x_1858_, v___x_1859_, v_expectedInst_1857_);
v___x_1861_ = lean_apply_4(v_toBind_1841_, lean_box(0), lean_box(0), v___x_1860_, v___f_1842_);
return v___x_1861_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg(lean_object* v_inst_1862_, lean_object* v_inst_1863_, lean_object* v_inst_1864_, lean_object* v_inst_1865_, lean_object* v_inst_1866_){
_start:
{
lean_object* v_toApplicative_1867_; lean_object* v_toBind_1868_; lean_object* v_getRing_1869_; lean_object* v_modifyRing_1870_; lean_object* v_toPure_1871_; lean_object* v___f_1872_; lean_object* v___f_1873_; lean_object* v___x_1874_; 
v_toApplicative_1867_ = lean_ctor_get(v_inst_1864_, 0);
v_toBind_1868_ = lean_ctor_get(v_inst_1864_, 1);
lean_inc_n(v_toBind_1868_, 3);
v_getRing_1869_ = lean_ctor_get(v_inst_1866_, 0);
lean_inc(v_getRing_1869_);
v_modifyRing_1870_ = lean_ctor_get(v_inst_1866_, 1);
lean_inc(v_modifyRing_1870_);
lean_dec_ref(v_inst_1866_);
v_toPure_1871_ = lean_ctor_get(v_toApplicative_1867_, 1);
lean_inc_n(v_toPure_1871_, 2);
v___f_1872_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1872_, 0, v_toPure_1871_);
lean_closure_set(v___f_1872_, 1, v_modifyRing_1870_);
lean_closure_set(v___f_1872_, 2, v_toBind_1868_);
v___f_1873_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1873_, 0, v_toPure_1871_);
lean_closure_set(v___f_1873_, 1, v_inst_1862_);
lean_closure_set(v___f_1873_, 2, v_inst_1863_);
lean_closure_set(v___f_1873_, 3, v_inst_1864_);
lean_closure_set(v___f_1873_, 4, v_inst_1865_);
lean_closure_set(v___f_1873_, 5, v_toBind_1868_);
lean_closure_set(v___f_1873_, 6, v___f_1872_);
v___x_1874_ = lean_apply_4(v_toBind_1868_, lean_box(0), lean_box(0), v_getRing_1869_, v___f_1873_);
return v___x_1874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn(lean_object* v_m_1875_, lean_object* v_inst_1876_, lean_object* v_inst_1877_, lean_object* v_inst_1878_, lean_object* v_inst_1879_, lean_object* v_inst_1880_){
_start:
{
lean_object* v___x_1881_; 
v___x_1881_ = l_Lean_Meta_Sym_Arith_getMulFn___redArg(v_inst_1876_, v_inst_1877_, v_inst_1878_, v_inst_1879_, v_inst_1880_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__0(lean_object* v_subFn_1882_, lean_object* v_s_1883_){
_start:
{
lean_object* v_id_1884_; lean_object* v_type_1885_; lean_object* v_u_1886_; lean_object* v_ringInst_1887_; lean_object* v_semiringInst_1888_; lean_object* v_charInst_x3f_1889_; uint8_t v_symbolicChar_1890_; lean_object* v_addFn_x3f_1891_; lean_object* v_mulFn_x3f_1892_; lean_object* v_negFn_x3f_1893_; lean_object* v_powFn_x3f_1894_; lean_object* v_intCastFn_x3f_1895_; lean_object* v_natCastFn_x3f_1896_; lean_object* v_natSMulFn_x3f_1897_; lean_object* v_intSMulFn_x3f_1898_; lean_object* v_one_x3f_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_1907_; 
v_id_1884_ = lean_ctor_get(v_s_1883_, 0);
v_type_1885_ = lean_ctor_get(v_s_1883_, 1);
v_u_1886_ = lean_ctor_get(v_s_1883_, 2);
v_ringInst_1887_ = lean_ctor_get(v_s_1883_, 3);
v_semiringInst_1888_ = lean_ctor_get(v_s_1883_, 4);
v_charInst_x3f_1889_ = lean_ctor_get(v_s_1883_, 5);
v_symbolicChar_1890_ = lean_ctor_get_uint8(v_s_1883_, sizeof(void*)*16);
v_addFn_x3f_1891_ = lean_ctor_get(v_s_1883_, 6);
v_mulFn_x3f_1892_ = lean_ctor_get(v_s_1883_, 7);
v_negFn_x3f_1893_ = lean_ctor_get(v_s_1883_, 9);
v_powFn_x3f_1894_ = lean_ctor_get(v_s_1883_, 10);
v_intCastFn_x3f_1895_ = lean_ctor_get(v_s_1883_, 11);
v_natCastFn_x3f_1896_ = lean_ctor_get(v_s_1883_, 12);
v_natSMulFn_x3f_1897_ = lean_ctor_get(v_s_1883_, 13);
v_intSMulFn_x3f_1898_ = lean_ctor_get(v_s_1883_, 14);
v_one_x3f_1899_ = lean_ctor_get(v_s_1883_, 15);
v_isSharedCheck_1907_ = !lean_is_exclusive(v_s_1883_);
if (v_isSharedCheck_1907_ == 0)
{
lean_object* v_unused_1908_; 
v_unused_1908_ = lean_ctor_get(v_s_1883_, 8);
lean_dec(v_unused_1908_);
v___x_1901_ = v_s_1883_;
v_isShared_1902_ = v_isSharedCheck_1907_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_one_x3f_1899_);
lean_inc(v_intSMulFn_x3f_1898_);
lean_inc(v_natSMulFn_x3f_1897_);
lean_inc(v_natCastFn_x3f_1896_);
lean_inc(v_intCastFn_x3f_1895_);
lean_inc(v_powFn_x3f_1894_);
lean_inc(v_negFn_x3f_1893_);
lean_inc(v_mulFn_x3f_1892_);
lean_inc(v_addFn_x3f_1891_);
lean_inc(v_charInst_x3f_1889_);
lean_inc(v_semiringInst_1888_);
lean_inc(v_ringInst_1887_);
lean_inc(v_u_1886_);
lean_inc(v_type_1885_);
lean_inc(v_id_1884_);
lean_dec(v_s_1883_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_1907_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
lean_object* v___x_1903_; lean_object* v___x_1905_; 
v___x_1903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1903_, 0, v_subFn_1882_);
if (v_isShared_1902_ == 0)
{
lean_ctor_set(v___x_1901_, 8, v___x_1903_);
v___x_1905_ = v___x_1901_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v_id_1884_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v_type_1885_);
lean_ctor_set(v_reuseFailAlloc_1906_, 2, v_u_1886_);
lean_ctor_set(v_reuseFailAlloc_1906_, 3, v_ringInst_1887_);
lean_ctor_set(v_reuseFailAlloc_1906_, 4, v_semiringInst_1888_);
lean_ctor_set(v_reuseFailAlloc_1906_, 5, v_charInst_x3f_1889_);
lean_ctor_set(v_reuseFailAlloc_1906_, 6, v_addFn_x3f_1891_);
lean_ctor_set(v_reuseFailAlloc_1906_, 7, v_mulFn_x3f_1892_);
lean_ctor_set(v_reuseFailAlloc_1906_, 8, v___x_1903_);
lean_ctor_set(v_reuseFailAlloc_1906_, 9, v_negFn_x3f_1893_);
lean_ctor_set(v_reuseFailAlloc_1906_, 10, v_powFn_x3f_1894_);
lean_ctor_set(v_reuseFailAlloc_1906_, 11, v_intCastFn_x3f_1895_);
lean_ctor_set(v_reuseFailAlloc_1906_, 12, v_natCastFn_x3f_1896_);
lean_ctor_set(v_reuseFailAlloc_1906_, 13, v_natSMulFn_x3f_1897_);
lean_ctor_set(v_reuseFailAlloc_1906_, 14, v_intSMulFn_x3f_1898_);
lean_ctor_set(v_reuseFailAlloc_1906_, 15, v_one_x3f_1899_);
lean_ctor_set_uint8(v_reuseFailAlloc_1906_, sizeof(void*)*16, v_symbolicChar_1890_);
v___x_1905_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
return v___x_1905_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__1(lean_object* v_toPure_1909_, lean_object* v_subFn_1910_, lean_object* v_____r_1911_){
_start:
{
lean_object* v___x_1912_; 
v___x_1912_ = lean_apply_2(v_toPure_1909_, lean_box(0), v_subFn_1910_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__2(lean_object* v_toPure_1913_, lean_object* v_modifyRing_1914_, lean_object* v_toBind_1915_, lean_object* v_subFn_1916_){
_start:
{
lean_object* v___f_1917_; lean_object* v___f_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
lean_inc_ref(v_subFn_1916_);
v___f_1917_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1917_, 0, v_subFn_1916_);
v___f_1918_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1918_, 0, v_toPure_1913_);
lean_closure_set(v___f_1918_, 1, v_subFn_1916_);
v___x_1919_ = lean_apply_1(v_modifyRing_1914_, v___f_1917_);
v___x_1920_ = lean_apply_4(v_toBind_1915_, lean_box(0), lean_box(0), v___x_1919_, v___f_1918_);
return v___x_1920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3(lean_object* v_toPure_1926_, lean_object* v_inst_1927_, lean_object* v_inst_1928_, lean_object* v_inst_1929_, lean_object* v_inst_1930_, lean_object* v_toBind_1931_, lean_object* v___f_1932_, lean_object* v_ring_1933_){
_start:
{
lean_object* v_subFn_x3f_1934_; 
v_subFn_x3f_1934_ = lean_ctor_get(v_ring_1933_, 8);
if (lean_obj_tag(v_subFn_x3f_1934_) == 1)
{
lean_object* v_val_1935_; lean_object* v___x_1936_; 
lean_inc_ref(v_subFn_x3f_1934_);
lean_dec_ref(v_ring_1933_);
lean_dec(v___f_1932_);
lean_dec(v_toBind_1931_);
lean_dec_ref(v_inst_1930_);
lean_dec_ref(v_inst_1929_);
lean_dec_ref(v_inst_1928_);
lean_dec(v_inst_1927_);
v_val_1935_ = lean_ctor_get(v_subFn_x3f_1934_, 0);
lean_inc(v_val_1935_);
lean_dec_ref_known(v_subFn_x3f_1934_, 1);
v___x_1936_ = lean_apply_2(v_toPure_1926_, lean_box(0), v_val_1935_);
return v___x_1936_;
}
else
{
lean_object* v_type_1937_; lean_object* v_u_1938_; lean_object* v_ringInst_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v_expectedInst_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
lean_dec(v_toPure_1926_);
v_type_1937_ = lean_ctor_get(v_ring_1933_, 1);
lean_inc_ref_n(v_type_1937_, 3);
v_u_1938_ = lean_ctor_get(v_ring_1933_, 2);
lean_inc_n(v_u_1938_, 2);
v_ringInst_1939_ = lean_ctor_get(v_ring_1933_, 3);
lean_inc_ref(v_ringInst_1939_);
lean_dec_ref(v_ring_1933_);
v___x_1940_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7));
v___x_1941_ = lean_box(0);
v___x_1942_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1942_, 0, v_u_1938_);
lean_ctor_set(v___x_1942_, 1, v___x_1941_);
lean_inc_ref(v___x_1942_);
v___x_1943_ = l_Lean_mkConst(v___x_1940_, v___x_1942_);
v___x_1944_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0));
v___x_1945_ = l_Lean_mkConst(v___x_1944_, v___x_1942_);
v___x_1946_ = l_Lean_mkAppB(v___x_1945_, v_type_1937_, v_ringInst_1939_);
v_expectedInst_1947_ = l_Lean_mkAppB(v___x_1943_, v_type_1937_, v___x_1946_);
v___x_1948_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3));
v___x_1949_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5));
v___x_1950_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1927_, v_inst_1928_, v_inst_1929_, v_inst_1930_, v_type_1937_, v_u_1938_, v___x_1948_, v___x_1949_, v_expectedInst_1947_);
v___x_1951_ = lean_apply_4(v_toBind_1931_, lean_box(0), lean_box(0), v___x_1950_, v___f_1932_);
return v___x_1951_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg(lean_object* v_inst_1952_, lean_object* v_inst_1953_, lean_object* v_inst_1954_, lean_object* v_inst_1955_, lean_object* v_inst_1956_){
_start:
{
lean_object* v_toApplicative_1957_; lean_object* v_toBind_1958_; lean_object* v_getRing_1959_; lean_object* v_modifyRing_1960_; lean_object* v_toPure_1961_; lean_object* v___f_1962_; lean_object* v___f_1963_; lean_object* v___x_1964_; 
v_toApplicative_1957_ = lean_ctor_get(v_inst_1954_, 0);
v_toBind_1958_ = lean_ctor_get(v_inst_1954_, 1);
lean_inc_n(v_toBind_1958_, 3);
v_getRing_1959_ = lean_ctor_get(v_inst_1956_, 0);
lean_inc(v_getRing_1959_);
v_modifyRing_1960_ = lean_ctor_get(v_inst_1956_, 1);
lean_inc(v_modifyRing_1960_);
lean_dec_ref(v_inst_1956_);
v_toPure_1961_ = lean_ctor_get(v_toApplicative_1957_, 1);
lean_inc_n(v_toPure_1961_, 2);
v___f_1962_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1962_, 0, v_toPure_1961_);
lean_closure_set(v___f_1962_, 1, v_modifyRing_1960_);
lean_closure_set(v___f_1962_, 2, v_toBind_1958_);
v___f_1963_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1963_, 0, v_toPure_1961_);
lean_closure_set(v___f_1963_, 1, v_inst_1952_);
lean_closure_set(v___f_1963_, 2, v_inst_1953_);
lean_closure_set(v___f_1963_, 3, v_inst_1954_);
lean_closure_set(v___f_1963_, 4, v_inst_1955_);
lean_closure_set(v___f_1963_, 5, v_toBind_1958_);
lean_closure_set(v___f_1963_, 6, v___f_1962_);
v___x_1964_ = lean_apply_4(v_toBind_1958_, lean_box(0), lean_box(0), v_getRing_1959_, v___f_1963_);
return v___x_1964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn(lean_object* v_m_1965_, lean_object* v_inst_1966_, lean_object* v_inst_1967_, lean_object* v_inst_1968_, lean_object* v_inst_1969_, lean_object* v_inst_1970_){
_start:
{
lean_object* v___x_1971_; 
v___x_1971_ = l_Lean_Meta_Sym_Arith_getSubFn___redArg(v_inst_1966_, v_inst_1967_, v_inst_1968_, v_inst_1969_, v_inst_1970_);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__0(lean_object* v_negFn_1972_, lean_object* v_s_1973_){
_start:
{
lean_object* v_id_1974_; lean_object* v_type_1975_; lean_object* v_u_1976_; lean_object* v_ringInst_1977_; lean_object* v_semiringInst_1978_; lean_object* v_charInst_x3f_1979_; uint8_t v_symbolicChar_1980_; lean_object* v_addFn_x3f_1981_; lean_object* v_mulFn_x3f_1982_; lean_object* v_subFn_x3f_1983_; lean_object* v_powFn_x3f_1984_; lean_object* v_intCastFn_x3f_1985_; lean_object* v_natCastFn_x3f_1986_; lean_object* v_natSMulFn_x3f_1987_; lean_object* v_intSMulFn_x3f_1988_; lean_object* v_one_x3f_1989_; lean_object* v___x_1991_; uint8_t v_isShared_1992_; uint8_t v_isSharedCheck_1997_; 
v_id_1974_ = lean_ctor_get(v_s_1973_, 0);
v_type_1975_ = lean_ctor_get(v_s_1973_, 1);
v_u_1976_ = lean_ctor_get(v_s_1973_, 2);
v_ringInst_1977_ = lean_ctor_get(v_s_1973_, 3);
v_semiringInst_1978_ = lean_ctor_get(v_s_1973_, 4);
v_charInst_x3f_1979_ = lean_ctor_get(v_s_1973_, 5);
v_symbolicChar_1980_ = lean_ctor_get_uint8(v_s_1973_, sizeof(void*)*16);
v_addFn_x3f_1981_ = lean_ctor_get(v_s_1973_, 6);
v_mulFn_x3f_1982_ = lean_ctor_get(v_s_1973_, 7);
v_subFn_x3f_1983_ = lean_ctor_get(v_s_1973_, 8);
v_powFn_x3f_1984_ = lean_ctor_get(v_s_1973_, 10);
v_intCastFn_x3f_1985_ = lean_ctor_get(v_s_1973_, 11);
v_natCastFn_x3f_1986_ = lean_ctor_get(v_s_1973_, 12);
v_natSMulFn_x3f_1987_ = lean_ctor_get(v_s_1973_, 13);
v_intSMulFn_x3f_1988_ = lean_ctor_get(v_s_1973_, 14);
v_one_x3f_1989_ = lean_ctor_get(v_s_1973_, 15);
v_isSharedCheck_1997_ = !lean_is_exclusive(v_s_1973_);
if (v_isSharedCheck_1997_ == 0)
{
lean_object* v_unused_1998_; 
v_unused_1998_ = lean_ctor_get(v_s_1973_, 9);
lean_dec(v_unused_1998_);
v___x_1991_ = v_s_1973_;
v_isShared_1992_ = v_isSharedCheck_1997_;
goto v_resetjp_1990_;
}
else
{
lean_inc(v_one_x3f_1989_);
lean_inc(v_intSMulFn_x3f_1988_);
lean_inc(v_natSMulFn_x3f_1987_);
lean_inc(v_natCastFn_x3f_1986_);
lean_inc(v_intCastFn_x3f_1985_);
lean_inc(v_powFn_x3f_1984_);
lean_inc(v_subFn_x3f_1983_);
lean_inc(v_mulFn_x3f_1982_);
lean_inc(v_addFn_x3f_1981_);
lean_inc(v_charInst_x3f_1979_);
lean_inc(v_semiringInst_1978_);
lean_inc(v_ringInst_1977_);
lean_inc(v_u_1976_);
lean_inc(v_type_1975_);
lean_inc(v_id_1974_);
lean_dec(v_s_1973_);
v___x_1991_ = lean_box(0);
v_isShared_1992_ = v_isSharedCheck_1997_;
goto v_resetjp_1990_;
}
v_resetjp_1990_:
{
lean_object* v___x_1993_; lean_object* v___x_1995_; 
v___x_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1993_, 0, v_negFn_1972_);
if (v_isShared_1992_ == 0)
{
lean_ctor_set(v___x_1991_, 9, v___x_1993_);
v___x_1995_ = v___x_1991_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1996_; 
v_reuseFailAlloc_1996_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1996_, 0, v_id_1974_);
lean_ctor_set(v_reuseFailAlloc_1996_, 1, v_type_1975_);
lean_ctor_set(v_reuseFailAlloc_1996_, 2, v_u_1976_);
lean_ctor_set(v_reuseFailAlloc_1996_, 3, v_ringInst_1977_);
lean_ctor_set(v_reuseFailAlloc_1996_, 4, v_semiringInst_1978_);
lean_ctor_set(v_reuseFailAlloc_1996_, 5, v_charInst_x3f_1979_);
lean_ctor_set(v_reuseFailAlloc_1996_, 6, v_addFn_x3f_1981_);
lean_ctor_set(v_reuseFailAlloc_1996_, 7, v_mulFn_x3f_1982_);
lean_ctor_set(v_reuseFailAlloc_1996_, 8, v_subFn_x3f_1983_);
lean_ctor_set(v_reuseFailAlloc_1996_, 9, v___x_1993_);
lean_ctor_set(v_reuseFailAlloc_1996_, 10, v_powFn_x3f_1984_);
lean_ctor_set(v_reuseFailAlloc_1996_, 11, v_intCastFn_x3f_1985_);
lean_ctor_set(v_reuseFailAlloc_1996_, 12, v_natCastFn_x3f_1986_);
lean_ctor_set(v_reuseFailAlloc_1996_, 13, v_natSMulFn_x3f_1987_);
lean_ctor_set(v_reuseFailAlloc_1996_, 14, v_intSMulFn_x3f_1988_);
lean_ctor_set(v_reuseFailAlloc_1996_, 15, v_one_x3f_1989_);
lean_ctor_set_uint8(v_reuseFailAlloc_1996_, sizeof(void*)*16, v_symbolicChar_1980_);
v___x_1995_ = v_reuseFailAlloc_1996_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
return v___x_1995_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__1(lean_object* v_toPure_1999_, lean_object* v_negFn_2000_, lean_object* v_____r_2001_){
_start:
{
lean_object* v___x_2002_; 
v___x_2002_ = lean_apply_2(v_toPure_1999_, lean_box(0), v_negFn_2000_);
return v___x_2002_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__2(lean_object* v_toPure_2003_, lean_object* v_modifyRing_2004_, lean_object* v_toBind_2005_, lean_object* v_negFn_2006_){
_start:
{
lean_object* v___f_2007_; lean_object* v___f_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; 
lean_inc_ref(v_negFn_2006_);
v___f_2007_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2007_, 0, v_negFn_2006_);
v___f_2008_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2008_, 0, v_toPure_2003_);
lean_closure_set(v___f_2008_, 1, v_negFn_2006_);
v___x_2009_ = lean_apply_1(v_modifyRing_2004_, v___f_2007_);
v___x_2010_ = lean_apply_4(v_toBind_2005_, lean_box(0), lean_box(0), v___x_2009_, v___f_2008_);
return v___x_2010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3(lean_object* v_toPure_2016_, lean_object* v_inst_2017_, lean_object* v_inst_2018_, lean_object* v_inst_2019_, lean_object* v_inst_2020_, lean_object* v_toBind_2021_, lean_object* v___f_2022_, lean_object* v_ring_2023_){
_start:
{
lean_object* v_negFn_x3f_2024_; 
v_negFn_x3f_2024_ = lean_ctor_get(v_ring_2023_, 9);
if (lean_obj_tag(v_negFn_x3f_2024_) == 1)
{
lean_object* v_val_2025_; lean_object* v___x_2026_; 
lean_inc_ref(v_negFn_x3f_2024_);
lean_dec_ref(v_ring_2023_);
lean_dec(v___f_2022_);
lean_dec(v_toBind_2021_);
lean_dec_ref(v_inst_2020_);
lean_dec_ref(v_inst_2019_);
lean_dec_ref(v_inst_2018_);
lean_dec(v_inst_2017_);
v_val_2025_ = lean_ctor_get(v_negFn_x3f_2024_, 0);
lean_inc(v_val_2025_);
lean_dec_ref_known(v_negFn_x3f_2024_, 1);
v___x_2026_ = lean_apply_2(v_toPure_2016_, lean_box(0), v_val_2025_);
return v___x_2026_;
}
else
{
lean_object* v_type_2027_; lean_object* v_u_2028_; lean_object* v_ringInst_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v_expectedInst_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; 
lean_dec(v_toPure_2016_);
v_type_2027_ = lean_ctor_get(v_ring_2023_, 1);
lean_inc_ref_n(v_type_2027_, 2);
v_u_2028_ = lean_ctor_get(v_ring_2023_, 2);
lean_inc_n(v_u_2028_, 2);
v_ringInst_2029_ = lean_ctor_get(v_ring_2023_, 3);
lean_inc_ref(v_ringInst_2029_);
lean_dec_ref(v_ring_2023_);
v___x_2030_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0));
v___x_2031_ = lean_box(0);
v___x_2032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2032_, 0, v_u_2028_);
lean_ctor_set(v___x_2032_, 1, v___x_2031_);
v___x_2033_ = l_Lean_mkConst(v___x_2030_, v___x_2032_);
v_expectedInst_2034_ = l_Lean_mkAppB(v___x_2033_, v_type_2027_, v_ringInst_2029_);
v___x_2035_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1));
v___x_2036_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3));
v___x_2037_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_2017_, v_inst_2018_, v_inst_2019_, v_inst_2020_, v_type_2027_, v_u_2028_, v___x_2035_, v___x_2036_, v_expectedInst_2034_);
v___x_2038_ = lean_apply_4(v_toBind_2021_, lean_box(0), lean_box(0), v___x_2037_, v___f_2022_);
return v___x_2038_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg(lean_object* v_inst_2039_, lean_object* v_inst_2040_, lean_object* v_inst_2041_, lean_object* v_inst_2042_, lean_object* v_inst_2043_){
_start:
{
lean_object* v_toApplicative_2044_; lean_object* v_toBind_2045_; lean_object* v_getRing_2046_; lean_object* v_modifyRing_2047_; lean_object* v_toPure_2048_; lean_object* v___f_2049_; lean_object* v___f_2050_; lean_object* v___x_2051_; 
v_toApplicative_2044_ = lean_ctor_get(v_inst_2041_, 0);
v_toBind_2045_ = lean_ctor_get(v_inst_2041_, 1);
lean_inc_n(v_toBind_2045_, 3);
v_getRing_2046_ = lean_ctor_get(v_inst_2043_, 0);
lean_inc(v_getRing_2046_);
v_modifyRing_2047_ = lean_ctor_get(v_inst_2043_, 1);
lean_inc(v_modifyRing_2047_);
lean_dec_ref(v_inst_2043_);
v_toPure_2048_ = lean_ctor_get(v_toApplicative_2044_, 1);
lean_inc_n(v_toPure_2048_, 2);
v___f_2049_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2049_, 0, v_toPure_2048_);
lean_closure_set(v___f_2049_, 1, v_modifyRing_2047_);
lean_closure_set(v___f_2049_, 2, v_toBind_2045_);
v___f_2050_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2050_, 0, v_toPure_2048_);
lean_closure_set(v___f_2050_, 1, v_inst_2039_);
lean_closure_set(v___f_2050_, 2, v_inst_2040_);
lean_closure_set(v___f_2050_, 3, v_inst_2041_);
lean_closure_set(v___f_2050_, 4, v_inst_2042_);
lean_closure_set(v___f_2050_, 5, v_toBind_2045_);
lean_closure_set(v___f_2050_, 6, v___f_2049_);
v___x_2051_ = lean_apply_4(v_toBind_2045_, lean_box(0), lean_box(0), v_getRing_2046_, v___f_2050_);
return v___x_2051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn(lean_object* v_m_2052_, lean_object* v_inst_2053_, lean_object* v_inst_2054_, lean_object* v_inst_2055_, lean_object* v_inst_2056_, lean_object* v_inst_2057_){
_start:
{
lean_object* v___x_2058_; 
v___x_2058_ = l_Lean_Meta_Sym_Arith_getNegFn___redArg(v_inst_2053_, v_inst_2054_, v_inst_2055_, v_inst_2056_, v_inst_2057_);
return v___x_2058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__0(lean_object* v_powFn_2059_, lean_object* v_s_2060_){
_start:
{
lean_object* v_id_2061_; lean_object* v_type_2062_; lean_object* v_u_2063_; lean_object* v_ringInst_2064_; lean_object* v_semiringInst_2065_; lean_object* v_charInst_x3f_2066_; uint8_t v_symbolicChar_2067_; lean_object* v_addFn_x3f_2068_; lean_object* v_mulFn_x3f_2069_; lean_object* v_subFn_x3f_2070_; lean_object* v_negFn_x3f_2071_; lean_object* v_intCastFn_x3f_2072_; lean_object* v_natCastFn_x3f_2073_; lean_object* v_natSMulFn_x3f_2074_; lean_object* v_intSMulFn_x3f_2075_; lean_object* v_one_x3f_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2084_; 
v_id_2061_ = lean_ctor_get(v_s_2060_, 0);
v_type_2062_ = lean_ctor_get(v_s_2060_, 1);
v_u_2063_ = lean_ctor_get(v_s_2060_, 2);
v_ringInst_2064_ = lean_ctor_get(v_s_2060_, 3);
v_semiringInst_2065_ = lean_ctor_get(v_s_2060_, 4);
v_charInst_x3f_2066_ = lean_ctor_get(v_s_2060_, 5);
v_symbolicChar_2067_ = lean_ctor_get_uint8(v_s_2060_, sizeof(void*)*16);
v_addFn_x3f_2068_ = lean_ctor_get(v_s_2060_, 6);
v_mulFn_x3f_2069_ = lean_ctor_get(v_s_2060_, 7);
v_subFn_x3f_2070_ = lean_ctor_get(v_s_2060_, 8);
v_negFn_x3f_2071_ = lean_ctor_get(v_s_2060_, 9);
v_intCastFn_x3f_2072_ = lean_ctor_get(v_s_2060_, 11);
v_natCastFn_x3f_2073_ = lean_ctor_get(v_s_2060_, 12);
v_natSMulFn_x3f_2074_ = lean_ctor_get(v_s_2060_, 13);
v_intSMulFn_x3f_2075_ = lean_ctor_get(v_s_2060_, 14);
v_one_x3f_2076_ = lean_ctor_get(v_s_2060_, 15);
v_isSharedCheck_2084_ = !lean_is_exclusive(v_s_2060_);
if (v_isSharedCheck_2084_ == 0)
{
lean_object* v_unused_2085_; 
v_unused_2085_ = lean_ctor_get(v_s_2060_, 10);
lean_dec(v_unused_2085_);
v___x_2078_ = v_s_2060_;
v_isShared_2079_ = v_isSharedCheck_2084_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_one_x3f_2076_);
lean_inc(v_intSMulFn_x3f_2075_);
lean_inc(v_natSMulFn_x3f_2074_);
lean_inc(v_natCastFn_x3f_2073_);
lean_inc(v_intCastFn_x3f_2072_);
lean_inc(v_negFn_x3f_2071_);
lean_inc(v_subFn_x3f_2070_);
lean_inc(v_mulFn_x3f_2069_);
lean_inc(v_addFn_x3f_2068_);
lean_inc(v_charInst_x3f_2066_);
lean_inc(v_semiringInst_2065_);
lean_inc(v_ringInst_2064_);
lean_inc(v_u_2063_);
lean_inc(v_type_2062_);
lean_inc(v_id_2061_);
lean_dec(v_s_2060_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2084_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2080_; lean_object* v___x_2082_; 
v___x_2080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2080_, 0, v_powFn_2059_);
if (v_isShared_2079_ == 0)
{
lean_ctor_set(v___x_2078_, 10, v___x_2080_);
v___x_2082_ = v___x_2078_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2083_; 
v_reuseFailAlloc_2083_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2083_, 0, v_id_2061_);
lean_ctor_set(v_reuseFailAlloc_2083_, 1, v_type_2062_);
lean_ctor_set(v_reuseFailAlloc_2083_, 2, v_u_2063_);
lean_ctor_set(v_reuseFailAlloc_2083_, 3, v_ringInst_2064_);
lean_ctor_set(v_reuseFailAlloc_2083_, 4, v_semiringInst_2065_);
lean_ctor_set(v_reuseFailAlloc_2083_, 5, v_charInst_x3f_2066_);
lean_ctor_set(v_reuseFailAlloc_2083_, 6, v_addFn_x3f_2068_);
lean_ctor_set(v_reuseFailAlloc_2083_, 7, v_mulFn_x3f_2069_);
lean_ctor_set(v_reuseFailAlloc_2083_, 8, v_subFn_x3f_2070_);
lean_ctor_set(v_reuseFailAlloc_2083_, 9, v_negFn_x3f_2071_);
lean_ctor_set(v_reuseFailAlloc_2083_, 10, v___x_2080_);
lean_ctor_set(v_reuseFailAlloc_2083_, 11, v_intCastFn_x3f_2072_);
lean_ctor_set(v_reuseFailAlloc_2083_, 12, v_natCastFn_x3f_2073_);
lean_ctor_set(v_reuseFailAlloc_2083_, 13, v_natSMulFn_x3f_2074_);
lean_ctor_set(v_reuseFailAlloc_2083_, 14, v_intSMulFn_x3f_2075_);
lean_ctor_set(v_reuseFailAlloc_2083_, 15, v_one_x3f_2076_);
lean_ctor_set_uint8(v_reuseFailAlloc_2083_, sizeof(void*)*16, v_symbolicChar_2067_);
v___x_2082_ = v_reuseFailAlloc_2083_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
return v___x_2082_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1(lean_object* v_toPure_2086_, lean_object* v_powFn_2087_, lean_object* v_____r_2088_){
_start:
{
lean_object* v___x_2089_; 
v___x_2089_ = lean_apply_2(v_toPure_2086_, lean_box(0), v_powFn_2087_);
return v___x_2089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__2(lean_object* v_toPure_2090_, lean_object* v_modifyRing_2091_, lean_object* v_toBind_2092_, lean_object* v_powFn_2093_){
_start:
{
lean_object* v___f_2094_; lean_object* v___f_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; 
lean_inc_ref(v_powFn_2093_);
v___f_2094_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2094_, 0, v_powFn_2093_);
v___f_2095_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2095_, 0, v_toPure_2090_);
lean_closure_set(v___f_2095_, 1, v_powFn_2093_);
v___x_2096_ = lean_apply_1(v_modifyRing_2091_, v___f_2094_);
v___x_2097_ = lean_apply_4(v_toBind_2092_, lean_box(0), lean_box(0), v___x_2096_, v___f_2095_);
return v___x_2097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__3(lean_object* v_toPure_2098_, lean_object* v_inst_2099_, lean_object* v_inst_2100_, lean_object* v_inst_2101_, lean_object* v_inst_2102_, lean_object* v_toBind_2103_, lean_object* v___f_2104_, lean_object* v_ring_2105_){
_start:
{
lean_object* v_powFn_x3f_2106_; 
v_powFn_x3f_2106_ = lean_ctor_get(v_ring_2105_, 10);
if (lean_obj_tag(v_powFn_x3f_2106_) == 1)
{
lean_object* v_val_2107_; lean_object* v___x_2108_; 
lean_inc_ref(v_powFn_x3f_2106_);
lean_dec_ref(v_ring_2105_);
lean_dec(v___f_2104_);
lean_dec(v_toBind_2103_);
lean_dec_ref(v_inst_2102_);
lean_dec_ref(v_inst_2101_);
lean_dec_ref(v_inst_2100_);
lean_dec(v_inst_2099_);
v_val_2107_ = lean_ctor_get(v_powFn_x3f_2106_, 0);
lean_inc(v_val_2107_);
lean_dec_ref_known(v_powFn_x3f_2106_, 1);
v___x_2108_ = lean_apply_2(v_toPure_2098_, lean_box(0), v_val_2107_);
return v___x_2108_;
}
else
{
lean_object* v_type_2109_; lean_object* v_u_2110_; lean_object* v_semiringInst_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
lean_dec(v_toPure_2098_);
v_type_2109_ = lean_ctor_get(v_ring_2105_, 1);
lean_inc_ref(v_type_2109_);
v_u_2110_ = lean_ctor_get(v_ring_2105_, 2);
lean_inc(v_u_2110_);
v_semiringInst_2111_ = lean_ctor_get(v_ring_2105_, 4);
lean_inc_ref(v_semiringInst_2111_);
lean_dec_ref(v_ring_2105_);
v___x_2112_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_2099_, v_inst_2100_, v_inst_2101_, v_inst_2102_, v_u_2110_, v_type_2109_, v_semiringInst_2111_);
v___x_2113_ = lean_apply_4(v_toBind_2103_, lean_box(0), lean_box(0), v___x_2112_, v___f_2104_);
return v___x_2113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg(lean_object* v_inst_2114_, lean_object* v_inst_2115_, lean_object* v_inst_2116_, lean_object* v_inst_2117_, lean_object* v_inst_2118_){
_start:
{
lean_object* v_toApplicative_2119_; lean_object* v_toBind_2120_; lean_object* v_getRing_2121_; lean_object* v_modifyRing_2122_; lean_object* v_toPure_2123_; lean_object* v___f_2124_; lean_object* v___f_2125_; lean_object* v___x_2126_; 
v_toApplicative_2119_ = lean_ctor_get(v_inst_2116_, 0);
v_toBind_2120_ = lean_ctor_get(v_inst_2116_, 1);
lean_inc_n(v_toBind_2120_, 3);
v_getRing_2121_ = lean_ctor_get(v_inst_2118_, 0);
lean_inc(v_getRing_2121_);
v_modifyRing_2122_ = lean_ctor_get(v_inst_2118_, 1);
lean_inc(v_modifyRing_2122_);
lean_dec_ref(v_inst_2118_);
v_toPure_2123_ = lean_ctor_get(v_toApplicative_2119_, 1);
lean_inc_n(v_toPure_2123_, 2);
v___f_2124_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2124_, 0, v_toPure_2123_);
lean_closure_set(v___f_2124_, 1, v_modifyRing_2122_);
lean_closure_set(v___f_2124_, 2, v_toBind_2120_);
v___f_2125_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2125_, 0, v_toPure_2123_);
lean_closure_set(v___f_2125_, 1, v_inst_2114_);
lean_closure_set(v___f_2125_, 2, v_inst_2115_);
lean_closure_set(v___f_2125_, 3, v_inst_2116_);
lean_closure_set(v___f_2125_, 4, v_inst_2117_);
lean_closure_set(v___f_2125_, 5, v_toBind_2120_);
lean_closure_set(v___f_2125_, 6, v___f_2124_);
v___x_2126_ = lean_apply_4(v_toBind_2120_, lean_box(0), lean_box(0), v_getRing_2121_, v___f_2125_);
return v___x_2126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn(lean_object* v_m_2127_, lean_object* v_inst_2128_, lean_object* v_inst_2129_, lean_object* v_inst_2130_, lean_object* v_inst_2131_, lean_object* v_inst_2132_){
_start:
{
lean_object* v___x_2133_; 
v___x_2133_ = l_Lean_Meta_Sym_Arith_getPowFn___redArg(v_inst_2128_, v_inst_2129_, v_inst_2130_, v_inst_2131_, v_inst_2132_);
return v___x_2133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__0(lean_object* v_intCastFn_2134_, lean_object* v_s_2135_){
_start:
{
lean_object* v_id_2136_; lean_object* v_type_2137_; lean_object* v_u_2138_; lean_object* v_ringInst_2139_; lean_object* v_semiringInst_2140_; lean_object* v_charInst_x3f_2141_; uint8_t v_symbolicChar_2142_; lean_object* v_addFn_x3f_2143_; lean_object* v_mulFn_x3f_2144_; lean_object* v_subFn_x3f_2145_; lean_object* v_negFn_x3f_2146_; lean_object* v_powFn_x3f_2147_; lean_object* v_natCastFn_x3f_2148_; lean_object* v_natSMulFn_x3f_2149_; lean_object* v_intSMulFn_x3f_2150_; lean_object* v_one_x3f_2151_; lean_object* v___x_2153_; uint8_t v_isShared_2154_; uint8_t v_isSharedCheck_2159_; 
v_id_2136_ = lean_ctor_get(v_s_2135_, 0);
v_type_2137_ = lean_ctor_get(v_s_2135_, 1);
v_u_2138_ = lean_ctor_get(v_s_2135_, 2);
v_ringInst_2139_ = lean_ctor_get(v_s_2135_, 3);
v_semiringInst_2140_ = lean_ctor_get(v_s_2135_, 4);
v_charInst_x3f_2141_ = lean_ctor_get(v_s_2135_, 5);
v_symbolicChar_2142_ = lean_ctor_get_uint8(v_s_2135_, sizeof(void*)*16);
v_addFn_x3f_2143_ = lean_ctor_get(v_s_2135_, 6);
v_mulFn_x3f_2144_ = lean_ctor_get(v_s_2135_, 7);
v_subFn_x3f_2145_ = lean_ctor_get(v_s_2135_, 8);
v_negFn_x3f_2146_ = lean_ctor_get(v_s_2135_, 9);
v_powFn_x3f_2147_ = lean_ctor_get(v_s_2135_, 10);
v_natCastFn_x3f_2148_ = lean_ctor_get(v_s_2135_, 12);
v_natSMulFn_x3f_2149_ = lean_ctor_get(v_s_2135_, 13);
v_intSMulFn_x3f_2150_ = lean_ctor_get(v_s_2135_, 14);
v_one_x3f_2151_ = lean_ctor_get(v_s_2135_, 15);
v_isSharedCheck_2159_ = !lean_is_exclusive(v_s_2135_);
if (v_isSharedCheck_2159_ == 0)
{
lean_object* v_unused_2160_; 
v_unused_2160_ = lean_ctor_get(v_s_2135_, 11);
lean_dec(v_unused_2160_);
v___x_2153_ = v_s_2135_;
v_isShared_2154_ = v_isSharedCheck_2159_;
goto v_resetjp_2152_;
}
else
{
lean_inc(v_one_x3f_2151_);
lean_inc(v_intSMulFn_x3f_2150_);
lean_inc(v_natSMulFn_x3f_2149_);
lean_inc(v_natCastFn_x3f_2148_);
lean_inc(v_powFn_x3f_2147_);
lean_inc(v_negFn_x3f_2146_);
lean_inc(v_subFn_x3f_2145_);
lean_inc(v_mulFn_x3f_2144_);
lean_inc(v_addFn_x3f_2143_);
lean_inc(v_charInst_x3f_2141_);
lean_inc(v_semiringInst_2140_);
lean_inc(v_ringInst_2139_);
lean_inc(v_u_2138_);
lean_inc(v_type_2137_);
lean_inc(v_id_2136_);
lean_dec(v_s_2135_);
v___x_2153_ = lean_box(0);
v_isShared_2154_ = v_isSharedCheck_2159_;
goto v_resetjp_2152_;
}
v_resetjp_2152_:
{
lean_object* v___x_2155_; lean_object* v___x_2157_; 
v___x_2155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2155_, 0, v_intCastFn_2134_);
if (v_isShared_2154_ == 0)
{
lean_ctor_set(v___x_2153_, 11, v___x_2155_);
v___x_2157_ = v___x_2153_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v_id_2136_);
lean_ctor_set(v_reuseFailAlloc_2158_, 1, v_type_2137_);
lean_ctor_set(v_reuseFailAlloc_2158_, 2, v_u_2138_);
lean_ctor_set(v_reuseFailAlloc_2158_, 3, v_ringInst_2139_);
lean_ctor_set(v_reuseFailAlloc_2158_, 4, v_semiringInst_2140_);
lean_ctor_set(v_reuseFailAlloc_2158_, 5, v_charInst_x3f_2141_);
lean_ctor_set(v_reuseFailAlloc_2158_, 6, v_addFn_x3f_2143_);
lean_ctor_set(v_reuseFailAlloc_2158_, 7, v_mulFn_x3f_2144_);
lean_ctor_set(v_reuseFailAlloc_2158_, 8, v_subFn_x3f_2145_);
lean_ctor_set(v_reuseFailAlloc_2158_, 9, v_negFn_x3f_2146_);
lean_ctor_set(v_reuseFailAlloc_2158_, 10, v_powFn_x3f_2147_);
lean_ctor_set(v_reuseFailAlloc_2158_, 11, v___x_2155_);
lean_ctor_set(v_reuseFailAlloc_2158_, 12, v_natCastFn_x3f_2148_);
lean_ctor_set(v_reuseFailAlloc_2158_, 13, v_natSMulFn_x3f_2149_);
lean_ctor_set(v_reuseFailAlloc_2158_, 14, v_intSMulFn_x3f_2150_);
lean_ctor_set(v_reuseFailAlloc_2158_, 15, v_one_x3f_2151_);
lean_ctor_set_uint8(v_reuseFailAlloc_2158_, sizeof(void*)*16, v_symbolicChar_2142_);
v___x_2157_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
return v___x_2157_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__1(lean_object* v_toPure_2161_, lean_object* v_intCastFn_2162_, lean_object* v_____r_2163_){
_start:
{
lean_object* v___x_2164_; 
v___x_2164_ = lean_apply_2(v_toPure_2161_, lean_box(0), v_intCastFn_2162_);
return v___x_2164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__2(lean_object* v_toPure_2165_, lean_object* v_modifyRing_2166_, lean_object* v_toBind_2167_, lean_object* v_intCastFn_2168_){
_start:
{
lean_object* v___f_2169_; lean_object* v___f_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
lean_inc_ref(v_intCastFn_2168_);
v___f_2169_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2169_, 0, v_intCastFn_2168_);
v___f_2170_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2170_, 0, v_toPure_2165_);
lean_closure_set(v___f_2170_, 1, v_intCastFn_2168_);
v___x_2171_ = lean_apply_1(v_modifyRing_2166_, v___f_2169_);
v___x_2172_ = lean_apply_4(v_toBind_2167_, lean_box(0), lean_box(0), v___x_2171_, v___f_2170_);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__3(lean_object* v___x_2173_, lean_object* v___x_2174_, lean_object* v___x_2175_, lean_object* v_type_2176_, lean_object* v_canonExpr_2177_, lean_object* v_toBind_2178_, lean_object* v___f_2179_, lean_object* v_inst_2180_){
_start:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2181_ = l_Lean_Name_mkStr2(v___x_2173_, v___x_2174_);
v___x_2182_ = l_Lean_mkConst(v___x_2181_, v___x_2175_);
v___x_2183_ = l_Lean_mkAppB(v___x_2182_, v_type_2176_, v_inst_2180_);
v___x_2184_ = lean_apply_1(v_canonExpr_2177_, v___x_2183_);
v___x_2185_ = lean_apply_4(v_toBind_2178_, lean_box(0), lean_box(0), v___x_2184_, v___f_2179_);
return v___x_2185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7(lean_object* v_toPure_2191_, lean_object* v_inst_x27_2192_, lean_object* v_toBind_2193_, lean_object* v___f_2194_, lean_object* v___f_2195_, lean_object* v_inst_2196_, lean_object* v_____do__lift_2197_){
_start:
{
if (!lean_is_scalar(v_____do__lift_2197_))
{
lean_object* v_val_2200_; lean_object* v___f_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; 
lean_dec(v___f_2194_);
v_val_2200_ = lean_ctor_get(v_____do__lift_2197_, 0);
lean_inc_n(v_val_2200_, 2);
lean_dec_ref_known(v_____do__lift_2197_, 1);
lean_inc(v_toBind_2193_);
v___f_2201_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2201_, 0, v_toPure_2191_);
lean_closure_set(v___f_2201_, 1, v_val_2200_);
lean_closure_set(v___f_2201_, 2, v_toBind_2193_);
lean_closure_set(v___f_2201_, 3, v___f_2195_);
v___x_2202_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__2));
v___x_2203_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_2203_, 0, v___x_2202_);
lean_closure_set(v___x_2203_, 1, v_val_2200_);
lean_closure_set(v___x_2203_, 2, v_inst_x27_2192_);
v___x_2204_ = lean_apply_2(v_inst_2196_, lean_box(0), v___x_2203_);
v___x_2205_ = lean_apply_4(v_toBind_2193_, lean_box(0), lean_box(0), v___x_2204_, v___f_2201_);
return v___x_2205_;
}
else
{
lean_object* v___x_2198_; lean_object* v___x_2199_; 
lean_dec(v_inst_2196_);
lean_dec(v___f_2195_);
v___x_2198_ = lean_apply_2(v_toPure_2191_, lean_box(0), v_inst_x27_2192_);
v___x_2199_ = lean_apply_4(v_toBind_2193_, lean_box(0), lean_box(0), v___x_2198_, v___f_2194_);
return v___x_2199_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4(lean_object* v_toPure_2215_, lean_object* v_inst_2216_, lean_object* v_toBind_2217_, lean_object* v___f_2218_, lean_object* v_inst_2219_, lean_object* v_ring_2220_){
_start:
{
lean_object* v_intCastFn_x3f_2221_; 
v_intCastFn_x3f_2221_ = lean_ctor_get(v_ring_2220_, 11);
if (lean_obj_tag(v_intCastFn_x3f_2221_) == 1)
{
lean_object* v_val_2222_; lean_object* v___x_2223_; 
lean_inc_ref(v_intCastFn_x3f_2221_);
lean_dec_ref(v_ring_2220_);
lean_dec(v_inst_2219_);
lean_dec(v___f_2218_);
lean_dec(v_toBind_2217_);
lean_dec_ref(v_inst_2216_);
v_val_2222_ = lean_ctor_get(v_intCastFn_x3f_2221_, 0);
lean_inc(v_val_2222_);
lean_dec_ref_known(v_intCastFn_x3f_2221_, 1);
v___x_2223_ = lean_apply_2(v_toPure_2215_, lean_box(0), v_val_2222_);
return v___x_2223_;
}
else
{
lean_object* v_type_2224_; lean_object* v_u_2225_; lean_object* v_ringInst_2226_; lean_object* v_canonExpr_2227_; lean_object* v_synthInstance_x3f_2228_; lean_object* v___x_2230_; uint8_t v_isShared_2231_; uint8_t v_isSharedCheck_2249_; 
v_type_2224_ = lean_ctor_get(v_ring_2220_, 1);
lean_inc_ref(v_type_2224_);
v_u_2225_ = lean_ctor_get(v_ring_2220_, 2);
lean_inc(v_u_2225_);
v_ringInst_2226_ = lean_ctor_get(v_ring_2220_, 3);
lean_inc_ref(v_ringInst_2226_);
lean_dec_ref(v_ring_2220_);
v_canonExpr_2227_ = lean_ctor_get(v_inst_2216_, 0);
v_synthInstance_x3f_2228_ = lean_ctor_get(v_inst_2216_, 1);
v_isSharedCheck_2249_ = !lean_is_exclusive(v_inst_2216_);
if (v_isSharedCheck_2249_ == 0)
{
v___x_2230_ = v_inst_2216_;
v_isShared_2231_ = v_isSharedCheck_2249_;
goto v_resetjp_2229_;
}
else
{
lean_inc(v_synthInstance_x3f_2228_);
lean_inc(v_canonExpr_2227_);
lean_dec(v_inst_2216_);
v___x_2230_ = lean_box(0);
v_isShared_2231_ = v_isSharedCheck_2249_;
goto v_resetjp_2229_;
}
v_resetjp_2229_:
{
lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2236_; 
v___x_2232_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__0));
v___x_2233_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1));
v___x_2234_ = lean_box(0);
if (v_isShared_2231_ == 0)
{
lean_ctor_set_tag(v___x_2230_, 1);
lean_ctor_set(v___x_2230_, 1, v___x_2234_);
lean_ctor_set(v___x_2230_, 0, v_u_2225_);
v___x_2236_ = v___x_2230_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2248_; 
v_reuseFailAlloc_2248_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2248_, 0, v_u_2225_);
lean_ctor_set(v_reuseFailAlloc_2248_, 1, v___x_2234_);
v___x_2236_ = v_reuseFailAlloc_2248_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
lean_object* v___x_2237_; lean_object* v_inst_x27_2238_; lean_object* v___x_2239_; lean_object* v___f_2240_; lean_object* v___f_2241_; lean_object* v___f_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; lean_object* v_instType_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; 
lean_inc_ref_n(v___x_2236_, 2);
v___x_2237_ = l_Lean_mkConst(v___x_2233_, v___x_2236_);
lean_inc_ref_n(v_type_2224_, 2);
v_inst_x27_2238_ = l_Lean_mkAppB(v___x_2237_, v_type_2224_, v_ringInst_2226_);
v___x_2239_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__2));
lean_inc_n(v_toBind_2217_, 2);
v___f_2240_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2240_, 0, v___x_2239_);
lean_closure_set(v___f_2240_, 1, v___x_2232_);
lean_closure_set(v___f_2240_, 2, v___x_2236_);
lean_closure_set(v___f_2240_, 3, v_type_2224_);
lean_closure_set(v___f_2240_, 4, v_canonExpr_2227_);
lean_closure_set(v___f_2240_, 5, v_toBind_2217_);
lean_closure_set(v___f_2240_, 6, v___f_2218_);
v___f_2241_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2241_, 0, v___f_2240_);
lean_inc_ref(v___f_2241_);
v___f_2242_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7), 7, 6);
lean_closure_set(v___f_2242_, 0, v_toPure_2215_);
lean_closure_set(v___f_2242_, 1, v_inst_x27_2238_);
lean_closure_set(v___f_2242_, 2, v_toBind_2217_);
lean_closure_set(v___f_2242_, 3, v___f_2241_);
lean_closure_set(v___f_2242_, 4, v___f_2241_);
lean_closure_set(v___f_2242_, 5, v_inst_2219_);
v___x_2243_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__3));
v___x_2244_ = l_Lean_mkConst(v___x_2243_, v___x_2236_);
v_instType_2245_ = l_Lean_Expr_app___override(v___x_2244_, v_type_2224_);
v___x_2246_ = lean_apply_1(v_synthInstance_x3f_2228_, v_instType_2245_);
v___x_2247_ = lean_apply_4(v_toBind_2217_, lean_box(0), lean_box(0), v___x_2246_, v___f_2242_);
return v___x_2247_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(lean_object* v_inst_2250_, lean_object* v_inst_2251_, lean_object* v_inst_2252_, lean_object* v_inst_2253_){
_start:
{
lean_object* v_toApplicative_2254_; lean_object* v_toBind_2255_; lean_object* v_getRing_2256_; lean_object* v_modifyRing_2257_; lean_object* v_toPure_2258_; lean_object* v___f_2259_; lean_object* v___f_2260_; lean_object* v___x_2261_; 
v_toApplicative_2254_ = lean_ctor_get(v_inst_2251_, 0);
lean_inc_ref(v_toApplicative_2254_);
v_toBind_2255_ = lean_ctor_get(v_inst_2251_, 1);
lean_inc_n(v_toBind_2255_, 3);
lean_dec_ref(v_inst_2251_);
v_getRing_2256_ = lean_ctor_get(v_inst_2253_, 0);
lean_inc(v_getRing_2256_);
v_modifyRing_2257_ = lean_ctor_get(v_inst_2253_, 1);
lean_inc(v_modifyRing_2257_);
lean_dec_ref(v_inst_2253_);
v_toPure_2258_ = lean_ctor_get(v_toApplicative_2254_, 1);
lean_inc_n(v_toPure_2258_, 2);
lean_dec_ref(v_toApplicative_2254_);
v___f_2259_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2259_, 0, v_toPure_2258_);
lean_closure_set(v___f_2259_, 1, v_modifyRing_2257_);
lean_closure_set(v___f_2259_, 2, v_toBind_2255_);
v___f_2260_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4), 6, 5);
lean_closure_set(v___f_2260_, 0, v_toPure_2258_);
lean_closure_set(v___f_2260_, 1, v_inst_2252_);
lean_closure_set(v___f_2260_, 2, v_toBind_2255_);
lean_closure_set(v___f_2260_, 3, v___f_2259_);
lean_closure_set(v___f_2260_, 4, v_inst_2250_);
v___x_2261_ = lean_apply_4(v_toBind_2255_, lean_box(0), lean_box(0), v_getRing_2256_, v___f_2260_);
return v___x_2261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn(lean_object* v_m_2262_, lean_object* v_inst_2263_, lean_object* v_inst_2264_, lean_object* v_inst_2265_, lean_object* v_inst_2266_){
_start:
{
lean_object* v___x_2267_; 
v___x_2267_ = l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(v_inst_2263_, v_inst_2264_, v_inst_2265_, v_inst_2266_);
return v___x_2267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__0(lean_object* v_natCastFn_2268_, lean_object* v_s_2269_){
_start:
{
lean_object* v_id_2270_; lean_object* v_type_2271_; lean_object* v_u_2272_; lean_object* v_ringInst_2273_; lean_object* v_semiringInst_2274_; lean_object* v_charInst_x3f_2275_; uint8_t v_symbolicChar_2276_; lean_object* v_addFn_x3f_2277_; lean_object* v_mulFn_x3f_2278_; lean_object* v_subFn_x3f_2279_; lean_object* v_negFn_x3f_2280_; lean_object* v_powFn_x3f_2281_; lean_object* v_intCastFn_x3f_2282_; lean_object* v_natSMulFn_x3f_2283_; lean_object* v_intSMulFn_x3f_2284_; lean_object* v_one_x3f_2285_; lean_object* v___x_2287_; uint8_t v_isShared_2288_; uint8_t v_isSharedCheck_2293_; 
v_id_2270_ = lean_ctor_get(v_s_2269_, 0);
v_type_2271_ = lean_ctor_get(v_s_2269_, 1);
v_u_2272_ = lean_ctor_get(v_s_2269_, 2);
v_ringInst_2273_ = lean_ctor_get(v_s_2269_, 3);
v_semiringInst_2274_ = lean_ctor_get(v_s_2269_, 4);
v_charInst_x3f_2275_ = lean_ctor_get(v_s_2269_, 5);
v_symbolicChar_2276_ = lean_ctor_get_uint8(v_s_2269_, sizeof(void*)*16);
v_addFn_x3f_2277_ = lean_ctor_get(v_s_2269_, 6);
v_mulFn_x3f_2278_ = lean_ctor_get(v_s_2269_, 7);
v_subFn_x3f_2279_ = lean_ctor_get(v_s_2269_, 8);
v_negFn_x3f_2280_ = lean_ctor_get(v_s_2269_, 9);
v_powFn_x3f_2281_ = lean_ctor_get(v_s_2269_, 10);
v_intCastFn_x3f_2282_ = lean_ctor_get(v_s_2269_, 11);
v_natSMulFn_x3f_2283_ = lean_ctor_get(v_s_2269_, 13);
v_intSMulFn_x3f_2284_ = lean_ctor_get(v_s_2269_, 14);
v_one_x3f_2285_ = lean_ctor_get(v_s_2269_, 15);
v_isSharedCheck_2293_ = !lean_is_exclusive(v_s_2269_);
if (v_isSharedCheck_2293_ == 0)
{
lean_object* v_unused_2294_; 
v_unused_2294_ = lean_ctor_get(v_s_2269_, 12);
lean_dec(v_unused_2294_);
v___x_2287_ = v_s_2269_;
v_isShared_2288_ = v_isSharedCheck_2293_;
goto v_resetjp_2286_;
}
else
{
lean_inc(v_one_x3f_2285_);
lean_inc(v_intSMulFn_x3f_2284_);
lean_inc(v_natSMulFn_x3f_2283_);
lean_inc(v_intCastFn_x3f_2282_);
lean_inc(v_powFn_x3f_2281_);
lean_inc(v_negFn_x3f_2280_);
lean_inc(v_subFn_x3f_2279_);
lean_inc(v_mulFn_x3f_2278_);
lean_inc(v_addFn_x3f_2277_);
lean_inc(v_charInst_x3f_2275_);
lean_inc(v_semiringInst_2274_);
lean_inc(v_ringInst_2273_);
lean_inc(v_u_2272_);
lean_inc(v_type_2271_);
lean_inc(v_id_2270_);
lean_dec(v_s_2269_);
v___x_2287_ = lean_box(0);
v_isShared_2288_ = v_isSharedCheck_2293_;
goto v_resetjp_2286_;
}
v_resetjp_2286_:
{
lean_object* v___x_2289_; lean_object* v___x_2291_; 
v___x_2289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2289_, 0, v_natCastFn_2268_);
if (v_isShared_2288_ == 0)
{
lean_ctor_set(v___x_2287_, 12, v___x_2289_);
v___x_2291_ = v___x_2287_;
goto v_reusejp_2290_;
}
else
{
lean_object* v_reuseFailAlloc_2292_; 
v_reuseFailAlloc_2292_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2292_, 0, v_id_2270_);
lean_ctor_set(v_reuseFailAlloc_2292_, 1, v_type_2271_);
lean_ctor_set(v_reuseFailAlloc_2292_, 2, v_u_2272_);
lean_ctor_set(v_reuseFailAlloc_2292_, 3, v_ringInst_2273_);
lean_ctor_set(v_reuseFailAlloc_2292_, 4, v_semiringInst_2274_);
lean_ctor_set(v_reuseFailAlloc_2292_, 5, v_charInst_x3f_2275_);
lean_ctor_set(v_reuseFailAlloc_2292_, 6, v_addFn_x3f_2277_);
lean_ctor_set(v_reuseFailAlloc_2292_, 7, v_mulFn_x3f_2278_);
lean_ctor_set(v_reuseFailAlloc_2292_, 8, v_subFn_x3f_2279_);
lean_ctor_set(v_reuseFailAlloc_2292_, 9, v_negFn_x3f_2280_);
lean_ctor_set(v_reuseFailAlloc_2292_, 10, v_powFn_x3f_2281_);
lean_ctor_set(v_reuseFailAlloc_2292_, 11, v_intCastFn_x3f_2282_);
lean_ctor_set(v_reuseFailAlloc_2292_, 12, v___x_2289_);
lean_ctor_set(v_reuseFailAlloc_2292_, 13, v_natSMulFn_x3f_2283_);
lean_ctor_set(v_reuseFailAlloc_2292_, 14, v_intSMulFn_x3f_2284_);
lean_ctor_set(v_reuseFailAlloc_2292_, 15, v_one_x3f_2285_);
lean_ctor_set_uint8(v_reuseFailAlloc_2292_, sizeof(void*)*16, v_symbolicChar_2276_);
v___x_2291_ = v_reuseFailAlloc_2292_;
goto v_reusejp_2290_;
}
v_reusejp_2290_:
{
return v___x_2291_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1(lean_object* v_toPure_2295_, lean_object* v_natCastFn_2296_, lean_object* v_____r_2297_){
_start:
{
lean_object* v___x_2298_; 
v___x_2298_ = lean_apply_2(v_toPure_2295_, lean_box(0), v_natCastFn_2296_);
return v___x_2298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__2(lean_object* v_toPure_2299_, lean_object* v_modifyRing_2300_, lean_object* v_toBind_2301_, lean_object* v_natCastFn_2302_){
_start:
{
lean_object* v___f_2303_; lean_object* v___f_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; 
lean_inc_ref(v_natCastFn_2302_);
v___f_2303_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2303_, 0, v_natCastFn_2302_);
v___f_2304_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2304_, 0, v_toPure_2299_);
lean_closure_set(v___f_2304_, 1, v_natCastFn_2302_);
v___x_2305_ = lean_apply_1(v_modifyRing_2300_, v___f_2303_);
v___x_2306_ = lean_apply_4(v_toBind_2301_, lean_box(0), lean_box(0), v___x_2305_, v___f_2304_);
return v___x_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__3(lean_object* v_toPure_2307_, lean_object* v_inst_2308_, lean_object* v_inst_2309_, lean_object* v_inst_2310_, lean_object* v_toBind_2311_, lean_object* v___f_2312_, lean_object* v_ring_2313_){
_start:
{
lean_object* v_natCastFn_x3f_2314_; 
v_natCastFn_x3f_2314_ = lean_ctor_get(v_ring_2313_, 12);
if (lean_obj_tag(v_natCastFn_x3f_2314_) == 1)
{
lean_object* v_val_2315_; lean_object* v___x_2316_; 
lean_inc_ref(v_natCastFn_x3f_2314_);
lean_dec_ref(v_ring_2313_);
lean_dec(v___f_2312_);
lean_dec(v_toBind_2311_);
lean_dec_ref(v_inst_2310_);
lean_dec_ref(v_inst_2309_);
lean_dec(v_inst_2308_);
v_val_2315_ = lean_ctor_get(v_natCastFn_x3f_2314_, 0);
lean_inc(v_val_2315_);
lean_dec_ref_known(v_natCastFn_x3f_2314_, 1);
v___x_2316_ = lean_apply_2(v_toPure_2307_, lean_box(0), v_val_2315_);
return v___x_2316_;
}
else
{
lean_object* v_type_2317_; lean_object* v_u_2318_; lean_object* v_semiringInst_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
lean_dec(v_toPure_2307_);
v_type_2317_ = lean_ctor_get(v_ring_2313_, 1);
lean_inc_ref(v_type_2317_);
v_u_2318_ = lean_ctor_get(v_ring_2313_, 2);
lean_inc(v_u_2318_);
v_semiringInst_2319_ = lean_ctor_get(v_ring_2313_, 4);
lean_inc_ref(v_semiringInst_2319_);
lean_dec_ref(v_ring_2313_);
v___x_2320_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_2308_, v_inst_2309_, v_inst_2310_, v_u_2318_, v_type_2317_, v_semiringInst_2319_);
v___x_2321_ = lean_apply_4(v_toBind_2311_, lean_box(0), lean_box(0), v___x_2320_, v___f_2312_);
return v___x_2321_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(lean_object* v_inst_2322_, lean_object* v_inst_2323_, lean_object* v_inst_2324_, lean_object* v_inst_2325_){
_start:
{
lean_object* v_toApplicative_2326_; lean_object* v_toBind_2327_; lean_object* v_getRing_2328_; lean_object* v_modifyRing_2329_; lean_object* v_toPure_2330_; lean_object* v___f_2331_; lean_object* v___f_2332_; lean_object* v___x_2333_; 
v_toApplicative_2326_ = lean_ctor_get(v_inst_2323_, 0);
v_toBind_2327_ = lean_ctor_get(v_inst_2323_, 1);
lean_inc_n(v_toBind_2327_, 3);
v_getRing_2328_ = lean_ctor_get(v_inst_2325_, 0);
lean_inc(v_getRing_2328_);
v_modifyRing_2329_ = lean_ctor_get(v_inst_2325_, 1);
lean_inc(v_modifyRing_2329_);
lean_dec_ref(v_inst_2325_);
v_toPure_2330_ = lean_ctor_get(v_toApplicative_2326_, 1);
lean_inc_n(v_toPure_2330_, 2);
v___f_2331_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2331_, 0, v_toPure_2330_);
lean_closure_set(v___f_2331_, 1, v_modifyRing_2329_);
lean_closure_set(v___f_2331_, 2, v_toBind_2327_);
v___f_2332_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__3), 7, 6);
lean_closure_set(v___f_2332_, 0, v_toPure_2330_);
lean_closure_set(v___f_2332_, 1, v_inst_2322_);
lean_closure_set(v___f_2332_, 2, v_inst_2323_);
lean_closure_set(v___f_2332_, 3, v_inst_2324_);
lean_closure_set(v___f_2332_, 4, v_toBind_2327_);
lean_closure_set(v___f_2332_, 5, v___f_2331_);
v___x_2333_ = lean_apply_4(v_toBind_2327_, lean_box(0), lean_box(0), v_getRing_2328_, v___f_2332_);
return v___x_2333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn(lean_object* v_m_2334_, lean_object* v_inst_2335_, lean_object* v_inst_2336_, lean_object* v_inst_2337_, lean_object* v_inst_2338_){
_start:
{
lean_object* v___x_2339_; 
v___x_2339_ = l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(v_inst_2335_, v_inst_2336_, v_inst_2337_, v_inst_2338_);
return v___x_2339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__0(lean_object* v_invFn_2340_, lean_object* v_s_2341_){
_start:
{
lean_object* v_toRing_2342_; lean_object* v_divFn_x3f_2343_; lean_object* v_zpowFn_x3f_2344_; lean_object* v_semiringId_x3f_2345_; lean_object* v_commSemiringInst_2346_; lean_object* v_commRingInst_2347_; lean_object* v_noZeroDivInst_x3f_2348_; lean_object* v_fieldInst_x3f_2349_; lean_object* v_powIdentityInst_x3f_2350_; lean_object* v___x_2352_; uint8_t v_isShared_2353_; uint8_t v_isSharedCheck_2358_; 
v_toRing_2342_ = lean_ctor_get(v_s_2341_, 0);
v_divFn_x3f_2343_ = lean_ctor_get(v_s_2341_, 2);
v_zpowFn_x3f_2344_ = lean_ctor_get(v_s_2341_, 3);
v_semiringId_x3f_2345_ = lean_ctor_get(v_s_2341_, 4);
v_commSemiringInst_2346_ = lean_ctor_get(v_s_2341_, 5);
v_commRingInst_2347_ = lean_ctor_get(v_s_2341_, 6);
v_noZeroDivInst_x3f_2348_ = lean_ctor_get(v_s_2341_, 7);
v_fieldInst_x3f_2349_ = lean_ctor_get(v_s_2341_, 8);
v_powIdentityInst_x3f_2350_ = lean_ctor_get(v_s_2341_, 9);
v_isSharedCheck_2358_ = !lean_is_exclusive(v_s_2341_);
if (v_isSharedCheck_2358_ == 0)
{
lean_object* v_unused_2359_; 
v_unused_2359_ = lean_ctor_get(v_s_2341_, 1);
lean_dec(v_unused_2359_);
v___x_2352_ = v_s_2341_;
v_isShared_2353_ = v_isSharedCheck_2358_;
goto v_resetjp_2351_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2350_);
lean_inc(v_fieldInst_x3f_2349_);
lean_inc(v_noZeroDivInst_x3f_2348_);
lean_inc(v_commRingInst_2347_);
lean_inc(v_commSemiringInst_2346_);
lean_inc(v_semiringId_x3f_2345_);
lean_inc(v_zpowFn_x3f_2344_);
lean_inc(v_divFn_x3f_2343_);
lean_inc(v_toRing_2342_);
lean_dec(v_s_2341_);
v___x_2352_ = lean_box(0);
v_isShared_2353_ = v_isSharedCheck_2358_;
goto v_resetjp_2351_;
}
v_resetjp_2351_:
{
lean_object* v___x_2354_; lean_object* v___x_2356_; 
v___x_2354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2354_, 0, v_invFn_2340_);
if (v_isShared_2353_ == 0)
{
lean_ctor_set(v___x_2352_, 1, v___x_2354_);
v___x_2356_ = v___x_2352_;
goto v_reusejp_2355_;
}
else
{
lean_object* v_reuseFailAlloc_2357_; 
v_reuseFailAlloc_2357_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2357_, 0, v_toRing_2342_);
lean_ctor_set(v_reuseFailAlloc_2357_, 1, v___x_2354_);
lean_ctor_set(v_reuseFailAlloc_2357_, 2, v_divFn_x3f_2343_);
lean_ctor_set(v_reuseFailAlloc_2357_, 3, v_zpowFn_x3f_2344_);
lean_ctor_set(v_reuseFailAlloc_2357_, 4, v_semiringId_x3f_2345_);
lean_ctor_set(v_reuseFailAlloc_2357_, 5, v_commSemiringInst_2346_);
lean_ctor_set(v_reuseFailAlloc_2357_, 6, v_commRingInst_2347_);
lean_ctor_set(v_reuseFailAlloc_2357_, 7, v_noZeroDivInst_x3f_2348_);
lean_ctor_set(v_reuseFailAlloc_2357_, 8, v_fieldInst_x3f_2349_);
lean_ctor_set(v_reuseFailAlloc_2357_, 9, v_powIdentityInst_x3f_2350_);
v___x_2356_ = v_reuseFailAlloc_2357_;
goto v_reusejp_2355_;
}
v_reusejp_2355_:
{
return v___x_2356_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__1(lean_object* v_toPure_2360_, lean_object* v_invFn_2361_, lean_object* v_____r_2362_){
_start:
{
lean_object* v___x_2363_; 
v___x_2363_ = lean_apply_2(v_toPure_2360_, lean_box(0), v_invFn_2361_);
return v___x_2363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__2(lean_object* v_toPure_2364_, lean_object* v_modifyCommRing_2365_, lean_object* v_toBind_2366_, lean_object* v_invFn_2367_){
_start:
{
lean_object* v___f_2368_; lean_object* v___f_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; 
lean_inc_ref(v_invFn_2367_);
v___f_2368_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2368_, 0, v_invFn_2367_);
v___f_2369_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2369_, 0, v_toPure_2364_);
lean_closure_set(v___f_2369_, 1, v_invFn_2367_);
v___x_2370_ = lean_apply_1(v_modifyCommRing_2365_, v___f_2368_);
v___x_2371_ = lean_apply_4(v_toBind_2366_, lean_box(0), lean_box(0), v___x_2370_, v___f_2369_);
return v___x_2371_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8(void){
_start:
{
lean_object* v___x_2387_; lean_object* v___x_2388_; 
v___x_2387_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__7));
v___x_2388_ = l_Lean_stringToMessageData(v___x_2387_);
return v___x_2388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3(lean_object* v_toPure_2389_, lean_object* v_inst_2390_, lean_object* v_inst_2391_, lean_object* v_inst_2392_, lean_object* v_inst_2393_, lean_object* v_toBind_2394_, lean_object* v___f_2395_, lean_object* v_ring_2396_){
_start:
{
lean_object* v_fieldInst_x3f_2397_; 
v_fieldInst_x3f_2397_ = lean_ctor_get(v_ring_2396_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2397_) == 1)
{
lean_object* v_invFn_x3f_2398_; 
lean_inc_ref(v_fieldInst_x3f_2397_);
v_invFn_x3f_2398_ = lean_ctor_get(v_ring_2396_, 1);
if (lean_obj_tag(v_invFn_x3f_2398_) == 1)
{
lean_object* v_val_2399_; lean_object* v___x_2400_; 
lean_inc_ref(v_invFn_x3f_2398_);
lean_dec_ref_known(v_fieldInst_x3f_2397_, 1);
lean_dec_ref(v_ring_2396_);
lean_dec(v___f_2395_);
lean_dec(v_toBind_2394_);
lean_dec_ref(v_inst_2393_);
lean_dec_ref(v_inst_2392_);
lean_dec_ref(v_inst_2391_);
lean_dec(v_inst_2390_);
v_val_2399_ = lean_ctor_get(v_invFn_x3f_2398_, 0);
lean_inc(v_val_2399_);
lean_dec_ref_known(v_invFn_x3f_2398_, 1);
v___x_2400_ = lean_apply_2(v_toPure_2389_, lean_box(0), v_val_2399_);
return v___x_2400_;
}
else
{
lean_object* v_toRing_2401_; lean_object* v_val_2402_; lean_object* v_type_2403_; lean_object* v_u_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v_expectedInst_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; 
lean_dec(v_toPure_2389_);
v_toRing_2401_ = lean_ctor_get(v_ring_2396_, 0);
lean_inc_ref(v_toRing_2401_);
lean_dec_ref(v_ring_2396_);
v_val_2402_ = lean_ctor_get(v_fieldInst_x3f_2397_, 0);
lean_inc(v_val_2402_);
lean_dec_ref_known(v_fieldInst_x3f_2397_, 1);
v_type_2403_ = lean_ctor_get(v_toRing_2401_, 1);
lean_inc_ref_n(v_type_2403_, 2);
v_u_2404_ = lean_ctor_get(v_toRing_2401_, 2);
lean_inc_n(v_u_2404_, 2);
lean_dec_ref(v_toRing_2401_);
v___x_2405_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2));
v___x_2406_ = lean_box(0);
v___x_2407_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2407_, 0, v_u_2404_);
lean_ctor_set(v___x_2407_, 1, v___x_2406_);
v___x_2408_ = l_Lean_mkConst(v___x_2405_, v___x_2407_);
v_expectedInst_2409_ = l_Lean_mkAppB(v___x_2408_, v_type_2403_, v_val_2402_);
v___x_2410_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__4));
v___x_2411_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__6));
v___x_2412_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_2390_, v_inst_2391_, v_inst_2392_, v_inst_2393_, v_type_2403_, v_u_2404_, v___x_2410_, v___x_2411_, v_expectedInst_2409_);
v___x_2413_ = lean_apply_4(v_toBind_2394_, lean_box(0), lean_box(0), v___x_2412_, v___f_2395_);
return v___x_2413_;
}
}
else
{
lean_object* v_toRing_2414_; lean_object* v_type_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; 
lean_dec(v___f_2395_);
lean_dec(v_toBind_2394_);
lean_dec_ref(v_inst_2393_);
lean_dec(v_inst_2390_);
lean_dec(v_toPure_2389_);
v_toRing_2414_ = lean_ctor_get(v_ring_2396_, 0);
lean_inc_ref(v_toRing_2414_);
lean_dec_ref(v_ring_2396_);
v_type_2415_ = lean_ctor_get(v_toRing_2414_, 1);
lean_inc_ref(v_type_2415_);
lean_dec_ref(v_toRing_2414_);
v___x_2416_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2417_ = l_Lean_indentExpr(v_type_2415_);
v___x_2418_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2418_, 0, v___x_2416_);
lean_ctor_set(v___x_2418_, 1, v___x_2417_);
v___x_2419_ = l_Lean_throwError___redArg(v_inst_2392_, v_inst_2391_, v___x_2418_);
return v___x_2419_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg(lean_object* v_inst_2420_, lean_object* v_inst_2421_, lean_object* v_inst_2422_, lean_object* v_inst_2423_, lean_object* v_inst_2424_){
_start:
{
lean_object* v_toApplicative_2425_; lean_object* v_toBind_2426_; lean_object* v_getCommRing_2427_; lean_object* v_modifyCommRing_2428_; lean_object* v_toPure_2429_; lean_object* v___f_2430_; lean_object* v___f_2431_; lean_object* v___x_2432_; 
v_toApplicative_2425_ = lean_ctor_get(v_inst_2422_, 0);
v_toBind_2426_ = lean_ctor_get(v_inst_2422_, 1);
lean_inc_n(v_toBind_2426_, 3);
v_getCommRing_2427_ = lean_ctor_get(v_inst_2424_, 0);
lean_inc(v_getCommRing_2427_);
v_modifyCommRing_2428_ = lean_ctor_get(v_inst_2424_, 1);
lean_inc(v_modifyCommRing_2428_);
lean_dec_ref(v_inst_2424_);
v_toPure_2429_ = lean_ctor_get(v_toApplicative_2425_, 1);
lean_inc_n(v_toPure_2429_, 2);
v___f_2430_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2430_, 0, v_toPure_2429_);
lean_closure_set(v___f_2430_, 1, v_modifyCommRing_2428_);
lean_closure_set(v___f_2430_, 2, v_toBind_2426_);
v___f_2431_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2431_, 0, v_toPure_2429_);
lean_closure_set(v___f_2431_, 1, v_inst_2420_);
lean_closure_set(v___f_2431_, 2, v_inst_2421_);
lean_closure_set(v___f_2431_, 3, v_inst_2422_);
lean_closure_set(v___f_2431_, 4, v_inst_2423_);
lean_closure_set(v___f_2431_, 5, v_toBind_2426_);
lean_closure_set(v___f_2431_, 6, v___f_2430_);
v___x_2432_ = lean_apply_4(v_toBind_2426_, lean_box(0), lean_box(0), v_getCommRing_2427_, v___f_2431_);
return v___x_2432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn(lean_object* v_m_2433_, lean_object* v_inst_2434_, lean_object* v_inst_2435_, lean_object* v_inst_2436_, lean_object* v_inst_2437_, lean_object* v_inst_2438_){
_start:
{
lean_object* v___x_2439_; 
v___x_2439_ = l_Lean_Meta_Sym_Arith_getInvFn___redArg(v_inst_2434_, v_inst_2435_, v_inst_2436_, v_inst_2437_, v_inst_2438_);
return v___x_2439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__0(lean_object* v_divFn_2440_, lean_object* v_s_2441_){
_start:
{
lean_object* v_toRing_2442_; lean_object* v_invFn_x3f_2443_; lean_object* v_zpowFn_x3f_2444_; lean_object* v_semiringId_x3f_2445_; lean_object* v_commSemiringInst_2446_; lean_object* v_commRingInst_2447_; lean_object* v_noZeroDivInst_x3f_2448_; lean_object* v_fieldInst_x3f_2449_; lean_object* v_powIdentityInst_x3f_2450_; lean_object* v___x_2452_; uint8_t v_isShared_2453_; uint8_t v_isSharedCheck_2458_; 
v_toRing_2442_ = lean_ctor_get(v_s_2441_, 0);
v_invFn_x3f_2443_ = lean_ctor_get(v_s_2441_, 1);
v_zpowFn_x3f_2444_ = lean_ctor_get(v_s_2441_, 3);
v_semiringId_x3f_2445_ = lean_ctor_get(v_s_2441_, 4);
v_commSemiringInst_2446_ = lean_ctor_get(v_s_2441_, 5);
v_commRingInst_2447_ = lean_ctor_get(v_s_2441_, 6);
v_noZeroDivInst_x3f_2448_ = lean_ctor_get(v_s_2441_, 7);
v_fieldInst_x3f_2449_ = lean_ctor_get(v_s_2441_, 8);
v_powIdentityInst_x3f_2450_ = lean_ctor_get(v_s_2441_, 9);
v_isSharedCheck_2458_ = !lean_is_exclusive(v_s_2441_);
if (v_isSharedCheck_2458_ == 0)
{
lean_object* v_unused_2459_; 
v_unused_2459_ = lean_ctor_get(v_s_2441_, 2);
lean_dec(v_unused_2459_);
v___x_2452_ = v_s_2441_;
v_isShared_2453_ = v_isSharedCheck_2458_;
goto v_resetjp_2451_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2450_);
lean_inc(v_fieldInst_x3f_2449_);
lean_inc(v_noZeroDivInst_x3f_2448_);
lean_inc(v_commRingInst_2447_);
lean_inc(v_commSemiringInst_2446_);
lean_inc(v_semiringId_x3f_2445_);
lean_inc(v_zpowFn_x3f_2444_);
lean_inc(v_invFn_x3f_2443_);
lean_inc(v_toRing_2442_);
lean_dec(v_s_2441_);
v___x_2452_ = lean_box(0);
v_isShared_2453_ = v_isSharedCheck_2458_;
goto v_resetjp_2451_;
}
v_resetjp_2451_:
{
lean_object* v___x_2454_; lean_object* v___x_2456_; 
v___x_2454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2454_, 0, v_divFn_2440_);
if (v_isShared_2453_ == 0)
{
lean_ctor_set(v___x_2452_, 2, v___x_2454_);
v___x_2456_ = v___x_2452_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v_toRing_2442_);
lean_ctor_set(v_reuseFailAlloc_2457_, 1, v_invFn_x3f_2443_);
lean_ctor_set(v_reuseFailAlloc_2457_, 2, v___x_2454_);
lean_ctor_set(v_reuseFailAlloc_2457_, 3, v_zpowFn_x3f_2444_);
lean_ctor_set(v_reuseFailAlloc_2457_, 4, v_semiringId_x3f_2445_);
lean_ctor_set(v_reuseFailAlloc_2457_, 5, v_commSemiringInst_2446_);
lean_ctor_set(v_reuseFailAlloc_2457_, 6, v_commRingInst_2447_);
lean_ctor_set(v_reuseFailAlloc_2457_, 7, v_noZeroDivInst_x3f_2448_);
lean_ctor_set(v_reuseFailAlloc_2457_, 8, v_fieldInst_x3f_2449_);
lean_ctor_set(v_reuseFailAlloc_2457_, 9, v_powIdentityInst_x3f_2450_);
v___x_2456_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
return v___x_2456_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__1(lean_object* v_toPure_2460_, lean_object* v_divFn_2461_, lean_object* v_____r_2462_){
_start:
{
lean_object* v___x_2463_; 
v___x_2463_ = lean_apply_2(v_toPure_2460_, lean_box(0), v_divFn_2461_);
return v___x_2463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__2(lean_object* v_toPure_2464_, lean_object* v_modifyCommRing_2465_, lean_object* v_toBind_2466_, lean_object* v_divFn_2467_){
_start:
{
lean_object* v___f_2468_; lean_object* v___f_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; 
lean_inc_ref(v_divFn_2467_);
v___f_2468_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2468_, 0, v_divFn_2467_);
v___f_2469_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2469_, 0, v_toPure_2464_);
lean_closure_set(v___f_2469_, 1, v_divFn_2467_);
v___x_2470_ = lean_apply_1(v_modifyCommRing_2465_, v___f_2468_);
v___x_2471_ = lean_apply_4(v_toBind_2466_, lean_box(0), lean_box(0), v___x_2470_, v___f_2469_);
return v___x_2471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3(lean_object* v_toPure_2488_, lean_object* v_inst_2489_, lean_object* v_inst_2490_, lean_object* v_inst_2491_, lean_object* v_inst_2492_, lean_object* v_toBind_2493_, lean_object* v___f_2494_, lean_object* v_ring_2495_){
_start:
{
lean_object* v_fieldInst_x3f_2496_; 
v_fieldInst_x3f_2496_ = lean_ctor_get(v_ring_2495_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2496_) == 1)
{
lean_object* v_divFn_x3f_2497_; 
lean_inc_ref(v_fieldInst_x3f_2496_);
v_divFn_x3f_2497_ = lean_ctor_get(v_ring_2495_, 2);
if (lean_obj_tag(v_divFn_x3f_2497_) == 1)
{
lean_object* v_val_2498_; lean_object* v___x_2499_; 
lean_inc_ref(v_divFn_x3f_2497_);
lean_dec_ref_known(v_fieldInst_x3f_2496_, 1);
lean_dec_ref(v_ring_2495_);
lean_dec(v___f_2494_);
lean_dec(v_toBind_2493_);
lean_dec_ref(v_inst_2492_);
lean_dec_ref(v_inst_2491_);
lean_dec_ref(v_inst_2490_);
lean_dec(v_inst_2489_);
v_val_2498_ = lean_ctor_get(v_divFn_x3f_2497_, 0);
lean_inc(v_val_2498_);
lean_dec_ref_known(v_divFn_x3f_2497_, 1);
v___x_2499_ = lean_apply_2(v_toPure_2488_, lean_box(0), v_val_2498_);
return v___x_2499_;
}
else
{
lean_object* v_toRing_2500_; lean_object* v_val_2501_; lean_object* v_type_2502_; lean_object* v_u_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v_expectedInst_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; 
lean_dec(v_toPure_2488_);
v_toRing_2500_ = lean_ctor_get(v_ring_2495_, 0);
lean_inc_ref(v_toRing_2500_);
lean_dec_ref(v_ring_2495_);
v_val_2501_ = lean_ctor_get(v_fieldInst_x3f_2496_, 0);
lean_inc(v_val_2501_);
lean_dec_ref_known(v_fieldInst_x3f_2496_, 1);
v_type_2502_ = lean_ctor_get(v_toRing_2500_, 1);
lean_inc_ref_n(v_type_2502_, 3);
v_u_2503_ = lean_ctor_get(v_toRing_2500_, 2);
lean_inc_n(v_u_2503_, 2);
lean_dec_ref(v_toRing_2500_);
v___x_2504_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__1));
v___x_2505_ = lean_box(0);
v___x_2506_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2506_, 0, v_u_2503_);
lean_ctor_set(v___x_2506_, 1, v___x_2505_);
lean_inc_ref(v___x_2506_);
v___x_2507_ = l_Lean_mkConst(v___x_2504_, v___x_2506_);
v___x_2508_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3));
v___x_2509_ = l_Lean_mkConst(v___x_2508_, v___x_2506_);
v___x_2510_ = l_Lean_mkAppB(v___x_2509_, v_type_2502_, v_val_2501_);
v_expectedInst_2511_ = l_Lean_mkAppB(v___x_2507_, v_type_2502_, v___x_2510_);
v___x_2512_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__5));
v___x_2513_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__7));
v___x_2514_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2489_, v_inst_2490_, v_inst_2491_, v_inst_2492_, v_type_2502_, v_u_2503_, v___x_2512_, v___x_2513_, v_expectedInst_2511_);
v___x_2515_ = lean_apply_4(v_toBind_2493_, lean_box(0), lean_box(0), v___x_2514_, v___f_2494_);
return v___x_2515_;
}
}
else
{
lean_object* v_toRing_2516_; lean_object* v_type_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; 
lean_dec(v___f_2494_);
lean_dec(v_toBind_2493_);
lean_dec_ref(v_inst_2492_);
lean_dec(v_inst_2489_);
lean_dec(v_toPure_2488_);
v_toRing_2516_ = lean_ctor_get(v_ring_2495_, 0);
lean_inc_ref(v_toRing_2516_);
lean_dec_ref(v_ring_2495_);
v_type_2517_ = lean_ctor_get(v_toRing_2516_, 1);
lean_inc_ref(v_type_2517_);
lean_dec_ref(v_toRing_2516_);
v___x_2518_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2519_ = l_Lean_indentExpr(v_type_2517_);
v___x_2520_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2520_, 0, v___x_2518_);
lean_ctor_set(v___x_2520_, 1, v___x_2519_);
v___x_2521_ = l_Lean_throwError___redArg(v_inst_2491_, v_inst_2490_, v___x_2520_);
return v___x_2521_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg(lean_object* v_inst_2522_, lean_object* v_inst_2523_, lean_object* v_inst_2524_, lean_object* v_inst_2525_, lean_object* v_inst_2526_){
_start:
{
lean_object* v_toApplicative_2527_; lean_object* v_toBind_2528_; lean_object* v_getCommRing_2529_; lean_object* v_modifyCommRing_2530_; lean_object* v_toPure_2531_; lean_object* v___f_2532_; lean_object* v___f_2533_; lean_object* v___x_2534_; 
v_toApplicative_2527_ = lean_ctor_get(v_inst_2524_, 0);
v_toBind_2528_ = lean_ctor_get(v_inst_2524_, 1);
lean_inc_n(v_toBind_2528_, 3);
v_getCommRing_2529_ = lean_ctor_get(v_inst_2526_, 0);
lean_inc(v_getCommRing_2529_);
v_modifyCommRing_2530_ = lean_ctor_get(v_inst_2526_, 1);
lean_inc(v_modifyCommRing_2530_);
lean_dec_ref(v_inst_2526_);
v_toPure_2531_ = lean_ctor_get(v_toApplicative_2527_, 1);
lean_inc_n(v_toPure_2531_, 2);
v___f_2532_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2532_, 0, v_toPure_2531_);
lean_closure_set(v___f_2532_, 1, v_modifyCommRing_2530_);
lean_closure_set(v___f_2532_, 2, v_toBind_2528_);
v___f_2533_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2533_, 0, v_toPure_2531_);
lean_closure_set(v___f_2533_, 1, v_inst_2522_);
lean_closure_set(v___f_2533_, 2, v_inst_2523_);
lean_closure_set(v___f_2533_, 3, v_inst_2524_);
lean_closure_set(v___f_2533_, 4, v_inst_2525_);
lean_closure_set(v___f_2533_, 5, v_toBind_2528_);
lean_closure_set(v___f_2533_, 6, v___f_2532_);
v___x_2534_ = lean_apply_4(v_toBind_2528_, lean_box(0), lean_box(0), v_getCommRing_2529_, v___f_2533_);
return v___x_2534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn(lean_object* v_m_2535_, lean_object* v_inst_2536_, lean_object* v_inst_2537_, lean_object* v_inst_2538_, lean_object* v_inst_2539_, lean_object* v_inst_2540_){
_start:
{
lean_object* v___x_2541_; 
v___x_2541_ = l_Lean_Meta_Sym_Arith_getDivFn___redArg(v_inst_2536_, v_inst_2537_, v_inst_2538_, v_inst_2539_, v_inst_2540_);
return v___x_2541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__0(lean_object* v_zpowFn_2542_, lean_object* v_s_2543_){
_start:
{
lean_object* v_toRing_2544_; lean_object* v_invFn_x3f_2545_; lean_object* v_divFn_x3f_2546_; lean_object* v_semiringId_x3f_2547_; lean_object* v_commSemiringInst_2548_; lean_object* v_commRingInst_2549_; lean_object* v_noZeroDivInst_x3f_2550_; lean_object* v_fieldInst_x3f_2551_; lean_object* v_powIdentityInst_x3f_2552_; lean_object* v___x_2554_; uint8_t v_isShared_2555_; uint8_t v_isSharedCheck_2560_; 
v_toRing_2544_ = lean_ctor_get(v_s_2543_, 0);
v_invFn_x3f_2545_ = lean_ctor_get(v_s_2543_, 1);
v_divFn_x3f_2546_ = lean_ctor_get(v_s_2543_, 2);
v_semiringId_x3f_2547_ = lean_ctor_get(v_s_2543_, 4);
v_commSemiringInst_2548_ = lean_ctor_get(v_s_2543_, 5);
v_commRingInst_2549_ = lean_ctor_get(v_s_2543_, 6);
v_noZeroDivInst_x3f_2550_ = lean_ctor_get(v_s_2543_, 7);
v_fieldInst_x3f_2551_ = lean_ctor_get(v_s_2543_, 8);
v_powIdentityInst_x3f_2552_ = lean_ctor_get(v_s_2543_, 9);
v_isSharedCheck_2560_ = !lean_is_exclusive(v_s_2543_);
if (v_isSharedCheck_2560_ == 0)
{
lean_object* v_unused_2561_; 
v_unused_2561_ = lean_ctor_get(v_s_2543_, 3);
lean_dec(v_unused_2561_);
v___x_2554_ = v_s_2543_;
v_isShared_2555_ = v_isSharedCheck_2560_;
goto v_resetjp_2553_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2552_);
lean_inc(v_fieldInst_x3f_2551_);
lean_inc(v_noZeroDivInst_x3f_2550_);
lean_inc(v_commRingInst_2549_);
lean_inc(v_commSemiringInst_2548_);
lean_inc(v_semiringId_x3f_2547_);
lean_inc(v_divFn_x3f_2546_);
lean_inc(v_invFn_x3f_2545_);
lean_inc(v_toRing_2544_);
lean_dec(v_s_2543_);
v___x_2554_ = lean_box(0);
v_isShared_2555_ = v_isSharedCheck_2560_;
goto v_resetjp_2553_;
}
v_resetjp_2553_:
{
lean_object* v___x_2556_; lean_object* v___x_2558_; 
v___x_2556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2556_, 0, v_zpowFn_2542_);
if (v_isShared_2555_ == 0)
{
lean_ctor_set(v___x_2554_, 3, v___x_2556_);
v___x_2558_ = v___x_2554_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v_toRing_2544_);
lean_ctor_set(v_reuseFailAlloc_2559_, 1, v_invFn_x3f_2545_);
lean_ctor_set(v_reuseFailAlloc_2559_, 2, v_divFn_x3f_2546_);
lean_ctor_set(v_reuseFailAlloc_2559_, 3, v___x_2556_);
lean_ctor_set(v_reuseFailAlloc_2559_, 4, v_semiringId_x3f_2547_);
lean_ctor_set(v_reuseFailAlloc_2559_, 5, v_commSemiringInst_2548_);
lean_ctor_set(v_reuseFailAlloc_2559_, 6, v_commRingInst_2549_);
lean_ctor_set(v_reuseFailAlloc_2559_, 7, v_noZeroDivInst_x3f_2550_);
lean_ctor_set(v_reuseFailAlloc_2559_, 8, v_fieldInst_x3f_2551_);
lean_ctor_set(v_reuseFailAlloc_2559_, 9, v_powIdentityInst_x3f_2552_);
v___x_2558_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
return v___x_2558_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__1(lean_object* v_toPure_2562_, lean_object* v_zpowFn_2563_, lean_object* v_____r_2564_){
_start:
{
lean_object* v___x_2565_; 
v___x_2565_ = lean_apply_2(v_toPure_2562_, lean_box(0), v_zpowFn_2563_);
return v___x_2565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__2(lean_object* v_toPure_2566_, lean_object* v_modifyCommRing_2567_, lean_object* v_toBind_2568_, lean_object* v_zpowFn_2569_){
_start:
{
lean_object* v___f_2570_; lean_object* v___f_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; 
lean_inc_ref(v_zpowFn_2569_);
v___f_2570_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2570_, 0, v_zpowFn_2569_);
v___f_2571_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2571_, 0, v_toPure_2566_);
lean_closure_set(v___f_2571_, 1, v_zpowFn_2569_);
v___x_2572_ = lean_apply_1(v_modifyCommRing_2567_, v___f_2570_);
v___x_2573_ = lean_apply_4(v_toBind_2568_, lean_box(0), lean_box(0), v___x_2572_, v___f_2571_);
return v___x_2573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__3(lean_object* v_inst_2574_, lean_object* v___x_2575_, lean_object* v___x_2576_, lean_object* v_type_2577_, lean_object* v___x_2578_, lean_object* v_inst_2579_, lean_object* v_toBind_2580_, lean_object* v___f_2581_, lean_object* v_____r_2582_){
_start:
{
lean_object* v_canonExpr_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; 
v_canonExpr_2583_ = lean_ctor_get(v_inst_2574_, 0);
lean_inc(v_canonExpr_2583_);
lean_dec_ref(v_inst_2574_);
v___x_2584_ = l_Lean_mkConst(v___x_2575_, v___x_2576_);
lean_inc_ref(v_type_2577_);
v___x_2585_ = l_Lean_mkApp4(v___x_2584_, v_type_2577_, v___x_2578_, v_type_2577_, v_inst_2579_);
v___x_2586_ = lean_apply_1(v_canonExpr_2583_, v___x_2585_);
v___x_2587_ = lean_apply_4(v_toBind_2580_, lean_box(0), lean_box(0), v___x_2586_, v___f_2581_);
return v___x_2587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4(lean_object* v___x_2594_, lean_object* v_inst_2595_, lean_object* v___x_2596_, lean_object* v_type_2597_, lean_object* v___x_2598_, lean_object* v_toBind_2599_, lean_object* v___f_2600_, lean_object* v___x_2601_, lean_object* v_val_2602_, lean_object* v_inst_2603_, lean_object* v_inst_2604_){
_start:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___f_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; 
v___x_2605_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4));
v___x_2606_ = l_Lean_Name_mkStr2(v___x_2594_, v___x_2605_);
lean_inc(v_toBind_2599_);
lean_inc_ref(v_inst_2604_);
lean_inc_ref(v_type_2597_);
lean_inc(v___x_2606_);
v___f_2607_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__3), 9, 8);
lean_closure_set(v___f_2607_, 0, v_inst_2595_);
lean_closure_set(v___f_2607_, 1, v___x_2606_);
lean_closure_set(v___f_2607_, 2, v___x_2596_);
lean_closure_set(v___f_2607_, 3, v_type_2597_);
lean_closure_set(v___f_2607_, 4, v___x_2598_);
lean_closure_set(v___f_2607_, 5, v_inst_2604_);
lean_closure_set(v___f_2607_, 6, v_toBind_2599_);
lean_closure_set(v___f_2607_, 7, v___f_2600_);
v___x_2608_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1));
v___x_2609_ = l_Lean_mkConst(v___x_2608_, v___x_2601_);
v___x_2610_ = l_Lean_mkAppB(v___x_2609_, v_type_2597_, v_val_2602_);
v___x_2611_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_2611_, 0, v___x_2606_);
lean_closure_set(v___x_2611_, 1, v_inst_2604_);
lean_closure_set(v___x_2611_, 2, v___x_2610_);
v___x_2612_ = lean_apply_2(v_inst_2603_, lean_box(0), v___x_2611_);
v___x_2613_ = lean_apply_4(v_toBind_2599_, lean_box(0), lean_box(0), v___x_2612_, v___f_2607_);
return v___x_2613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__5(lean_object* v_toPure_2614_, lean_object* v_inst_2615_, lean_object* v_toBind_2616_, lean_object* v___f_2617_, lean_object* v_inst_2618_, lean_object* v_inst_2619_, lean_object* v_inst_2620_, lean_object* v_ring_2621_){
_start:
{
lean_object* v_fieldInst_x3f_2622_; 
v_fieldInst_x3f_2622_ = lean_ctor_get(v_ring_2621_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2622_) == 1)
{
lean_object* v_zpowFn_x3f_2623_; 
lean_inc_ref(v_fieldInst_x3f_2622_);
v_zpowFn_x3f_2623_ = lean_ctor_get(v_ring_2621_, 3);
if (lean_obj_tag(v_zpowFn_x3f_2623_) == 1)
{
lean_object* v_val_2624_; lean_object* v___x_2625_; 
lean_inc_ref(v_zpowFn_x3f_2623_);
lean_dec_ref_known(v_fieldInst_x3f_2622_, 1);
lean_dec_ref(v_ring_2621_);
lean_dec_ref(v_inst_2620_);
lean_dec_ref(v_inst_2619_);
lean_dec(v_inst_2618_);
lean_dec(v___f_2617_);
lean_dec(v_toBind_2616_);
lean_dec_ref(v_inst_2615_);
v_val_2624_ = lean_ctor_get(v_zpowFn_x3f_2623_, 0);
lean_inc(v_val_2624_);
lean_dec_ref_known(v_zpowFn_x3f_2623_, 1);
v___x_2625_ = lean_apply_2(v_toPure_2614_, lean_box(0), v_val_2624_);
return v___x_2625_;
}
else
{
lean_object* v_toRing_2626_; lean_object* v_val_2627_; lean_object* v_type_2628_; lean_object* v_u_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___f_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; 
lean_dec(v_toPure_2614_);
v_toRing_2626_ = lean_ctor_get(v_ring_2621_, 0);
lean_inc_ref(v_toRing_2626_);
lean_dec_ref(v_ring_2621_);
v_val_2627_ = lean_ctor_get(v_fieldInst_x3f_2622_, 0);
lean_inc(v_val_2627_);
lean_dec_ref_known(v_fieldInst_x3f_2622_, 1);
v_type_2628_ = lean_ctor_get(v_toRing_2626_, 1);
lean_inc_ref_n(v_type_2628_, 3);
v_u_2629_ = lean_ctor_get(v_toRing_2626_, 2);
lean_inc_n(v_u_2629_, 2);
lean_dec_ref(v_toRing_2626_);
v___x_2630_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0));
v___x_2631_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1));
v___x_2632_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_2633_ = lean_box(0);
v___x_2634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2634_, 0, v_u_2629_);
lean_ctor_set(v___x_2634_, 1, v___x_2633_);
lean_inc_ref(v___x_2634_);
v___x_2635_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2635_, 0, v___x_2632_);
lean_ctor_set(v___x_2635_, 1, v___x_2634_);
v___x_2636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2636_, 0, v_u_2629_);
lean_ctor_set(v___x_2636_, 1, v___x_2635_);
lean_inc_ref(v___x_2636_);
v___x_2637_ = l_Lean_mkConst(v___x_2631_, v___x_2636_);
v___x_2638_ = l_Lean_Int_mkType;
lean_inc(v_toBind_2616_);
lean_inc_ref(v_inst_2615_);
v___f_2639_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4), 11, 10);
lean_closure_set(v___f_2639_, 0, v___x_2630_);
lean_closure_set(v___f_2639_, 1, v_inst_2615_);
lean_closure_set(v___f_2639_, 2, v___x_2636_);
lean_closure_set(v___f_2639_, 3, v_type_2628_);
lean_closure_set(v___f_2639_, 4, v___x_2638_);
lean_closure_set(v___f_2639_, 5, v_toBind_2616_);
lean_closure_set(v___f_2639_, 6, v___f_2617_);
lean_closure_set(v___f_2639_, 7, v___x_2634_);
lean_closure_set(v___f_2639_, 8, v_val_2627_);
lean_closure_set(v___f_2639_, 9, v_inst_2618_);
v___x_2640_ = l_Lean_mkApp3(v___x_2637_, v_type_2628_, v___x_2638_, v_type_2628_);
v___x_2641_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_2619_, v_inst_2620_, v_inst_2615_, v___x_2640_);
v___x_2642_ = lean_apply_4(v_toBind_2616_, lean_box(0), lean_box(0), v___x_2641_, v___f_2639_);
return v___x_2642_;
}
}
else
{
lean_object* v_toRing_2643_; lean_object* v_type_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; 
lean_dec(v_inst_2618_);
lean_dec(v___f_2617_);
lean_dec(v_toBind_2616_);
lean_dec_ref(v_inst_2615_);
lean_dec(v_toPure_2614_);
v_toRing_2643_ = lean_ctor_get(v_ring_2621_, 0);
lean_inc_ref(v_toRing_2643_);
lean_dec_ref(v_ring_2621_);
v_type_2644_ = lean_ctor_get(v_toRing_2643_, 1);
lean_inc_ref(v_type_2644_);
lean_dec_ref(v_toRing_2643_);
v___x_2645_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2646_ = l_Lean_indentExpr(v_type_2644_);
v___x_2647_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2647_, 0, v___x_2645_);
lean_ctor_set(v___x_2647_, 1, v___x_2646_);
v___x_2648_ = l_Lean_throwError___redArg(v_inst_2619_, v_inst_2620_, v___x_2647_);
return v___x_2648_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg(lean_object* v_inst_2649_, lean_object* v_inst_2650_, lean_object* v_inst_2651_, lean_object* v_inst_2652_, lean_object* v_inst_2653_){
_start:
{
lean_object* v_toApplicative_2654_; lean_object* v_toBind_2655_; lean_object* v_getCommRing_2656_; lean_object* v_modifyCommRing_2657_; lean_object* v_toPure_2658_; lean_object* v___f_2659_; lean_object* v___f_2660_; lean_object* v___x_2661_; 
v_toApplicative_2654_ = lean_ctor_get(v_inst_2651_, 0);
v_toBind_2655_ = lean_ctor_get(v_inst_2651_, 1);
lean_inc_n(v_toBind_2655_, 3);
v_getCommRing_2656_ = lean_ctor_get(v_inst_2653_, 0);
lean_inc(v_getCommRing_2656_);
v_modifyCommRing_2657_ = lean_ctor_get(v_inst_2653_, 1);
lean_inc(v_modifyCommRing_2657_);
lean_dec_ref(v_inst_2653_);
v_toPure_2658_ = lean_ctor_get(v_toApplicative_2654_, 1);
lean_inc_n(v_toPure_2658_, 2);
v___f_2659_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2659_, 0, v_toPure_2658_);
lean_closure_set(v___f_2659_, 1, v_modifyCommRing_2657_);
lean_closure_set(v___f_2659_, 2, v_toBind_2655_);
v___f_2660_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__5), 8, 7);
lean_closure_set(v___f_2660_, 0, v_toPure_2658_);
lean_closure_set(v___f_2660_, 1, v_inst_2652_);
lean_closure_set(v___f_2660_, 2, v_toBind_2655_);
lean_closure_set(v___f_2660_, 3, v___f_2659_);
lean_closure_set(v___f_2660_, 4, v_inst_2649_);
lean_closure_set(v___f_2660_, 5, v_inst_2651_);
lean_closure_set(v___f_2660_, 6, v_inst_2650_);
v___x_2661_ = lean_apply_4(v_toBind_2655_, lean_box(0), lean_box(0), v_getCommRing_2656_, v___f_2660_);
return v___x_2661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn(lean_object* v_m_2662_, lean_object* v_inst_2663_, lean_object* v_inst_2664_, lean_object* v_inst_2665_, lean_object* v_inst_2666_, lean_object* v_inst_2667_){
_start:
{
lean_object* v___x_2668_; 
v___x_2668_ = l_Lean_Meta_Sym_Arith_getZPowFn___redArg(v_inst_2663_, v_inst_2664_, v_inst_2665_, v_inst_2666_, v_inst_2667_);
return v___x_2668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__0(lean_object* v_fn_2669_, lean_object* v_s_2670_){
_start:
{
lean_object* v_id_2671_; lean_object* v_type_2672_; lean_object* v_u_2673_; lean_object* v_semiringInst_2674_; lean_object* v_charInst_x3f_2675_; uint8_t v_symbolicChar_2676_; lean_object* v_addFn_x3f_2677_; lean_object* v_mulFn_x3f_2678_; lean_object* v_powFn_x3f_2679_; lean_object* v_natCastFn_x3f_2680_; lean_object* v___x_2682_; uint8_t v_isShared_2683_; uint8_t v_isSharedCheck_2688_; 
v_id_2671_ = lean_ctor_get(v_s_2670_, 0);
v_type_2672_ = lean_ctor_get(v_s_2670_, 1);
v_u_2673_ = lean_ctor_get(v_s_2670_, 2);
v_semiringInst_2674_ = lean_ctor_get(v_s_2670_, 3);
v_charInst_x3f_2675_ = lean_ctor_get(v_s_2670_, 4);
v_symbolicChar_2676_ = lean_ctor_get_uint8(v_s_2670_, sizeof(void*)*10);
v_addFn_x3f_2677_ = lean_ctor_get(v_s_2670_, 5);
v_mulFn_x3f_2678_ = lean_ctor_get(v_s_2670_, 6);
v_powFn_x3f_2679_ = lean_ctor_get(v_s_2670_, 7);
v_natCastFn_x3f_2680_ = lean_ctor_get(v_s_2670_, 8);
v_isSharedCheck_2688_ = !lean_is_exclusive(v_s_2670_);
if (v_isSharedCheck_2688_ == 0)
{
lean_object* v_unused_2689_; 
v_unused_2689_ = lean_ctor_get(v_s_2670_, 9);
lean_dec(v_unused_2689_);
v___x_2682_ = v_s_2670_;
v_isShared_2683_ = v_isSharedCheck_2688_;
goto v_resetjp_2681_;
}
else
{
lean_inc(v_natCastFn_x3f_2680_);
lean_inc(v_powFn_x3f_2679_);
lean_inc(v_mulFn_x3f_2678_);
lean_inc(v_addFn_x3f_2677_);
lean_inc(v_charInst_x3f_2675_);
lean_inc(v_semiringInst_2674_);
lean_inc(v_u_2673_);
lean_inc(v_type_2672_);
lean_inc(v_id_2671_);
lean_dec(v_s_2670_);
v___x_2682_ = lean_box(0);
v_isShared_2683_ = v_isSharedCheck_2688_;
goto v_resetjp_2681_;
}
v_resetjp_2681_:
{
lean_object* v___x_2684_; lean_object* v___x_2686_; 
v___x_2684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2684_, 0, v_fn_2669_);
if (v_isShared_2683_ == 0)
{
lean_ctor_set(v___x_2682_, 9, v___x_2684_);
v___x_2686_ = v___x_2682_;
goto v_reusejp_2685_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v_id_2671_);
lean_ctor_set(v_reuseFailAlloc_2687_, 1, v_type_2672_);
lean_ctor_set(v_reuseFailAlloc_2687_, 2, v_u_2673_);
lean_ctor_set(v_reuseFailAlloc_2687_, 3, v_semiringInst_2674_);
lean_ctor_set(v_reuseFailAlloc_2687_, 4, v_charInst_x3f_2675_);
lean_ctor_set(v_reuseFailAlloc_2687_, 5, v_addFn_x3f_2677_);
lean_ctor_set(v_reuseFailAlloc_2687_, 6, v_mulFn_x3f_2678_);
lean_ctor_set(v_reuseFailAlloc_2687_, 7, v_powFn_x3f_2679_);
lean_ctor_set(v_reuseFailAlloc_2687_, 8, v_natCastFn_x3f_2680_);
lean_ctor_set(v_reuseFailAlloc_2687_, 9, v___x_2684_);
lean_ctor_set_uint8(v_reuseFailAlloc_2687_, sizeof(void*)*10, v_symbolicChar_2676_);
v___x_2686_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2685_;
}
v_reusejp_2685_:
{
return v___x_2686_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__2(lean_object* v_toPure_2690_, lean_object* v_modifySemiring_2691_, lean_object* v_toBind_2692_, lean_object* v_fn_2693_){
_start:
{
lean_object* v___f_2694_; lean_object* v___f_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; 
lean_inc_ref(v_fn_2693_);
v___f_2694_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2694_, 0, v_fn_2693_);
v___f_2695_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2695_, 0, v_toPure_2690_);
lean_closure_set(v___f_2695_, 1, v_fn_2693_);
v___x_2696_ = lean_apply_1(v_modifySemiring_2691_, v___f_2694_);
v___x_2697_ = lean_apply_4(v_toBind_2692_, lean_box(0), lean_box(0), v___x_2696_, v___f_2695_);
return v___x_2697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__1(lean_object* v_toPure_2698_, lean_object* v_inst_2699_, lean_object* v_inst_2700_, lean_object* v_inst_2701_, lean_object* v_toBind_2702_, lean_object* v___f_2703_, lean_object* v_sr_2704_){
_start:
{
lean_object* v_natSMulFn_x3f_2705_; 
v_natSMulFn_x3f_2705_ = lean_ctor_get(v_sr_2704_, 9);
if (lean_obj_tag(v_natSMulFn_x3f_2705_) == 1)
{
lean_object* v_val_2706_; lean_object* v___x_2707_; 
lean_inc_ref(v_natSMulFn_x3f_2705_);
lean_dec_ref(v_sr_2704_);
lean_dec(v___f_2703_);
lean_dec(v_toBind_2702_);
lean_dec_ref(v_inst_2701_);
lean_dec_ref(v_inst_2700_);
lean_dec(v_inst_2699_);
v_val_2706_ = lean_ctor_get(v_natSMulFn_x3f_2705_, 0);
lean_inc(v_val_2706_);
lean_dec_ref_known(v_natSMulFn_x3f_2705_, 1);
v___x_2707_ = lean_apply_2(v_toPure_2698_, lean_box(0), v_val_2706_);
return v___x_2707_;
}
else
{
lean_object* v_type_2708_; lean_object* v_u_2709_; lean_object* v_semiringInst_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; 
lean_dec(v_toPure_2698_);
v_type_2708_ = lean_ctor_get(v_sr_2704_, 1);
lean_inc_ref_n(v_type_2708_, 2);
v_u_2709_ = lean_ctor_get(v_sr_2704_, 2);
lean_inc_n(v_u_2709_, 2);
v_semiringInst_2710_ = lean_ctor_get(v_sr_2704_, 3);
lean_inc_ref(v_semiringInst_2710_);
lean_dec_ref(v_sr_2704_);
v___x_2711_ = l_Lean_Nat_mkType;
v___x_2712_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0));
v___x_2713_ = lean_box(0);
v___x_2714_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2714_, 0, v_u_2709_);
lean_ctor_set(v___x_2714_, 1, v___x_2713_);
v___x_2715_ = l_Lean_mkConst(v___x_2712_, v___x_2714_);
v___x_2716_ = l_Lean_mkAppB(v___x_2715_, v_type_2708_, v_semiringInst_2710_);
v___x_2717_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_2699_, v_inst_2700_, v_inst_2701_, v_u_2709_, v_type_2708_, v___x_2711_, v___x_2716_);
v___x_2718_ = lean_apply_4(v_toBind_2702_, lean_box(0), lean_box(0), v___x_2717_, v___f_2703_);
return v___x_2718_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg(lean_object* v_inst_2719_, lean_object* v_inst_2720_, lean_object* v_inst_2721_, lean_object* v_inst_2722_){
_start:
{
lean_object* v_toApplicative_2723_; lean_object* v_toBind_2724_; lean_object* v_getSemiring_2725_; lean_object* v_modifySemiring_2726_; lean_object* v_toPure_2727_; lean_object* v___f_2728_; lean_object* v___f_2729_; lean_object* v___x_2730_; 
v_toApplicative_2723_ = lean_ctor_get(v_inst_2720_, 0);
v_toBind_2724_ = lean_ctor_get(v_inst_2720_, 1);
lean_inc_n(v_toBind_2724_, 3);
v_getSemiring_2725_ = lean_ctor_get(v_inst_2722_, 0);
lean_inc(v_getSemiring_2725_);
v_modifySemiring_2726_ = lean_ctor_get(v_inst_2722_, 1);
lean_inc(v_modifySemiring_2726_);
lean_dec_ref(v_inst_2722_);
v_toPure_2727_ = lean_ctor_get(v_toApplicative_2723_, 1);
lean_inc_n(v_toPure_2727_, 2);
v___f_2728_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2728_, 0, v_toPure_2727_);
lean_closure_set(v___f_2728_, 1, v_modifySemiring_2726_);
lean_closure_set(v___f_2728_, 2, v_toBind_2724_);
v___f_2729_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2729_, 0, v_toPure_2727_);
lean_closure_set(v___f_2729_, 1, v_inst_2719_);
lean_closure_set(v___f_2729_, 2, v_inst_2720_);
lean_closure_set(v___f_2729_, 3, v_inst_2721_);
lean_closure_set(v___f_2729_, 4, v_toBind_2724_);
lean_closure_set(v___f_2729_, 5, v___f_2728_);
v___x_2730_ = lean_apply_4(v_toBind_2724_, lean_box(0), lean_box(0), v_getSemiring_2725_, v___f_2729_);
return v___x_2730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27(lean_object* v_m_2731_, lean_object* v_inst_2732_, lean_object* v_inst_2733_, lean_object* v_inst_2734_, lean_object* v_inst_2735_){
_start:
{
lean_object* v___x_2736_; 
v___x_2736_ = l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg(v_inst_2732_, v_inst_2733_, v_inst_2734_, v_inst_2735_);
return v___x_2736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__0(lean_object* v_addFn_2737_, lean_object* v_s_2738_){
_start:
{
lean_object* v_id_2739_; lean_object* v_type_2740_; lean_object* v_u_2741_; lean_object* v_semiringInst_2742_; lean_object* v_charInst_x3f_2743_; uint8_t v_symbolicChar_2744_; lean_object* v_mulFn_x3f_2745_; lean_object* v_powFn_x3f_2746_; lean_object* v_natCastFn_x3f_2747_; lean_object* v_natSMulFn_x3f_2748_; lean_object* v___x_2750_; uint8_t v_isShared_2751_; uint8_t v_isSharedCheck_2756_; 
v_id_2739_ = lean_ctor_get(v_s_2738_, 0);
v_type_2740_ = lean_ctor_get(v_s_2738_, 1);
v_u_2741_ = lean_ctor_get(v_s_2738_, 2);
v_semiringInst_2742_ = lean_ctor_get(v_s_2738_, 3);
v_charInst_x3f_2743_ = lean_ctor_get(v_s_2738_, 4);
v_symbolicChar_2744_ = lean_ctor_get_uint8(v_s_2738_, sizeof(void*)*10);
v_mulFn_x3f_2745_ = lean_ctor_get(v_s_2738_, 6);
v_powFn_x3f_2746_ = lean_ctor_get(v_s_2738_, 7);
v_natCastFn_x3f_2747_ = lean_ctor_get(v_s_2738_, 8);
v_natSMulFn_x3f_2748_ = lean_ctor_get(v_s_2738_, 9);
v_isSharedCheck_2756_ = !lean_is_exclusive(v_s_2738_);
if (v_isSharedCheck_2756_ == 0)
{
lean_object* v_unused_2757_; 
v_unused_2757_ = lean_ctor_get(v_s_2738_, 5);
lean_dec(v_unused_2757_);
v___x_2750_ = v_s_2738_;
v_isShared_2751_ = v_isSharedCheck_2756_;
goto v_resetjp_2749_;
}
else
{
lean_inc(v_natSMulFn_x3f_2748_);
lean_inc(v_natCastFn_x3f_2747_);
lean_inc(v_powFn_x3f_2746_);
lean_inc(v_mulFn_x3f_2745_);
lean_inc(v_charInst_x3f_2743_);
lean_inc(v_semiringInst_2742_);
lean_inc(v_u_2741_);
lean_inc(v_type_2740_);
lean_inc(v_id_2739_);
lean_dec(v_s_2738_);
v___x_2750_ = lean_box(0);
v_isShared_2751_ = v_isSharedCheck_2756_;
goto v_resetjp_2749_;
}
v_resetjp_2749_:
{
lean_object* v___x_2752_; lean_object* v___x_2754_; 
v___x_2752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2752_, 0, v_addFn_2737_);
if (v_isShared_2751_ == 0)
{
lean_ctor_set(v___x_2750_, 5, v___x_2752_);
v___x_2754_ = v___x_2750_;
goto v_reusejp_2753_;
}
else
{
lean_object* v_reuseFailAlloc_2755_; 
v_reuseFailAlloc_2755_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2755_, 0, v_id_2739_);
lean_ctor_set(v_reuseFailAlloc_2755_, 1, v_type_2740_);
lean_ctor_set(v_reuseFailAlloc_2755_, 2, v_u_2741_);
lean_ctor_set(v_reuseFailAlloc_2755_, 3, v_semiringInst_2742_);
lean_ctor_set(v_reuseFailAlloc_2755_, 4, v_charInst_x3f_2743_);
lean_ctor_set(v_reuseFailAlloc_2755_, 5, v___x_2752_);
lean_ctor_set(v_reuseFailAlloc_2755_, 6, v_mulFn_x3f_2745_);
lean_ctor_set(v_reuseFailAlloc_2755_, 7, v_powFn_x3f_2746_);
lean_ctor_set(v_reuseFailAlloc_2755_, 8, v_natCastFn_x3f_2747_);
lean_ctor_set(v_reuseFailAlloc_2755_, 9, v_natSMulFn_x3f_2748_);
lean_ctor_set_uint8(v_reuseFailAlloc_2755_, sizeof(void*)*10, v_symbolicChar_2744_);
v___x_2754_ = v_reuseFailAlloc_2755_;
goto v_reusejp_2753_;
}
v_reusejp_2753_:
{
return v___x_2754_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__2(lean_object* v_toPure_2758_, lean_object* v_modifySemiring_2759_, lean_object* v_toBind_2760_, lean_object* v_addFn_2761_){
_start:
{
lean_object* v___f_2762_; lean_object* v___f_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; 
lean_inc_ref(v_addFn_2761_);
v___f_2762_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2762_, 0, v_addFn_2761_);
v___f_2763_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2763_, 0, v_toPure_2758_);
lean_closure_set(v___f_2763_, 1, v_addFn_2761_);
v___x_2764_ = lean_apply_1(v_modifySemiring_2759_, v___f_2762_);
v___x_2765_ = lean_apply_4(v_toBind_2760_, lean_box(0), lean_box(0), v___x_2764_, v___f_2763_);
return v___x_2765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__1(lean_object* v_toPure_2766_, lean_object* v_inst_2767_, lean_object* v_inst_2768_, lean_object* v_inst_2769_, lean_object* v_inst_2770_, lean_object* v_toBind_2771_, lean_object* v___f_2772_, lean_object* v_sr_2773_){
_start:
{
lean_object* v_addFn_x3f_2774_; 
v_addFn_x3f_2774_ = lean_ctor_get(v_sr_2773_, 5);
if (lean_obj_tag(v_addFn_x3f_2774_) == 1)
{
lean_object* v_val_2775_; lean_object* v___x_2776_; 
lean_inc_ref(v_addFn_x3f_2774_);
lean_dec_ref(v_sr_2773_);
lean_dec(v___f_2772_);
lean_dec(v_toBind_2771_);
lean_dec_ref(v_inst_2770_);
lean_dec_ref(v_inst_2769_);
lean_dec_ref(v_inst_2768_);
lean_dec(v_inst_2767_);
v_val_2775_ = lean_ctor_get(v_addFn_x3f_2774_, 0);
lean_inc(v_val_2775_);
lean_dec_ref_known(v_addFn_x3f_2774_, 1);
v___x_2776_ = lean_apply_2(v_toPure_2766_, lean_box(0), v_val_2775_);
return v___x_2776_;
}
else
{
lean_object* v_type_2777_; lean_object* v_u_2778_; lean_object* v_semiringInst_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v_expectedInst_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; 
lean_dec(v_toPure_2766_);
v_type_2777_ = lean_ctor_get(v_sr_2773_, 1);
lean_inc_ref_n(v_type_2777_, 3);
v_u_2778_ = lean_ctor_get(v_sr_2773_, 2);
lean_inc_n(v_u_2778_, 2);
v_semiringInst_2779_ = lean_ctor_get(v_sr_2773_, 3);
lean_inc_ref(v_semiringInst_2779_);
lean_dec_ref(v_sr_2773_);
v___x_2780_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_2781_ = lean_box(0);
v___x_2782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2782_, 0, v_u_2778_);
lean_ctor_set(v___x_2782_, 1, v___x_2781_);
lean_inc_ref(v___x_2782_);
v___x_2783_ = l_Lean_mkConst(v___x_2780_, v___x_2782_);
v___x_2784_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0));
v___x_2785_ = l_Lean_mkConst(v___x_2784_, v___x_2782_);
v___x_2786_ = l_Lean_mkAppB(v___x_2785_, v_type_2777_, v_semiringInst_2779_);
v_expectedInst_2787_ = l_Lean_mkAppB(v___x_2783_, v_type_2777_, v___x_2786_);
v___x_2788_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_2789_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_2790_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2767_, v_inst_2768_, v_inst_2769_, v_inst_2770_, v_type_2777_, v_u_2778_, v___x_2788_, v___x_2789_, v_expectedInst_2787_);
v___x_2791_ = lean_apply_4(v_toBind_2771_, lean_box(0), lean_box(0), v___x_2790_, v___f_2772_);
return v___x_2791_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg(lean_object* v_inst_2792_, lean_object* v_inst_2793_, lean_object* v_inst_2794_, lean_object* v_inst_2795_, lean_object* v_inst_2796_){
_start:
{
lean_object* v_toApplicative_2797_; lean_object* v_toBind_2798_; lean_object* v_getSemiring_2799_; lean_object* v_modifySemiring_2800_; lean_object* v_toPure_2801_; lean_object* v___f_2802_; lean_object* v___f_2803_; lean_object* v___x_2804_; 
v_toApplicative_2797_ = lean_ctor_get(v_inst_2794_, 0);
v_toBind_2798_ = lean_ctor_get(v_inst_2794_, 1);
lean_inc_n(v_toBind_2798_, 3);
v_getSemiring_2799_ = lean_ctor_get(v_inst_2796_, 0);
lean_inc(v_getSemiring_2799_);
v_modifySemiring_2800_ = lean_ctor_get(v_inst_2796_, 1);
lean_inc(v_modifySemiring_2800_);
lean_dec_ref(v_inst_2796_);
v_toPure_2801_ = lean_ctor_get(v_toApplicative_2797_, 1);
lean_inc_n(v_toPure_2801_, 2);
v___f_2802_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2802_, 0, v_toPure_2801_);
lean_closure_set(v___f_2802_, 1, v_modifySemiring_2800_);
lean_closure_set(v___f_2802_, 2, v_toBind_2798_);
v___f_2803_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2803_, 0, v_toPure_2801_);
lean_closure_set(v___f_2803_, 1, v_inst_2792_);
lean_closure_set(v___f_2803_, 2, v_inst_2793_);
lean_closure_set(v___f_2803_, 3, v_inst_2794_);
lean_closure_set(v___f_2803_, 4, v_inst_2795_);
lean_closure_set(v___f_2803_, 5, v_toBind_2798_);
lean_closure_set(v___f_2803_, 6, v___f_2802_);
v___x_2804_ = lean_apply_4(v_toBind_2798_, lean_box(0), lean_box(0), v_getSemiring_2799_, v___f_2803_);
return v___x_2804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27(lean_object* v_m_2805_, lean_object* v_inst_2806_, lean_object* v_inst_2807_, lean_object* v_inst_2808_, lean_object* v_inst_2809_, lean_object* v_inst_2810_){
_start:
{
lean_object* v___x_2811_; 
v___x_2811_ = l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg(v_inst_2806_, v_inst_2807_, v_inst_2808_, v_inst_2809_, v_inst_2810_);
return v___x_2811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__0(lean_object* v_mulFn_2812_, lean_object* v_s_2813_){
_start:
{
lean_object* v_id_2814_; lean_object* v_type_2815_; lean_object* v_u_2816_; lean_object* v_semiringInst_2817_; lean_object* v_charInst_x3f_2818_; uint8_t v_symbolicChar_2819_; lean_object* v_addFn_x3f_2820_; lean_object* v_powFn_x3f_2821_; lean_object* v_natCastFn_x3f_2822_; lean_object* v_natSMulFn_x3f_2823_; lean_object* v___x_2825_; uint8_t v_isShared_2826_; uint8_t v_isSharedCheck_2831_; 
v_id_2814_ = lean_ctor_get(v_s_2813_, 0);
v_type_2815_ = lean_ctor_get(v_s_2813_, 1);
v_u_2816_ = lean_ctor_get(v_s_2813_, 2);
v_semiringInst_2817_ = lean_ctor_get(v_s_2813_, 3);
v_charInst_x3f_2818_ = lean_ctor_get(v_s_2813_, 4);
v_symbolicChar_2819_ = lean_ctor_get_uint8(v_s_2813_, sizeof(void*)*10);
v_addFn_x3f_2820_ = lean_ctor_get(v_s_2813_, 5);
v_powFn_x3f_2821_ = lean_ctor_get(v_s_2813_, 7);
v_natCastFn_x3f_2822_ = lean_ctor_get(v_s_2813_, 8);
v_natSMulFn_x3f_2823_ = lean_ctor_get(v_s_2813_, 9);
v_isSharedCheck_2831_ = !lean_is_exclusive(v_s_2813_);
if (v_isSharedCheck_2831_ == 0)
{
lean_object* v_unused_2832_; 
v_unused_2832_ = lean_ctor_get(v_s_2813_, 6);
lean_dec(v_unused_2832_);
v___x_2825_ = v_s_2813_;
v_isShared_2826_ = v_isSharedCheck_2831_;
goto v_resetjp_2824_;
}
else
{
lean_inc(v_natSMulFn_x3f_2823_);
lean_inc(v_natCastFn_x3f_2822_);
lean_inc(v_powFn_x3f_2821_);
lean_inc(v_addFn_x3f_2820_);
lean_inc(v_charInst_x3f_2818_);
lean_inc(v_semiringInst_2817_);
lean_inc(v_u_2816_);
lean_inc(v_type_2815_);
lean_inc(v_id_2814_);
lean_dec(v_s_2813_);
v___x_2825_ = lean_box(0);
v_isShared_2826_ = v_isSharedCheck_2831_;
goto v_resetjp_2824_;
}
v_resetjp_2824_:
{
lean_object* v___x_2827_; lean_object* v___x_2829_; 
v___x_2827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2827_, 0, v_mulFn_2812_);
if (v_isShared_2826_ == 0)
{
lean_ctor_set(v___x_2825_, 6, v___x_2827_);
v___x_2829_ = v___x_2825_;
goto v_reusejp_2828_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v_id_2814_);
lean_ctor_set(v_reuseFailAlloc_2830_, 1, v_type_2815_);
lean_ctor_set(v_reuseFailAlloc_2830_, 2, v_u_2816_);
lean_ctor_set(v_reuseFailAlloc_2830_, 3, v_semiringInst_2817_);
lean_ctor_set(v_reuseFailAlloc_2830_, 4, v_charInst_x3f_2818_);
lean_ctor_set(v_reuseFailAlloc_2830_, 5, v_addFn_x3f_2820_);
lean_ctor_set(v_reuseFailAlloc_2830_, 6, v___x_2827_);
lean_ctor_set(v_reuseFailAlloc_2830_, 7, v_powFn_x3f_2821_);
lean_ctor_set(v_reuseFailAlloc_2830_, 8, v_natCastFn_x3f_2822_);
lean_ctor_set(v_reuseFailAlloc_2830_, 9, v_natSMulFn_x3f_2823_);
lean_ctor_set_uint8(v_reuseFailAlloc_2830_, sizeof(void*)*10, v_symbolicChar_2819_);
v___x_2829_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2828_;
}
v_reusejp_2828_:
{
return v___x_2829_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__2(lean_object* v_toPure_2833_, lean_object* v_modifySemiring_2834_, lean_object* v_toBind_2835_, lean_object* v_mulFn_2836_){
_start:
{
lean_object* v___f_2837_; lean_object* v___f_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; 
lean_inc_ref(v_mulFn_2836_);
v___f_2837_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2837_, 0, v_mulFn_2836_);
v___f_2838_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2838_, 0, v_toPure_2833_);
lean_closure_set(v___f_2838_, 1, v_mulFn_2836_);
v___x_2839_ = lean_apply_1(v_modifySemiring_2834_, v___f_2837_);
v___x_2840_ = lean_apply_4(v_toBind_2835_, lean_box(0), lean_box(0), v___x_2839_, v___f_2838_);
return v___x_2840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__1(lean_object* v_toPure_2841_, lean_object* v_inst_2842_, lean_object* v_inst_2843_, lean_object* v_inst_2844_, lean_object* v_inst_2845_, lean_object* v_toBind_2846_, lean_object* v___f_2847_, lean_object* v_sr_2848_){
_start:
{
lean_object* v_mulFn_x3f_2849_; 
v_mulFn_x3f_2849_ = lean_ctor_get(v_sr_2848_, 6);
if (lean_obj_tag(v_mulFn_x3f_2849_) == 1)
{
lean_object* v_val_2850_; lean_object* v___x_2851_; 
lean_inc_ref(v_mulFn_x3f_2849_);
lean_dec_ref(v_sr_2848_);
lean_dec(v___f_2847_);
lean_dec(v_toBind_2846_);
lean_dec_ref(v_inst_2845_);
lean_dec_ref(v_inst_2844_);
lean_dec_ref(v_inst_2843_);
lean_dec(v_inst_2842_);
v_val_2850_ = lean_ctor_get(v_mulFn_x3f_2849_, 0);
lean_inc(v_val_2850_);
lean_dec_ref_known(v_mulFn_x3f_2849_, 1);
v___x_2851_ = lean_apply_2(v_toPure_2841_, lean_box(0), v_val_2850_);
return v___x_2851_;
}
else
{
lean_object* v_type_2852_; lean_object* v_u_2853_; lean_object* v_semiringInst_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v_expectedInst_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; 
lean_dec(v_toPure_2841_);
v_type_2852_ = lean_ctor_get(v_sr_2848_, 1);
lean_inc_ref_n(v_type_2852_, 3);
v_u_2853_ = lean_ctor_get(v_sr_2848_, 2);
lean_inc_n(v_u_2853_, 2);
v_semiringInst_2854_ = lean_ctor_get(v_sr_2848_, 3);
lean_inc_ref(v_semiringInst_2854_);
lean_dec_ref(v_sr_2848_);
v___x_2855_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1));
v___x_2856_ = lean_box(0);
v___x_2857_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2857_, 0, v_u_2853_);
lean_ctor_set(v___x_2857_, 1, v___x_2856_);
lean_inc_ref(v___x_2857_);
v___x_2858_ = l_Lean_mkConst(v___x_2855_, v___x_2857_);
v___x_2859_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3));
v___x_2860_ = l_Lean_mkConst(v___x_2859_, v___x_2857_);
v___x_2861_ = l_Lean_mkAppB(v___x_2860_, v_type_2852_, v_semiringInst_2854_);
v_expectedInst_2862_ = l_Lean_mkAppB(v___x_2858_, v_type_2852_, v___x_2861_);
v___x_2863_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5));
v___x_2864_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7));
v___x_2865_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2842_, v_inst_2843_, v_inst_2844_, v_inst_2845_, v_type_2852_, v_u_2853_, v___x_2863_, v___x_2864_, v_expectedInst_2862_);
v___x_2866_ = lean_apply_4(v_toBind_2846_, lean_box(0), lean_box(0), v___x_2865_, v___f_2847_);
return v___x_2866_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg(lean_object* v_inst_2867_, lean_object* v_inst_2868_, lean_object* v_inst_2869_, lean_object* v_inst_2870_, lean_object* v_inst_2871_){
_start:
{
lean_object* v_toApplicative_2872_; lean_object* v_toBind_2873_; lean_object* v_getSemiring_2874_; lean_object* v_modifySemiring_2875_; lean_object* v_toPure_2876_; lean_object* v___f_2877_; lean_object* v___f_2878_; lean_object* v___x_2879_; 
v_toApplicative_2872_ = lean_ctor_get(v_inst_2869_, 0);
v_toBind_2873_ = lean_ctor_get(v_inst_2869_, 1);
lean_inc_n(v_toBind_2873_, 3);
v_getSemiring_2874_ = lean_ctor_get(v_inst_2871_, 0);
lean_inc(v_getSemiring_2874_);
v_modifySemiring_2875_ = lean_ctor_get(v_inst_2871_, 1);
lean_inc(v_modifySemiring_2875_);
lean_dec_ref(v_inst_2871_);
v_toPure_2876_ = lean_ctor_get(v_toApplicative_2872_, 1);
lean_inc_n(v_toPure_2876_, 2);
v___f_2877_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2877_, 0, v_toPure_2876_);
lean_closure_set(v___f_2877_, 1, v_modifySemiring_2875_);
lean_closure_set(v___f_2877_, 2, v_toBind_2873_);
v___f_2878_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2878_, 0, v_toPure_2876_);
lean_closure_set(v___f_2878_, 1, v_inst_2867_);
lean_closure_set(v___f_2878_, 2, v_inst_2868_);
lean_closure_set(v___f_2878_, 3, v_inst_2869_);
lean_closure_set(v___f_2878_, 4, v_inst_2870_);
lean_closure_set(v___f_2878_, 5, v_toBind_2873_);
lean_closure_set(v___f_2878_, 6, v___f_2877_);
v___x_2879_ = lean_apply_4(v_toBind_2873_, lean_box(0), lean_box(0), v_getSemiring_2874_, v___f_2878_);
return v___x_2879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27(lean_object* v_m_2880_, lean_object* v_inst_2881_, lean_object* v_inst_2882_, lean_object* v_inst_2883_, lean_object* v_inst_2884_, lean_object* v_inst_2885_){
_start:
{
lean_object* v___x_2886_; 
v___x_2886_ = l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg(v_inst_2881_, v_inst_2882_, v_inst_2883_, v_inst_2884_, v_inst_2885_);
return v___x_2886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__0(lean_object* v_powFn_2887_, lean_object* v_s_2888_){
_start:
{
lean_object* v_id_2889_; lean_object* v_type_2890_; lean_object* v_u_2891_; lean_object* v_semiringInst_2892_; lean_object* v_charInst_x3f_2893_; uint8_t v_symbolicChar_2894_; lean_object* v_addFn_x3f_2895_; lean_object* v_mulFn_x3f_2896_; lean_object* v_natCastFn_x3f_2897_; lean_object* v_natSMulFn_x3f_2898_; lean_object* v___x_2900_; uint8_t v_isShared_2901_; uint8_t v_isSharedCheck_2906_; 
v_id_2889_ = lean_ctor_get(v_s_2888_, 0);
v_type_2890_ = lean_ctor_get(v_s_2888_, 1);
v_u_2891_ = lean_ctor_get(v_s_2888_, 2);
v_semiringInst_2892_ = lean_ctor_get(v_s_2888_, 3);
v_charInst_x3f_2893_ = lean_ctor_get(v_s_2888_, 4);
v_symbolicChar_2894_ = lean_ctor_get_uint8(v_s_2888_, sizeof(void*)*10);
v_addFn_x3f_2895_ = lean_ctor_get(v_s_2888_, 5);
v_mulFn_x3f_2896_ = lean_ctor_get(v_s_2888_, 6);
v_natCastFn_x3f_2897_ = lean_ctor_get(v_s_2888_, 8);
v_natSMulFn_x3f_2898_ = lean_ctor_get(v_s_2888_, 9);
v_isSharedCheck_2906_ = !lean_is_exclusive(v_s_2888_);
if (v_isSharedCheck_2906_ == 0)
{
lean_object* v_unused_2907_; 
v_unused_2907_ = lean_ctor_get(v_s_2888_, 7);
lean_dec(v_unused_2907_);
v___x_2900_ = v_s_2888_;
v_isShared_2901_ = v_isSharedCheck_2906_;
goto v_resetjp_2899_;
}
else
{
lean_inc(v_natSMulFn_x3f_2898_);
lean_inc(v_natCastFn_x3f_2897_);
lean_inc(v_mulFn_x3f_2896_);
lean_inc(v_addFn_x3f_2895_);
lean_inc(v_charInst_x3f_2893_);
lean_inc(v_semiringInst_2892_);
lean_inc(v_u_2891_);
lean_inc(v_type_2890_);
lean_inc(v_id_2889_);
lean_dec(v_s_2888_);
v___x_2900_ = lean_box(0);
v_isShared_2901_ = v_isSharedCheck_2906_;
goto v_resetjp_2899_;
}
v_resetjp_2899_:
{
lean_object* v___x_2902_; lean_object* v___x_2904_; 
v___x_2902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2902_, 0, v_powFn_2887_);
if (v_isShared_2901_ == 0)
{
lean_ctor_set(v___x_2900_, 7, v___x_2902_);
v___x_2904_ = v___x_2900_;
goto v_reusejp_2903_;
}
else
{
lean_object* v_reuseFailAlloc_2905_; 
v_reuseFailAlloc_2905_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2905_, 0, v_id_2889_);
lean_ctor_set(v_reuseFailAlloc_2905_, 1, v_type_2890_);
lean_ctor_set(v_reuseFailAlloc_2905_, 2, v_u_2891_);
lean_ctor_set(v_reuseFailAlloc_2905_, 3, v_semiringInst_2892_);
lean_ctor_set(v_reuseFailAlloc_2905_, 4, v_charInst_x3f_2893_);
lean_ctor_set(v_reuseFailAlloc_2905_, 5, v_addFn_x3f_2895_);
lean_ctor_set(v_reuseFailAlloc_2905_, 6, v_mulFn_x3f_2896_);
lean_ctor_set(v_reuseFailAlloc_2905_, 7, v___x_2902_);
lean_ctor_set(v_reuseFailAlloc_2905_, 8, v_natCastFn_x3f_2897_);
lean_ctor_set(v_reuseFailAlloc_2905_, 9, v_natSMulFn_x3f_2898_);
lean_ctor_set_uint8(v_reuseFailAlloc_2905_, sizeof(void*)*10, v_symbolicChar_2894_);
v___x_2904_ = v_reuseFailAlloc_2905_;
goto v_reusejp_2903_;
}
v_reusejp_2903_:
{
return v___x_2904_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__2(lean_object* v_toPure_2908_, lean_object* v_modifySemiring_2909_, lean_object* v_toBind_2910_, lean_object* v_powFn_2911_){
_start:
{
lean_object* v___f_2912_; lean_object* v___f_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; 
lean_inc_ref(v_powFn_2911_);
v___f_2912_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2912_, 0, v_powFn_2911_);
v___f_2913_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2913_, 0, v_toPure_2908_);
lean_closure_set(v___f_2913_, 1, v_powFn_2911_);
v___x_2914_ = lean_apply_1(v_modifySemiring_2909_, v___f_2912_);
v___x_2915_ = lean_apply_4(v_toBind_2910_, lean_box(0), lean_box(0), v___x_2914_, v___f_2913_);
return v___x_2915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__1(lean_object* v_toPure_2916_, lean_object* v_inst_2917_, lean_object* v_inst_2918_, lean_object* v_inst_2919_, lean_object* v_inst_2920_, lean_object* v_toBind_2921_, lean_object* v___f_2922_, lean_object* v_sr_2923_){
_start:
{
lean_object* v_powFn_x3f_2924_; 
v_powFn_x3f_2924_ = lean_ctor_get(v_sr_2923_, 7);
if (lean_obj_tag(v_powFn_x3f_2924_) == 1)
{
lean_object* v_val_2925_; lean_object* v___x_2926_; 
lean_inc_ref(v_powFn_x3f_2924_);
lean_dec_ref(v_sr_2923_);
lean_dec(v___f_2922_);
lean_dec(v_toBind_2921_);
lean_dec_ref(v_inst_2920_);
lean_dec_ref(v_inst_2919_);
lean_dec_ref(v_inst_2918_);
lean_dec(v_inst_2917_);
v_val_2925_ = lean_ctor_get(v_powFn_x3f_2924_, 0);
lean_inc(v_val_2925_);
lean_dec_ref_known(v_powFn_x3f_2924_, 1);
v___x_2926_ = lean_apply_2(v_toPure_2916_, lean_box(0), v_val_2925_);
return v___x_2926_;
}
else
{
lean_object* v_type_2927_; lean_object* v_u_2928_; lean_object* v_semiringInst_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; 
lean_dec(v_toPure_2916_);
v_type_2927_ = lean_ctor_get(v_sr_2923_, 1);
lean_inc_ref(v_type_2927_);
v_u_2928_ = lean_ctor_get(v_sr_2923_, 2);
lean_inc(v_u_2928_);
v_semiringInst_2929_ = lean_ctor_get(v_sr_2923_, 3);
lean_inc_ref(v_semiringInst_2929_);
lean_dec_ref(v_sr_2923_);
v___x_2930_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_2917_, v_inst_2918_, v_inst_2919_, v_inst_2920_, v_u_2928_, v_type_2927_, v_semiringInst_2929_);
v___x_2931_ = lean_apply_4(v_toBind_2921_, lean_box(0), lean_box(0), v___x_2930_, v___f_2922_);
return v___x_2931_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg(lean_object* v_inst_2932_, lean_object* v_inst_2933_, lean_object* v_inst_2934_, lean_object* v_inst_2935_, lean_object* v_inst_2936_){
_start:
{
lean_object* v_toApplicative_2937_; lean_object* v_toBind_2938_; lean_object* v_getSemiring_2939_; lean_object* v_modifySemiring_2940_; lean_object* v_toPure_2941_; lean_object* v___f_2942_; lean_object* v___f_2943_; lean_object* v___x_2944_; 
v_toApplicative_2937_ = lean_ctor_get(v_inst_2934_, 0);
v_toBind_2938_ = lean_ctor_get(v_inst_2934_, 1);
lean_inc_n(v_toBind_2938_, 3);
v_getSemiring_2939_ = lean_ctor_get(v_inst_2936_, 0);
lean_inc(v_getSemiring_2939_);
v_modifySemiring_2940_ = lean_ctor_get(v_inst_2936_, 1);
lean_inc(v_modifySemiring_2940_);
lean_dec_ref(v_inst_2936_);
v_toPure_2941_ = lean_ctor_get(v_toApplicative_2937_, 1);
lean_inc_n(v_toPure_2941_, 2);
v___f_2942_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2942_, 0, v_toPure_2941_);
lean_closure_set(v___f_2942_, 1, v_modifySemiring_2940_);
lean_closure_set(v___f_2942_, 2, v_toBind_2938_);
v___f_2943_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2943_, 0, v_toPure_2941_);
lean_closure_set(v___f_2943_, 1, v_inst_2932_);
lean_closure_set(v___f_2943_, 2, v_inst_2933_);
lean_closure_set(v___f_2943_, 3, v_inst_2934_);
lean_closure_set(v___f_2943_, 4, v_inst_2935_);
lean_closure_set(v___f_2943_, 5, v_toBind_2938_);
lean_closure_set(v___f_2943_, 6, v___f_2942_);
v___x_2944_ = lean_apply_4(v_toBind_2938_, lean_box(0), lean_box(0), v_getSemiring_2939_, v___f_2943_);
return v___x_2944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27(lean_object* v_m_2945_, lean_object* v_inst_2946_, lean_object* v_inst_2947_, lean_object* v_inst_2948_, lean_object* v_inst_2949_, lean_object* v_inst_2950_){
_start:
{
lean_object* v___x_2951_; 
v___x_2951_ = l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg(v_inst_2946_, v_inst_2947_, v_inst_2948_, v_inst_2949_, v_inst_2950_);
return v___x_2951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__0(lean_object* v_natCastFn_2952_, lean_object* v_s_2953_){
_start:
{
lean_object* v_id_2954_; lean_object* v_type_2955_; lean_object* v_u_2956_; lean_object* v_semiringInst_2957_; lean_object* v_charInst_x3f_2958_; uint8_t v_symbolicChar_2959_; lean_object* v_addFn_x3f_2960_; lean_object* v_mulFn_x3f_2961_; lean_object* v_powFn_x3f_2962_; lean_object* v_natSMulFn_x3f_2963_; lean_object* v___x_2965_; uint8_t v_isShared_2966_; uint8_t v_isSharedCheck_2971_; 
v_id_2954_ = lean_ctor_get(v_s_2953_, 0);
v_type_2955_ = lean_ctor_get(v_s_2953_, 1);
v_u_2956_ = lean_ctor_get(v_s_2953_, 2);
v_semiringInst_2957_ = lean_ctor_get(v_s_2953_, 3);
v_charInst_x3f_2958_ = lean_ctor_get(v_s_2953_, 4);
v_symbolicChar_2959_ = lean_ctor_get_uint8(v_s_2953_, sizeof(void*)*10);
v_addFn_x3f_2960_ = lean_ctor_get(v_s_2953_, 5);
v_mulFn_x3f_2961_ = lean_ctor_get(v_s_2953_, 6);
v_powFn_x3f_2962_ = lean_ctor_get(v_s_2953_, 7);
v_natSMulFn_x3f_2963_ = lean_ctor_get(v_s_2953_, 9);
v_isSharedCheck_2971_ = !lean_is_exclusive(v_s_2953_);
if (v_isSharedCheck_2971_ == 0)
{
lean_object* v_unused_2972_; 
v_unused_2972_ = lean_ctor_get(v_s_2953_, 8);
lean_dec(v_unused_2972_);
v___x_2965_ = v_s_2953_;
v_isShared_2966_ = v_isSharedCheck_2971_;
goto v_resetjp_2964_;
}
else
{
lean_inc(v_natSMulFn_x3f_2963_);
lean_inc(v_powFn_x3f_2962_);
lean_inc(v_mulFn_x3f_2961_);
lean_inc(v_addFn_x3f_2960_);
lean_inc(v_charInst_x3f_2958_);
lean_inc(v_semiringInst_2957_);
lean_inc(v_u_2956_);
lean_inc(v_type_2955_);
lean_inc(v_id_2954_);
lean_dec(v_s_2953_);
v___x_2965_ = lean_box(0);
v_isShared_2966_ = v_isSharedCheck_2971_;
goto v_resetjp_2964_;
}
v_resetjp_2964_:
{
lean_object* v___x_2967_; lean_object* v___x_2969_; 
v___x_2967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2967_, 0, v_natCastFn_2952_);
if (v_isShared_2966_ == 0)
{
lean_ctor_set(v___x_2965_, 8, v___x_2967_);
v___x_2969_ = v___x_2965_;
goto v_reusejp_2968_;
}
else
{
lean_object* v_reuseFailAlloc_2970_; 
v_reuseFailAlloc_2970_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2970_, 0, v_id_2954_);
lean_ctor_set(v_reuseFailAlloc_2970_, 1, v_type_2955_);
lean_ctor_set(v_reuseFailAlloc_2970_, 2, v_u_2956_);
lean_ctor_set(v_reuseFailAlloc_2970_, 3, v_semiringInst_2957_);
lean_ctor_set(v_reuseFailAlloc_2970_, 4, v_charInst_x3f_2958_);
lean_ctor_set(v_reuseFailAlloc_2970_, 5, v_addFn_x3f_2960_);
lean_ctor_set(v_reuseFailAlloc_2970_, 6, v_mulFn_x3f_2961_);
lean_ctor_set(v_reuseFailAlloc_2970_, 7, v_powFn_x3f_2962_);
lean_ctor_set(v_reuseFailAlloc_2970_, 8, v___x_2967_);
lean_ctor_set(v_reuseFailAlloc_2970_, 9, v_natSMulFn_x3f_2963_);
lean_ctor_set_uint8(v_reuseFailAlloc_2970_, sizeof(void*)*10, v_symbolicChar_2959_);
v___x_2969_ = v_reuseFailAlloc_2970_;
goto v_reusejp_2968_;
}
v_reusejp_2968_:
{
return v___x_2969_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__2(lean_object* v_toPure_2973_, lean_object* v_modifySemiring_2974_, lean_object* v_toBind_2975_, lean_object* v_natCastFn_2976_){
_start:
{
lean_object* v___f_2977_; lean_object* v___f_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; 
lean_inc_ref(v_natCastFn_2976_);
v___f_2977_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2977_, 0, v_natCastFn_2976_);
v___f_2978_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2978_, 0, v_toPure_2973_);
lean_closure_set(v___f_2978_, 1, v_natCastFn_2976_);
v___x_2979_ = lean_apply_1(v_modifySemiring_2974_, v___f_2977_);
v___x_2980_ = lean_apply_4(v_toBind_2975_, lean_box(0), lean_box(0), v___x_2979_, v___f_2978_);
return v___x_2980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__1(lean_object* v_toPure_2981_, lean_object* v_inst_2982_, lean_object* v_inst_2983_, lean_object* v_inst_2984_, lean_object* v_toBind_2985_, lean_object* v___f_2986_, lean_object* v_sr_2987_){
_start:
{
lean_object* v_natCastFn_x3f_2988_; 
v_natCastFn_x3f_2988_ = lean_ctor_get(v_sr_2987_, 8);
if (lean_obj_tag(v_natCastFn_x3f_2988_) == 1)
{
lean_object* v_val_2989_; lean_object* v___x_2990_; 
lean_inc_ref(v_natCastFn_x3f_2988_);
lean_dec_ref(v_sr_2987_);
lean_dec(v___f_2986_);
lean_dec(v_toBind_2985_);
lean_dec_ref(v_inst_2984_);
lean_dec_ref(v_inst_2983_);
lean_dec(v_inst_2982_);
v_val_2989_ = lean_ctor_get(v_natCastFn_x3f_2988_, 0);
lean_inc(v_val_2989_);
lean_dec_ref_known(v_natCastFn_x3f_2988_, 1);
v___x_2990_ = lean_apply_2(v_toPure_2981_, lean_box(0), v_val_2989_);
return v___x_2990_;
}
else
{
lean_object* v_type_2991_; lean_object* v_u_2992_; lean_object* v_semiringInst_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; 
lean_dec(v_toPure_2981_);
v_type_2991_ = lean_ctor_get(v_sr_2987_, 1);
lean_inc_ref(v_type_2991_);
v_u_2992_ = lean_ctor_get(v_sr_2987_, 2);
lean_inc(v_u_2992_);
v_semiringInst_2993_ = lean_ctor_get(v_sr_2987_, 3);
lean_inc_ref(v_semiringInst_2993_);
lean_dec_ref(v_sr_2987_);
v___x_2994_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_2982_, v_inst_2983_, v_inst_2984_, v_u_2992_, v_type_2991_, v_semiringInst_2993_);
v___x_2995_ = lean_apply_4(v_toBind_2985_, lean_box(0), lean_box(0), v___x_2994_, v___f_2986_);
return v___x_2995_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg(lean_object* v_inst_2996_, lean_object* v_inst_2997_, lean_object* v_inst_2998_, lean_object* v_inst_2999_){
_start:
{
lean_object* v_toApplicative_3000_; lean_object* v_toBind_3001_; lean_object* v_getSemiring_3002_; lean_object* v_modifySemiring_3003_; lean_object* v_toPure_3004_; lean_object* v___f_3005_; lean_object* v___f_3006_; lean_object* v___x_3007_; 
v_toApplicative_3000_ = lean_ctor_get(v_inst_2997_, 0);
v_toBind_3001_ = lean_ctor_get(v_inst_2997_, 1);
lean_inc_n(v_toBind_3001_, 3);
v_getSemiring_3002_ = lean_ctor_get(v_inst_2999_, 0);
lean_inc(v_getSemiring_3002_);
v_modifySemiring_3003_ = lean_ctor_get(v_inst_2999_, 1);
lean_inc(v_modifySemiring_3003_);
lean_dec_ref(v_inst_2999_);
v_toPure_3004_ = lean_ctor_get(v_toApplicative_3000_, 1);
lean_inc_n(v_toPure_3004_, 2);
v___f_3005_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3005_, 0, v_toPure_3004_);
lean_closure_set(v___f_3005_, 1, v_modifySemiring_3003_);
lean_closure_set(v___f_3005_, 2, v_toBind_3001_);
v___f_3006_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3006_, 0, v_toPure_3004_);
lean_closure_set(v___f_3006_, 1, v_inst_2996_);
lean_closure_set(v___f_3006_, 2, v_inst_2997_);
lean_closure_set(v___f_3006_, 3, v_inst_2998_);
lean_closure_set(v___f_3006_, 4, v_toBind_3001_);
lean_closure_set(v___f_3006_, 5, v___f_3005_);
v___x_3007_ = lean_apply_4(v_toBind_3001_, lean_box(0), lean_box(0), v_getSemiring_3002_, v___f_3006_);
return v___x_3007_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27(lean_object* v_m_3008_, lean_object* v_inst_3009_, lean_object* v_inst_3010_, lean_object* v_inst_3011_, lean_object* v_inst_3012_){
_start:
{
lean_object* v___x_3013_; 
v___x_3013_ = l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg(v_inst_3009_, v_inst_3010_, v_inst_3011_, v_inst_3012_);
return v___x_3013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__0(lean_object* v_toQFn_3014_, lean_object* v_s_3015_){
_start:
{
lean_object* v_toSemiring_3016_; lean_object* v_ringId_3017_; lean_object* v_commSemiringInst_3018_; lean_object* v_addRightCancelInst_x3f_3019_; lean_object* v___x_3021_; uint8_t v_isShared_3022_; uint8_t v_isSharedCheck_3027_; 
v_toSemiring_3016_ = lean_ctor_get(v_s_3015_, 0);
v_ringId_3017_ = lean_ctor_get(v_s_3015_, 1);
v_commSemiringInst_3018_ = lean_ctor_get(v_s_3015_, 2);
v_addRightCancelInst_x3f_3019_ = lean_ctor_get(v_s_3015_, 3);
v_isSharedCheck_3027_ = !lean_is_exclusive(v_s_3015_);
if (v_isSharedCheck_3027_ == 0)
{
lean_object* v_unused_3028_; 
v_unused_3028_ = lean_ctor_get(v_s_3015_, 4);
lean_dec(v_unused_3028_);
v___x_3021_ = v_s_3015_;
v_isShared_3022_ = v_isSharedCheck_3027_;
goto v_resetjp_3020_;
}
else
{
lean_inc(v_addRightCancelInst_x3f_3019_);
lean_inc(v_commSemiringInst_3018_);
lean_inc(v_ringId_3017_);
lean_inc(v_toSemiring_3016_);
lean_dec(v_s_3015_);
v___x_3021_ = lean_box(0);
v_isShared_3022_ = v_isSharedCheck_3027_;
goto v_resetjp_3020_;
}
v_resetjp_3020_:
{
lean_object* v___x_3023_; lean_object* v___x_3025_; 
v___x_3023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3023_, 0, v_toQFn_3014_);
if (v_isShared_3022_ == 0)
{
lean_ctor_set(v___x_3021_, 4, v___x_3023_);
v___x_3025_ = v___x_3021_;
goto v_reusejp_3024_;
}
else
{
lean_object* v_reuseFailAlloc_3026_; 
v_reuseFailAlloc_3026_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3026_, 0, v_toSemiring_3016_);
lean_ctor_set(v_reuseFailAlloc_3026_, 1, v_ringId_3017_);
lean_ctor_set(v_reuseFailAlloc_3026_, 2, v_commSemiringInst_3018_);
lean_ctor_set(v_reuseFailAlloc_3026_, 3, v_addRightCancelInst_x3f_3019_);
lean_ctor_set(v_reuseFailAlloc_3026_, 4, v___x_3023_);
v___x_3025_ = v_reuseFailAlloc_3026_;
goto v_reusejp_3024_;
}
v_reusejp_3024_:
{
return v___x_3025_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__1(lean_object* v_toPure_3029_, lean_object* v_toQFn_3030_, lean_object* v_____r_3031_){
_start:
{
lean_object* v___x_3032_; 
v___x_3032_ = lean_apply_2(v_toPure_3029_, lean_box(0), v_toQFn_3030_);
return v___x_3032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__2(lean_object* v_toPure_3033_, lean_object* v_modifyCommSemiring_3034_, lean_object* v_toBind_3035_, lean_object* v_toQFn_3036_){
_start:
{
lean_object* v___f_3037_; lean_object* v___f_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; 
lean_inc_ref(v_toQFn_3036_);
v___f_3037_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3037_, 0, v_toQFn_3036_);
v___f_3038_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3038_, 0, v_toPure_3033_);
lean_closure_set(v___f_3038_, 1, v_toQFn_3036_);
v___x_3039_ = lean_apply_1(v_modifyCommSemiring_3034_, v___f_3037_);
v___x_3040_ = lean_apply_4(v_toBind_3035_, lean_box(0), lean_box(0), v___x_3039_, v___f_3038_);
return v___x_3040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3(lean_object* v_toPure_3049_, lean_object* v_inst_3050_, lean_object* v_toBind_3051_, lean_object* v___f_3052_, lean_object* v_s_3053_){
_start:
{
lean_object* v_toQFn_x3f_3054_; 
v_toQFn_x3f_3054_ = lean_ctor_get(v_s_3053_, 4);
if (lean_obj_tag(v_toQFn_x3f_3054_) == 1)
{
lean_object* v_val_3055_; lean_object* v___x_3056_; 
lean_inc_ref(v_toQFn_x3f_3054_);
lean_dec_ref(v_s_3053_);
lean_dec(v___f_3052_);
lean_dec(v_toBind_3051_);
lean_dec_ref(v_inst_3050_);
v_val_3055_ = lean_ctor_get(v_toQFn_x3f_3054_, 0);
lean_inc(v_val_3055_);
lean_dec_ref_known(v_toQFn_x3f_3054_, 1);
v___x_3056_ = lean_apply_2(v_toPure_3049_, lean_box(0), v_val_3055_);
return v___x_3056_;
}
else
{
lean_object* v_toSemiring_3057_; lean_object* v_canonExpr_3058_; lean_object* v___x_3060_; uint8_t v_isShared_3061_; uint8_t v_isSharedCheck_3074_; 
lean_dec(v_toPure_3049_);
v_toSemiring_3057_ = lean_ctor_get(v_s_3053_, 0);
lean_inc_ref(v_toSemiring_3057_);
lean_dec_ref(v_s_3053_);
v_canonExpr_3058_ = lean_ctor_get(v_inst_3050_, 0);
v_isSharedCheck_3074_ = !lean_is_exclusive(v_inst_3050_);
if (v_isSharedCheck_3074_ == 0)
{
lean_object* v_unused_3075_; 
v_unused_3075_ = lean_ctor_get(v_inst_3050_, 1);
lean_dec(v_unused_3075_);
v___x_3060_ = v_inst_3050_;
v_isShared_3061_ = v_isSharedCheck_3074_;
goto v_resetjp_3059_;
}
else
{
lean_inc(v_canonExpr_3058_);
lean_dec(v_inst_3050_);
v___x_3060_ = lean_box(0);
v_isShared_3061_ = v_isSharedCheck_3074_;
goto v_resetjp_3059_;
}
v_resetjp_3059_:
{
lean_object* v_type_3062_; lean_object* v_u_3063_; lean_object* v_semiringInst_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3068_; 
v_type_3062_ = lean_ctor_get(v_toSemiring_3057_, 1);
lean_inc_ref(v_type_3062_);
v_u_3063_ = lean_ctor_get(v_toSemiring_3057_, 2);
lean_inc(v_u_3063_);
v_semiringInst_3064_ = lean_ctor_get(v_toSemiring_3057_, 3);
lean_inc_ref(v_semiringInst_3064_);
lean_dec_ref(v_toSemiring_3057_);
v___x_3065_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2));
v___x_3066_ = lean_box(0);
if (v_isShared_3061_ == 0)
{
lean_ctor_set_tag(v___x_3060_, 1);
lean_ctor_set(v___x_3060_, 1, v___x_3066_);
lean_ctor_set(v___x_3060_, 0, v_u_3063_);
v___x_3068_ = v___x_3060_;
goto v_reusejp_3067_;
}
else
{
lean_object* v_reuseFailAlloc_3073_; 
v_reuseFailAlloc_3073_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3073_, 0, v_u_3063_);
lean_ctor_set(v_reuseFailAlloc_3073_, 1, v___x_3066_);
v___x_3068_ = v_reuseFailAlloc_3073_;
goto v_reusejp_3067_;
}
v_reusejp_3067_:
{
lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3072_; 
v___x_3069_ = l_Lean_mkConst(v___x_3065_, v___x_3068_);
v___x_3070_ = l_Lean_mkAppB(v___x_3069_, v_type_3062_, v_semiringInst_3064_);
v___x_3071_ = lean_apply_1(v_canonExpr_3058_, v___x_3070_);
v___x_3072_ = lean_apply_4(v_toBind_3051_, lean_box(0), lean_box(0), v___x_3071_, v___f_3052_);
return v___x_3072_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg(lean_object* v_inst_3076_, lean_object* v_inst_3077_, lean_object* v_inst_3078_){
_start:
{
lean_object* v_toApplicative_3079_; lean_object* v_toBind_3080_; lean_object* v_getCommSemiring_3081_; lean_object* v_modifyCommSemiring_3082_; lean_object* v_toPure_3083_; lean_object* v___f_3084_; lean_object* v___f_3085_; lean_object* v___x_3086_; 
v_toApplicative_3079_ = lean_ctor_get(v_inst_3076_, 0);
lean_inc_ref(v_toApplicative_3079_);
v_toBind_3080_ = lean_ctor_get(v_inst_3076_, 1);
lean_inc_n(v_toBind_3080_, 3);
lean_dec_ref(v_inst_3076_);
v_getCommSemiring_3081_ = lean_ctor_get(v_inst_3078_, 0);
lean_inc(v_getCommSemiring_3081_);
v_modifyCommSemiring_3082_ = lean_ctor_get(v_inst_3078_, 1);
lean_inc(v_modifyCommSemiring_3082_);
lean_dec_ref(v_inst_3078_);
v_toPure_3083_ = lean_ctor_get(v_toApplicative_3079_, 1);
lean_inc_n(v_toPure_3083_, 2);
lean_dec_ref(v_toApplicative_3079_);
v___f_3084_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3084_, 0, v_toPure_3083_);
lean_closure_set(v___f_3084_, 1, v_modifyCommSemiring_3082_);
lean_closure_set(v___f_3084_, 2, v_toBind_3080_);
v___f_3085_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_3085_, 0, v_toPure_3083_);
lean_closure_set(v___f_3085_, 1, v_inst_3077_);
lean_closure_set(v___f_3085_, 2, v_toBind_3080_);
lean_closure_set(v___f_3085_, 3, v___f_3084_);
v___x_3086_ = lean_apply_4(v_toBind_3080_, lean_box(0), lean_box(0), v_getCommSemiring_3081_, v___f_3085_);
return v___x_3086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn(lean_object* v_m_3087_, lean_object* v_inst_3088_, lean_object* v_inst_3089_, lean_object* v_inst_3090_){
_start:
{
lean_object* v___x_3091_; 
v___x_3091_ = l_Lean_Meta_Sym_Arith_getToQFn___redArg(v_inst_3088_, v_inst_3089_, v_inst_3090_);
return v___x_3091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__0(lean_object* v_addRightCancelInst_x3f_3092_, lean_object* v_s_3093_){
_start:
{
lean_object* v_toSemiring_3094_; lean_object* v_ringId_3095_; lean_object* v_commSemiringInst_3096_; lean_object* v_toQFn_x3f_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3105_; 
v_toSemiring_3094_ = lean_ctor_get(v_s_3093_, 0);
v_ringId_3095_ = lean_ctor_get(v_s_3093_, 1);
v_commSemiringInst_3096_ = lean_ctor_get(v_s_3093_, 2);
v_toQFn_x3f_3097_ = lean_ctor_get(v_s_3093_, 4);
v_isSharedCheck_3105_ = !lean_is_exclusive(v_s_3093_);
if (v_isSharedCheck_3105_ == 0)
{
lean_object* v_unused_3106_; 
v_unused_3106_ = lean_ctor_get(v_s_3093_, 3);
lean_dec(v_unused_3106_);
v___x_3099_ = v_s_3093_;
v_isShared_3100_ = v_isSharedCheck_3105_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_toQFn_x3f_3097_);
lean_inc(v_commSemiringInst_3096_);
lean_inc(v_ringId_3095_);
lean_inc(v_toSemiring_3094_);
lean_dec(v_s_3093_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3105_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
lean_object* v___x_3101_; lean_object* v___x_3103_; 
v___x_3101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3101_, 0, v_addRightCancelInst_x3f_3092_);
if (v_isShared_3100_ == 0)
{
lean_ctor_set(v___x_3099_, 3, v___x_3101_);
v___x_3103_ = v___x_3099_;
goto v_reusejp_3102_;
}
else
{
lean_object* v_reuseFailAlloc_3104_; 
v_reuseFailAlloc_3104_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3104_, 0, v_toSemiring_3094_);
lean_ctor_set(v_reuseFailAlloc_3104_, 1, v_ringId_3095_);
lean_ctor_set(v_reuseFailAlloc_3104_, 2, v_commSemiringInst_3096_);
lean_ctor_set(v_reuseFailAlloc_3104_, 3, v___x_3101_);
lean_ctor_set(v_reuseFailAlloc_3104_, 4, v_toQFn_x3f_3097_);
v___x_3103_ = v_reuseFailAlloc_3104_;
goto v_reusejp_3102_;
}
v_reusejp_3102_:
{
return v___x_3103_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__1(lean_object* v_toPure_3107_, lean_object* v_addRightCancelInst_x3f_3108_, lean_object* v_____r_3109_){
_start:
{
lean_object* v___x_3110_; 
v___x_3110_ = lean_apply_2(v_toPure_3107_, lean_box(0), v_addRightCancelInst_x3f_3108_);
return v___x_3110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__2(lean_object* v_toPure_3111_, lean_object* v_modifyCommSemiring_3112_, lean_object* v_toBind_3113_, lean_object* v_addRightCancelInst_x3f_3114_){
_start:
{
lean_object* v___f_3115_; lean_object* v___f_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; 
lean_inc(v_addRightCancelInst_x3f_3114_);
v___f_3115_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3115_, 0, v_addRightCancelInst_x3f_3114_);
v___f_3116_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3116_, 0, v_toPure_3111_);
lean_closure_set(v___f_3116_, 1, v_addRightCancelInst_x3f_3114_);
v___x_3117_ = lean_apply_1(v_modifyCommSemiring_3112_, v___f_3115_);
v___x_3118_ = lean_apply_4(v_toBind_3113_, lean_box(0), lean_box(0), v___x_3117_, v___f_3116_);
return v___x_3118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__3(lean_object* v___f_3119_, lean_object* v_addRightCancelInst_x3f_3120_){
_start:
{
lean_object* v___x_3121_; 
v___x_3121_ = lean_apply_1(v___f_3119_, v_addRightCancelInst_x3f_3120_);
return v___x_3121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5(lean_object* v___x_3127_, lean_object* v_type_3128_, lean_object* v_synthInstance_x3f_3129_, lean_object* v_toBind_3130_, lean_object* v___f_3131_, lean_object* v_toPure_3132_, lean_object* v___f_3133_, lean_object* v_____x_3134_){
_start:
{
if (lean_obj_tag(v_____x_3134_) == 1)
{
lean_object* v_val_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; 
lean_dec(v___f_3133_);
lean_dec(v_toPure_3132_);
v_val_3135_ = lean_ctor_get(v_____x_3134_, 0);
lean_inc(v_val_3135_);
lean_dec_ref_known(v_____x_3134_, 1);
v___x_3136_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1));
v___x_3137_ = l_Lean_mkConst(v___x_3136_, v___x_3127_);
v___x_3138_ = l_Lean_mkAppB(v___x_3137_, v_type_3128_, v_val_3135_);
v___x_3139_ = lean_apply_1(v_synthInstance_x3f_3129_, v___x_3138_);
v___x_3140_ = lean_apply_4(v_toBind_3130_, lean_box(0), lean_box(0), v___x_3139_, v___f_3131_);
return v___x_3140_;
}
else
{
lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; 
lean_dec(v_____x_3134_);
lean_dec(v___f_3131_);
lean_dec(v_synthInstance_x3f_3129_);
lean_dec_ref(v_type_3128_);
lean_dec(v___x_3127_);
v___x_3141_ = lean_box(0);
v___x_3142_ = lean_apply_2(v_toPure_3132_, lean_box(0), v___x_3141_);
v___x_3143_ = lean_apply_4(v_toBind_3130_, lean_box(0), lean_box(0), v___x_3142_, v___f_3133_);
return v___x_3143_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4(lean_object* v_toPure_3147_, lean_object* v_inst_3148_, lean_object* v_toBind_3149_, lean_object* v___f_3150_, lean_object* v___f_3151_, lean_object* v_s_3152_){
_start:
{
lean_object* v_addRightCancelInst_x3f_3153_; 
v_addRightCancelInst_x3f_3153_ = lean_ctor_get(v_s_3152_, 3);
if (lean_obj_tag(v_addRightCancelInst_x3f_3153_) == 1)
{
lean_object* v_val_3154_; lean_object* v___x_3155_; 
lean_inc_ref(v_addRightCancelInst_x3f_3153_);
lean_dec_ref(v_s_3152_);
lean_dec(v___f_3151_);
lean_dec(v___f_3150_);
lean_dec(v_toBind_3149_);
lean_dec_ref(v_inst_3148_);
v_val_3154_ = lean_ctor_get(v_addRightCancelInst_x3f_3153_, 0);
lean_inc(v_val_3154_);
lean_dec_ref_known(v_addRightCancelInst_x3f_3153_, 1);
v___x_3155_ = lean_apply_2(v_toPure_3147_, lean_box(0), v_val_3154_);
return v___x_3155_;
}
else
{
lean_object* v_toSemiring_3156_; lean_object* v_synthInstance_x3f_3157_; lean_object* v___x_3159_; uint8_t v_isShared_3160_; uint8_t v_isSharedCheck_3173_; 
v_toSemiring_3156_ = lean_ctor_get(v_s_3152_, 0);
lean_inc_ref(v_toSemiring_3156_);
lean_dec_ref(v_s_3152_);
v_synthInstance_x3f_3157_ = lean_ctor_get(v_inst_3148_, 1);
v_isSharedCheck_3173_ = !lean_is_exclusive(v_inst_3148_);
if (v_isSharedCheck_3173_ == 0)
{
lean_object* v_unused_3174_; 
v_unused_3174_ = lean_ctor_get(v_inst_3148_, 0);
lean_dec(v_unused_3174_);
v___x_3159_ = v_inst_3148_;
v_isShared_3160_ = v_isSharedCheck_3173_;
goto v_resetjp_3158_;
}
else
{
lean_inc(v_synthInstance_x3f_3157_);
lean_dec(v_inst_3148_);
v___x_3159_ = lean_box(0);
v_isShared_3160_ = v_isSharedCheck_3173_;
goto v_resetjp_3158_;
}
v_resetjp_3158_:
{
lean_object* v_type_3161_; lean_object* v_u_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3166_; 
v_type_3161_ = lean_ctor_get(v_toSemiring_3156_, 1);
lean_inc_ref(v_type_3161_);
v_u_3162_ = lean_ctor_get(v_toSemiring_3156_, 2);
lean_inc(v_u_3162_);
lean_dec_ref(v_toSemiring_3156_);
v___x_3163_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__1));
v___x_3164_ = lean_box(0);
if (v_isShared_3160_ == 0)
{
lean_ctor_set_tag(v___x_3159_, 1);
lean_ctor_set(v___x_3159_, 1, v___x_3164_);
lean_ctor_set(v___x_3159_, 0, v_u_3162_);
v___x_3166_ = v___x_3159_;
goto v_reusejp_3165_;
}
else
{
lean_object* v_reuseFailAlloc_3172_; 
v_reuseFailAlloc_3172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3172_, 0, v_u_3162_);
lean_ctor_set(v_reuseFailAlloc_3172_, 1, v___x_3164_);
v___x_3166_ = v_reuseFailAlloc_3172_;
goto v_reusejp_3165_;
}
v_reusejp_3165_:
{
lean_object* v___f_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; 
lean_inc(v_toBind_3149_);
lean_inc(v_synthInstance_x3f_3157_);
lean_inc_ref(v_type_3161_);
lean_inc_ref(v___x_3166_);
v___f_3167_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5), 8, 7);
lean_closure_set(v___f_3167_, 0, v___x_3166_);
lean_closure_set(v___f_3167_, 1, v_type_3161_);
lean_closure_set(v___f_3167_, 2, v_synthInstance_x3f_3157_);
lean_closure_set(v___f_3167_, 3, v_toBind_3149_);
lean_closure_set(v___f_3167_, 4, v___f_3150_);
lean_closure_set(v___f_3167_, 5, v_toPure_3147_);
lean_closure_set(v___f_3167_, 6, v___f_3151_);
v___x_3168_ = l_Lean_mkConst(v___x_3163_, v___x_3166_);
v___x_3169_ = l_Lean_Expr_app___override(v___x_3168_, v_type_3161_);
v___x_3170_ = lean_apply_1(v_synthInstance_x3f_3157_, v___x_3169_);
v___x_3171_ = lean_apply_4(v_toBind_3149_, lean_box(0), lean_box(0), v___x_3170_, v___f_3167_);
return v___x_3171_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg(lean_object* v_inst_3175_, lean_object* v_inst_3176_, lean_object* v_inst_3177_){
_start:
{
lean_object* v_toApplicative_3178_; lean_object* v_toBind_3179_; lean_object* v_getCommSemiring_3180_; lean_object* v_modifyCommSemiring_3181_; lean_object* v_toPure_3182_; lean_object* v___f_3183_; lean_object* v___f_3184_; lean_object* v___f_3185_; lean_object* v___x_3186_; 
v_toApplicative_3178_ = lean_ctor_get(v_inst_3175_, 0);
lean_inc_ref(v_toApplicative_3178_);
v_toBind_3179_ = lean_ctor_get(v_inst_3175_, 1);
lean_inc_n(v_toBind_3179_, 3);
lean_dec_ref(v_inst_3175_);
v_getCommSemiring_3180_ = lean_ctor_get(v_inst_3177_, 0);
lean_inc(v_getCommSemiring_3180_);
v_modifyCommSemiring_3181_ = lean_ctor_get(v_inst_3177_, 1);
lean_inc(v_modifyCommSemiring_3181_);
lean_dec_ref(v_inst_3177_);
v_toPure_3182_ = lean_ctor_get(v_toApplicative_3178_, 1);
lean_inc_n(v_toPure_3182_, 2);
lean_dec_ref(v_toApplicative_3178_);
v___f_3183_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3183_, 0, v_toPure_3182_);
lean_closure_set(v___f_3183_, 1, v_modifyCommSemiring_3181_);
lean_closure_set(v___f_3183_, 2, v_toBind_3179_);
v___f_3184_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3184_, 0, v___f_3183_);
lean_inc_ref(v___f_3184_);
v___f_3185_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4), 6, 5);
lean_closure_set(v___f_3185_, 0, v_toPure_3182_);
lean_closure_set(v___f_3185_, 1, v_inst_3176_);
lean_closure_set(v___f_3185_, 2, v_toBind_3179_);
lean_closure_set(v___f_3185_, 3, v___f_3184_);
lean_closure_set(v___f_3185_, 4, v___f_3184_);
v___x_3186_ = lean_apply_4(v_toBind_3179_, lean_box(0), lean_box(0), v_getCommSemiring_3180_, v___f_3185_);
return v___x_3186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f(lean_object* v_m_3187_, lean_object* v_inst_3188_, lean_object* v_inst_3189_, lean_object* v_inst_3190_){
_start:
{
lean_object* v___x_3191_; 
v___x_3191_ = l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg(v_inst_3188_, v_inst_3189_, v_inst_3190_);
return v___x_3191_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_MonadRing(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_MonadSemiring(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ring(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Functions(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Arith_MonadRing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_MonadSemiring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Sym_Arith_checkedInstsExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Sym_Arith_checkedInstsExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Arith_Functions(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Arith_MonadRing(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_MonadSemiring(uint8_t builtin);
lean_object* initialize_Init_Grind_Ring(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Arith_Functions(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Arith_MonadRing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_MonadSemiring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Functions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Arith_Functions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Arith_Functions(builtin);
}
#ifdef __cplusplus
}
#endif
