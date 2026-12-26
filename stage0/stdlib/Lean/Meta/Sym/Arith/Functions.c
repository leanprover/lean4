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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
if (lean_obj_tag(v_e_43_) == 4)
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
if (lean_obj_tag(v___x_60_) == 0)
{
uint8_t v___x_61_; 
v___x_61_ = 1;
return v___x_61_;
}
else
{
lean_dec_ref_known(v___x_60_, 1);
return v___x_57_;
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
if (lean_obj_tag(v_x_88_) == 0)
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
size_t v_x_3699__boxed_115_; uint8_t v_res_116_; lean_object* v_r_117_; 
v_x_3699__boxed_115_ = lean_unbox_usize(v_x_113_);
lean_dec(v_x_113_);
v_res_116_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_112_, v_x_3699__boxed_115_, v_x_114_);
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
if (lean_obj_tag(v_x_224_) == 0)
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
lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_279_; 
lean_inc_ref(v_es_229_);
v_isSharedCheck_279_ = !lean_is_exclusive(v_x_224_);
if (v_isSharedCheck_279_ == 0)
{
lean_object* v_unused_280_; 
v_unused_280_ = lean_ctor_get(v_x_224_, 0);
lean_dec(v_unused_280_);
v___x_236_ = v_x_224_;
v_isShared_237_ = v_isSharedCheck_279_;
goto v_resetjp_235_;
}
else
{
lean_dec(v_x_224_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_279_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v_v_238_; lean_object* v___x_239_; lean_object* v_xs_x27_240_; lean_object* v___y_242_; 
v_v_238_ = lean_array_fget(v_es_229_, v_j_232_);
v___x_239_ = lean_box(0);
v_xs_x27_240_ = lean_array_fset(v_es_229_, v_j_232_, v___x_239_);
switch(lean_obj_tag(v_v_238_))
{
case 0:
{
lean_object* v_key_247_; lean_object* v_val_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_264_; 
v_key_247_ = lean_ctor_get(v_v_238_, 0);
v_val_248_ = lean_ctor_get(v_v_238_, 1);
v_isSharedCheck_264_ = !lean_is_exclusive(v_v_238_);
if (v_isSharedCheck_264_ == 0)
{
v___x_250_ = v_v_238_;
v_isShared_251_ = v_isSharedCheck_264_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_val_248_);
lean_inc(v_key_247_);
lean_dec(v_v_238_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_264_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v_fst_255_; lean_object* v_snd_256_; lean_object* v_fst_257_; lean_object* v_snd_258_; uint8_t v___x_259_; 
v_fst_255_ = lean_ctor_get(v_x_227_, 0);
v_snd_256_ = lean_ctor_get(v_x_227_, 1);
v_fst_257_ = lean_ctor_get(v_key_247_, 0);
v_snd_258_ = lean_ctor_get(v_key_247_, 1);
v___x_259_ = lean_expr_eqv(v_fst_255_, v_fst_257_);
if (v___x_259_ == 0)
{
lean_del_object(v___x_250_);
goto v___jp_252_;
}
else
{
uint8_t v___x_260_; 
v___x_260_ = lean_expr_eqv(v_snd_256_, v_snd_258_);
if (v___x_260_ == 0)
{
lean_del_object(v___x_250_);
goto v___jp_252_;
}
else
{
lean_object* v___x_262_; 
lean_dec(v_val_248_);
lean_dec(v_key_247_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 1, v_x_228_);
lean_ctor_set(v___x_250_, 0, v_x_227_);
v___x_262_ = v___x_250_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v_x_227_);
lean_ctor_set(v_reuseFailAlloc_263_, 1, v_x_228_);
v___x_262_ = v_reuseFailAlloc_263_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
v___y_242_ = v___x_262_;
goto v___jp_241_;
}
}
}
v___jp_252_:
{
lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_253_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_247_, v_val_248_, v_x_227_, v_x_228_);
v___x_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_254_, 0, v___x_253_);
v___y_242_ = v___x_254_;
goto v___jp_241_;
}
}
}
case 1:
{
lean_object* v_node_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_277_; 
v_node_265_ = lean_ctor_get(v_v_238_, 0);
v_isSharedCheck_277_ = !lean_is_exclusive(v_v_238_);
if (v_isSharedCheck_277_ == 0)
{
v___x_267_ = v_v_238_;
v_isShared_268_ = v_isSharedCheck_277_;
goto v_resetjp_266_;
}
else
{
lean_inc(v_node_265_);
lean_dec(v_v_238_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_277_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
size_t v___x_269_; size_t v___x_270_; size_t v___x_271_; size_t v___x_272_; lean_object* v___x_273_; lean_object* v___x_275_; 
v___x_269_ = ((size_t)5ULL);
v___x_270_ = lean_usize_shift_right(v_x_225_, v___x_269_);
v___x_271_ = ((size_t)1ULL);
v___x_272_ = lean_usize_add(v_x_226_, v___x_271_);
v___x_273_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_node_265_, v___x_270_, v___x_272_, v_x_227_, v_x_228_);
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 0, v___x_273_);
v___x_275_ = v___x_267_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v___x_273_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
v___y_242_ = v___x_275_;
goto v___jp_241_;
}
}
}
default: 
{
lean_object* v___x_278_; 
v___x_278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_278_, 0, v_x_227_);
lean_ctor_set(v___x_278_, 1, v_x_228_);
v___y_242_ = v___x_278_;
goto v___jp_241_;
}
}
v___jp_241_:
{
lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_243_ = lean_array_fset(v_xs_x27_240_, v_j_232_, v___y_242_);
lean_dec(v_j_232_);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 0, v___x_243_);
v___x_245_ = v___x_236_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_243_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
return v___x_245_;
}
}
}
}
}
else
{
lean_object* v_ks_281_; lean_object* v_vs_282_; lean_object* v___x_284_; uint8_t v_isShared_285_; uint8_t v_isSharedCheck_300_; 
v_ks_281_ = lean_ctor_get(v_x_224_, 0);
v_vs_282_ = lean_ctor_get(v_x_224_, 1);
v_isSharedCheck_300_ = !lean_is_exclusive(v_x_224_);
if (v_isSharedCheck_300_ == 0)
{
v___x_284_ = v_x_224_;
v_isShared_285_ = v_isSharedCheck_300_;
goto v_resetjp_283_;
}
else
{
lean_inc(v_vs_282_);
lean_inc(v_ks_281_);
lean_dec(v_x_224_);
v___x_284_ = lean_box(0);
v_isShared_285_ = v_isSharedCheck_300_;
goto v_resetjp_283_;
}
v_resetjp_283_:
{
lean_object* v___x_287_; 
if (v_isShared_285_ == 0)
{
v___x_287_ = v___x_284_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_ks_281_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_vs_282_);
v___x_287_ = v_reuseFailAlloc_299_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
lean_object* v_newNode_288_; size_t v___x_289_; uint8_t v___x_290_; 
v_newNode_288_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1___redArg(v___x_287_, v_x_227_, v_x_228_);
v___x_289_ = ((size_t)7ULL);
v___x_290_ = lean_usize_dec_le(v___x_289_, v_x_226_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; lean_object* v___x_292_; uint8_t v___x_293_; 
v___x_291_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_288_);
v___x_292_ = lean_unsigned_to_nat(4u);
v___x_293_ = lean_nat_dec_lt(v___x_291_, v___x_292_);
lean_dec(v___x_291_);
if (v___x_293_ == 0)
{
lean_object* v_ks_294_; lean_object* v_vs_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v_ks_294_ = lean_ctor_get(v_newNode_288_, 0);
lean_inc_ref(v_ks_294_);
v_vs_295_ = lean_ctor_get(v_newNode_288_, 1);
lean_inc_ref(v_vs_295_);
lean_dec_ref(v_newNode_288_);
v___x_296_ = lean_unsigned_to_nat(0u);
v___x_297_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0);
v___x_298_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(v_x_226_, v_ks_294_, v_vs_295_, v___x_296_, v___x_297_);
lean_dec_ref(v_vs_295_);
lean_dec_ref(v_ks_294_);
return v___x_298_;
}
else
{
return v_newNode_288_;
}
}
else
{
return v_newNode_288_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(size_t v_depth_301_, lean_object* v_keys_302_, lean_object* v_vals_303_, lean_object* v_i_304_, lean_object* v_entries_305_){
_start:
{
lean_object* v___x_306_; uint8_t v___x_307_; 
v___x_306_ = lean_array_get_size(v_keys_302_);
v___x_307_ = lean_nat_dec_lt(v_i_304_, v___x_306_);
if (v___x_307_ == 0)
{
lean_dec(v_i_304_);
return v_entries_305_;
}
else
{
lean_object* v_k_308_; lean_object* v_fst_309_; lean_object* v_snd_310_; lean_object* v_v_311_; uint64_t v___x_312_; uint64_t v___x_313_; uint64_t v___x_314_; size_t v_h_315_; size_t v___x_316_; lean_object* v___x_317_; size_t v___x_318_; size_t v___x_319_; size_t v___x_320_; size_t v_h_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v_k_308_ = lean_array_fget_borrowed(v_keys_302_, v_i_304_);
v_fst_309_ = lean_ctor_get(v_k_308_, 0);
v_snd_310_ = lean_ctor_get(v_k_308_, 1);
v_v_311_ = lean_array_fget_borrowed(v_vals_303_, v_i_304_);
v___x_312_ = l_Lean_Expr_hash(v_fst_309_);
v___x_313_ = l_Lean_Expr_hash(v_snd_310_);
v___x_314_ = lean_uint64_mix_hash(v___x_312_, v___x_313_);
v_h_315_ = lean_uint64_to_usize(v___x_314_);
v___x_316_ = ((size_t)5ULL);
v___x_317_ = lean_unsigned_to_nat(1u);
v___x_318_ = ((size_t)1ULL);
v___x_319_ = lean_usize_sub(v_depth_301_, v___x_318_);
v___x_320_ = lean_usize_mul(v___x_316_, v___x_319_);
v_h_321_ = lean_usize_shift_right(v_h_315_, v___x_320_);
v___x_322_ = lean_nat_add(v_i_304_, v___x_317_);
lean_dec(v_i_304_);
lean_inc(v_v_311_);
lean_inc(v_k_308_);
v___x_323_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_entries_305_, v_h_321_, v_depth_301_, v_k_308_, v_v_311_);
v_i_304_ = v___x_322_;
v_entries_305_ = v___x_323_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_325_, lean_object* v_keys_326_, lean_object* v_vals_327_, lean_object* v_i_328_, lean_object* v_entries_329_){
_start:
{
size_t v_depth_boxed_330_; lean_object* v_res_331_; 
v_depth_boxed_330_ = lean_unbox_usize(v_depth_325_);
lean_dec(v_depth_325_);
v_res_331_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(v_depth_boxed_330_, v_keys_326_, v_vals_327_, v_i_328_, v_entries_329_);
lean_dec_ref(v_vals_327_);
lean_dec_ref(v_keys_326_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___boxed(lean_object* v_x_332_, lean_object* v_x_333_, lean_object* v_x_334_, lean_object* v_x_335_, lean_object* v_x_336_){
_start:
{
size_t v_x_3928__boxed_337_; size_t v_x_3929__boxed_338_; lean_object* v_res_339_; 
v_x_3928__boxed_337_ = lean_unbox_usize(v_x_333_);
lean_dec(v_x_333_);
v_x_3929__boxed_338_ = lean_unbox_usize(v_x_334_);
lean_dec(v_x_334_);
v_res_339_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_332_, v_x_3928__boxed_337_, v_x_3929__boxed_338_, v_x_335_, v_x_336_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(lean_object* v_x_340_, lean_object* v_x_341_, lean_object* v_x_342_){
_start:
{
lean_object* v_fst_343_; lean_object* v_snd_344_; uint64_t v___x_345_; uint64_t v___x_346_; uint64_t v___x_347_; size_t v___x_348_; size_t v___x_349_; lean_object* v___x_350_; 
v_fst_343_ = lean_ctor_get(v_x_341_, 0);
v_snd_344_ = lean_ctor_get(v_x_341_, 1);
v___x_345_ = l_Lean_Expr_hash(v_fst_343_);
v___x_346_ = l_Lean_Expr_hash(v_snd_344_);
v___x_347_ = lean_uint64_mix_hash(v___x_345_, v___x_346_);
v___x_348_ = lean_uint64_to_usize(v___x_347_);
v___x_349_ = ((size_t)1ULL);
v___x_350_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_340_, v___x_348_, v___x_349_, v_x_341_, v_x_342_);
return v___x_350_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1(void){
_start:
{
lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_352_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__0));
v___x_353_ = l_Lean_stringToMessageData(v___x_352_);
return v___x_353_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3(void){
_start:
{
lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_355_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__2));
v___x_356_ = l_Lean_stringToMessageData(v___x_355_);
return v___x_356_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5(void){
_start:
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__4));
v___x_359_ = l_Lean_stringToMessageData(v___x_358_);
return v___x_359_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7(void){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__6));
v___x_362_ = l_Lean_stringToMessageData(v___x_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object* v_declName_363_, lean_object* v_inst_364_, lean_object* v_inst_x27_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_){
_start:
{
lean_object* v___y_375_; uint8_t v___y_376_; lean_object* v___y_391_; lean_object* v___y_392_; lean_object* v___y_393_; uint8_t v___y_394_; lean_object* v___y_395_; lean_object* v___y_396_; lean_object* v___y_397_; lean_object* v___y_423_; uint8_t v___y_424_; lean_object* v___y_425_; lean_object* v___y_426_; lean_object* v___y_427_; lean_object* v___y_428_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v_env_450_; uint8_t v___y_452_; uint8_t v___x_471_; 
v___x_448_ = lean_box(0);
v___x_449_ = lean_st_ref_get(v_a_369_);
v_env_450_ = lean_ctor_get(v___x_449_, 0);
lean_inc_ref_n(v_env_450_, 2);
lean_dec(v___x_449_);
v___x_471_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(v_env_450_, v_inst_364_);
if (v___x_471_ == 0)
{
v___y_452_ = v___x_471_;
goto v___jp_451_;
}
else
{
uint8_t v___x_472_; 
lean_inc_ref(v_env_450_);
v___x_472_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(v_env_450_, v_inst_x27_365_);
v___y_452_ = v___x_472_;
goto v___jp_451_;
}
v___jp_371_:
{
lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_372_ = lean_box(0);
v___x_373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
return v___x_373_;
}
v___jp_374_:
{
if (v___y_376_ == 1)
{
if (lean_obj_tag(v___y_375_) == 1)
{
lean_object* v_val_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_389_; 
v_val_377_ = lean_ctor_get(v___y_375_, 0);
v_isSharedCheck_389_ = !lean_is_exclusive(v___y_375_);
if (v_isSharedCheck_389_ == 0)
{
v___x_379_ = v___y_375_;
v_isShared_380_ = v_isSharedCheck_389_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_val_377_);
lean_dec(v___y_375_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_389_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_387_; 
v___x_381_ = lean_st_ref_take(v_val_377_);
v___x_382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_382_, 0, v_inst_364_);
lean_ctor_set(v___x_382_, 1, v_inst_x27_365_);
v___x_383_ = lean_box(0);
v___x_384_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(v___x_381_, v___x_382_, v___x_383_);
v___x_385_ = lean_st_ref_put(v_val_377_, v___x_384_);
lean_dec(v_val_377_);
if (v_isShared_380_ == 0)
{
lean_ctor_set_tag(v___x_379_, 0);
lean_ctor_set(v___x_379_, 0, v___x_385_);
v___x_387_ = v___x_379_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_385_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
else
{
lean_dec(v___y_375_);
lean_dec_ref(v_inst_x27_365_);
lean_dec_ref(v_inst_364_);
goto v___jp_371_;
}
}
else
{
lean_dec(v___y_375_);
lean_dec_ref(v_inst_x27_365_);
lean_dec_ref(v_inst_364_);
goto v___jp_371_;
}
}
v___jp_390_:
{
if (lean_obj_tag(v___y_397_) == 0)
{
lean_object* v_a_398_; uint8_t v___x_399_; 
v_a_398_ = lean_ctor_get(v___y_397_, 0);
lean_inc(v_a_398_);
lean_dec_ref_known(v___y_397_, 1);
v___x_399_ = lean_unbox(v_a_398_);
lean_dec(v_a_398_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
lean_dec(v___y_393_);
v___x_400_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1);
v___x_401_ = l_Lean_MessageData_ofName(v_declName_363_);
v___x_402_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_402_, 0, v___x_400_);
lean_ctor_set(v___x_402_, 1, v___x_401_);
v___x_403_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3);
v___x_404_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_404_, 0, v___x_402_);
lean_ctor_set(v___x_404_, 1, v___x_403_);
v___x_405_ = l_Lean_indentExpr(v_inst_364_);
v___x_406_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_406_, 0, v___x_404_);
lean_ctor_set(v___x_406_, 1, v___x_405_);
v___x_407_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5);
v___x_408_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_408_, 0, v___x_406_);
lean_ctor_set(v___x_408_, 1, v___x_407_);
v___x_409_ = l_Lean_indentExpr(v_inst_x27_365_);
v___x_410_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_410_, 0, v___x_408_);
lean_ctor_set(v___x_410_, 1, v___x_409_);
v___x_411_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7);
v___x_412_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_412_, 0, v___x_410_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
v___x_413_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v___x_412_, v___y_391_, v___y_395_, v___y_396_, v___y_392_);
return v___x_413_;
}
else
{
lean_dec(v_declName_363_);
v___y_375_ = v___y_393_;
v___y_376_ = v___y_394_;
goto v___jp_374_;
}
}
else
{
lean_object* v_a_414_; lean_object* v___x_416_; uint8_t v_isShared_417_; uint8_t v_isSharedCheck_421_; 
lean_dec(v___y_393_);
lean_dec_ref(v_inst_x27_365_);
lean_dec_ref(v_inst_364_);
lean_dec(v_declName_363_);
v_a_414_ = lean_ctor_get(v___y_397_, 0);
v_isSharedCheck_421_ = !lean_is_exclusive(v___y_397_);
if (v_isSharedCheck_421_ == 0)
{
v___x_416_ = v___y_397_;
v_isShared_417_ = v_isSharedCheck_421_;
goto v_resetjp_415_;
}
else
{
lean_inc(v_a_414_);
lean_dec(v___y_397_);
v___x_416_ = lean_box(0);
v_isShared_417_ = v_isSharedCheck_421_;
goto v_resetjp_415_;
}
v_resetjp_415_:
{
lean_object* v___x_419_; 
if (v_isShared_417_ == 0)
{
v___x_419_ = v___x_416_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_a_414_);
v___x_419_ = v_reuseFailAlloc_420_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
return v___x_419_;
}
}
}
}
v___jp_422_:
{
lean_object* v___x_429_; uint8_t v_transparency_430_; uint8_t v___x_431_; uint8_t v___x_432_; 
v___x_429_ = l_Lean_Meta_Context_config(v___y_425_);
v_transparency_430_ = lean_ctor_get_uint8(v___x_429_, 9);
lean_dec_ref(v___x_429_);
v___x_431_ = 3;
v___x_432_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_430_, v___x_431_);
if (v___x_432_ == 0)
{
lean_object* v_keyedConfig_433_; uint8_t v_trackZetaDelta_434_; lean_object* v_zetaDeltaSet_435_; lean_object* v_lctx_436_; lean_object* v_localInstances_437_; lean_object* v_defEqCtx_x3f_438_; lean_object* v_synthPendingDepth_439_; lean_object* v_customCanUnfoldPredicate_x3f_440_; uint8_t v_univApprox_441_; uint8_t v_inTypeClassResolution_442_; uint8_t v_cacheInferType_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v_keyedConfig_433_ = lean_ctor_get(v___y_425_, 0);
v_trackZetaDelta_434_ = lean_ctor_get_uint8(v___y_425_, sizeof(void*)*7);
v_zetaDeltaSet_435_ = lean_ctor_get(v___y_425_, 1);
v_lctx_436_ = lean_ctor_get(v___y_425_, 2);
v_localInstances_437_ = lean_ctor_get(v___y_425_, 3);
v_defEqCtx_x3f_438_ = lean_ctor_get(v___y_425_, 4);
v_synthPendingDepth_439_ = lean_ctor_get(v___y_425_, 5);
v_customCanUnfoldPredicate_x3f_440_ = lean_ctor_get(v___y_425_, 6);
v_univApprox_441_ = lean_ctor_get_uint8(v___y_425_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_442_ = lean_ctor_get_uint8(v___y_425_, sizeof(void*)*7 + 2);
v_cacheInferType_443_ = lean_ctor_get_uint8(v___y_425_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_433_);
v___x_444_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_431_, v_keyedConfig_433_);
lean_inc(v_customCanUnfoldPredicate_x3f_440_);
lean_inc(v_synthPendingDepth_439_);
lean_inc(v_defEqCtx_x3f_438_);
lean_inc_ref(v_localInstances_437_);
lean_inc_ref(v_lctx_436_);
lean_inc(v_zetaDeltaSet_435_);
v___x_445_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_445_, 0, v___x_444_);
lean_ctor_set(v___x_445_, 1, v_zetaDeltaSet_435_);
lean_ctor_set(v___x_445_, 2, v_lctx_436_);
lean_ctor_set(v___x_445_, 3, v_localInstances_437_);
lean_ctor_set(v___x_445_, 4, v_defEqCtx_x3f_438_);
lean_ctor_set(v___x_445_, 5, v_synthPendingDepth_439_);
lean_ctor_set(v___x_445_, 6, v_customCanUnfoldPredicate_x3f_440_);
lean_ctor_set_uint8(v___x_445_, sizeof(void*)*7, v_trackZetaDelta_434_);
lean_ctor_set_uint8(v___x_445_, sizeof(void*)*7 + 1, v_univApprox_441_);
lean_ctor_set_uint8(v___x_445_, sizeof(void*)*7 + 2, v_inTypeClassResolution_442_);
lean_ctor_set_uint8(v___x_445_, sizeof(void*)*7 + 3, v_cacheInferType_443_);
lean_inc_ref(v_inst_x27_365_);
lean_inc_ref(v_inst_364_);
v___x_446_ = l_Lean_Meta_isExprDefEq(v_inst_364_, v_inst_x27_365_, v___x_445_, v___y_426_, v___y_427_, v___y_428_);
lean_dec_ref_known(v___x_445_, 7);
v___y_391_ = v___y_425_;
v___y_392_ = v___y_428_;
v___y_393_ = v___y_423_;
v___y_394_ = v___y_424_;
v___y_395_ = v___y_426_;
v___y_396_ = v___y_427_;
v___y_397_ = v___x_446_;
goto v___jp_390_;
}
else
{
lean_object* v___x_447_; 
lean_inc_ref(v_inst_x27_365_);
lean_inc_ref(v_inst_364_);
v___x_447_ = l_Lean_Meta_isExprDefEq(v_inst_364_, v_inst_x27_365_, v___y_425_, v___y_426_, v___y_427_, v___y_428_);
v___y_391_ = v___y_425_;
v___y_392_ = v___y_428_;
v___y_393_ = v___y_423_;
v___y_394_ = v___y_424_;
v___y_395_ = v___y_426_;
v___y_396_ = v___y_427_;
v___y_397_ = v___x_447_;
goto v___jp_390_;
}
}
v___jp_451_:
{
lean_object* v___x_453_; lean_object* v_asyncMode_454_; lean_object* v___x_455_; uint8_t v___x_456_; lean_object* v___x_457_; 
v___x_453_ = l_Lean_Meta_Sym_Arith_checkedInstsExt;
v_asyncMode_454_ = lean_ctor_get(v___x_453_, 2);
v___x_455_ = lean_box(0);
v___x_456_ = 0;
v___x_457_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_448_, v___x_453_, v_env_450_, v_asyncMode_454_, v___x_455_, v___x_456_);
lean_dec_ref(v_env_450_);
if (v___y_452_ == 1)
{
if (lean_obj_tag(v___x_457_) == 1)
{
lean_object* v_val_458_; lean_object* v___x_459_; lean_object* v___x_460_; uint8_t v___x_461_; 
v_val_458_ = lean_ctor_get(v___x_457_, 0);
v___x_459_ = lean_st_ref_get(v_val_458_);
lean_inc_ref(v_inst_x27_365_);
lean_inc_ref(v_inst_364_);
v___x_460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_460_, 0, v_inst_364_);
lean_ctor_set(v___x_460_, 1, v_inst_x27_365_);
v___x_461_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v___x_459_, v___x_460_);
lean_dec_ref_known(v___x_460_, 2);
lean_dec(v___x_459_);
if (v___x_461_ == 0)
{
v___y_423_ = v___x_457_;
v___y_424_ = v___y_452_;
v___y_425_ = v_a_366_;
v___y_426_ = v_a_367_;
v___y_427_ = v_a_368_;
v___y_428_ = v_a_369_;
goto v___jp_422_;
}
else
{
lean_object* v___x_463_; uint8_t v_isShared_464_; uint8_t v_isSharedCheck_469_; 
lean_dec_ref(v_inst_x27_365_);
lean_dec_ref(v_inst_364_);
lean_dec(v_declName_363_);
v_isSharedCheck_469_ = !lean_is_exclusive(v___x_457_);
if (v_isSharedCheck_469_ == 0)
{
lean_object* v_unused_470_; 
v_unused_470_ = lean_ctor_get(v___x_457_, 0);
lean_dec(v_unused_470_);
v___x_463_ = v___x_457_;
v_isShared_464_ = v_isSharedCheck_469_;
goto v_resetjp_462_;
}
else
{
lean_dec(v___x_457_);
v___x_463_ = lean_box(0);
v_isShared_464_ = v_isSharedCheck_469_;
goto v_resetjp_462_;
}
v_resetjp_462_:
{
lean_object* v___x_465_; lean_object* v___x_467_; 
v___x_465_ = lean_box(0);
if (v_isShared_464_ == 0)
{
lean_ctor_set_tag(v___x_463_, 0);
lean_ctor_set(v___x_463_, 0, v___x_465_);
v___x_467_ = v___x_463_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v___x_465_);
v___x_467_ = v_reuseFailAlloc_468_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
return v___x_467_;
}
}
}
}
else
{
v___y_423_ = v___x_457_;
v___y_424_ = v___y_452_;
v___y_425_ = v_a_366_;
v___y_426_ = v_a_367_;
v___y_427_ = v_a_368_;
v___y_428_ = v_a_369_;
goto v___jp_422_;
}
}
else
{
v___y_423_ = v___x_457_;
v___y_424_ = v___y_452_;
v___y_425_ = v_a_366_;
v___y_426_ = v_a_367_;
v___y_427_ = v_a_368_;
v___y_428_ = v_a_369_;
goto v___jp_422_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed(lean_object* v_declName_473_, lean_object* v_inst_474_, lean_object* v_inst_x27_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_){
_start:
{
lean_object* v_res_481_; 
v_res_481_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_473_, v_inst_474_, v_inst_x27_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_);
lean_dec(v_a_479_);
lean_dec_ref(v_a_478_);
lean_dec(v_a_477_);
lean_dec_ref(v_a_476_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0(lean_object* v_00_u03b2_482_, lean_object* v_x_483_, lean_object* v_x_484_, lean_object* v_x_485_){
_start:
{
lean_object* v___x_486_; 
v___x_486_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(v_x_483_, v_x_484_, v_x_485_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1(lean_object* v_00_u03b1_487_, lean_object* v_msg_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_){
_start:
{
lean_object* v___x_494_; 
v___x_494_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v_msg_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___boxed(lean_object* v_00_u03b1_495_, lean_object* v_msg_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_){
_start:
{
lean_object* v_res_502_; 
v_res_502_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1(v_00_u03b1_495_, v_msg_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_);
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
return v_res_502_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2(lean_object* v_00_u03b2_503_, lean_object* v_x_504_, lean_object* v_x_505_){
_start:
{
uint8_t v___x_506_; 
v___x_506_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v_x_504_, v_x_505_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___boxed(lean_object* v_00_u03b2_507_, lean_object* v_x_508_, lean_object* v_x_509_){
_start:
{
uint8_t v_res_510_; lean_object* v_r_511_; 
v_res_510_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2(v_00_u03b2_507_, v_x_508_, v_x_509_);
lean_dec_ref(v_x_509_);
lean_dec_ref(v_x_508_);
v_r_511_ = lean_box(v_res_510_);
return v_r_511_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0(lean_object* v_00_u03b2_512_, lean_object* v_x_513_, size_t v_x_514_, size_t v_x_515_, lean_object* v_x_516_, lean_object* v_x_517_){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_513_, v_x_514_, v_x_515_, v_x_516_, v_x_517_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___boxed(lean_object* v_00_u03b2_519_, lean_object* v_x_520_, lean_object* v_x_521_, lean_object* v_x_522_, lean_object* v_x_523_, lean_object* v_x_524_){
_start:
{
size_t v_x_4368__boxed_525_; size_t v_x_4369__boxed_526_; lean_object* v_res_527_; 
v_x_4368__boxed_525_ = lean_unbox_usize(v_x_521_);
lean_dec(v_x_521_);
v_x_4369__boxed_526_ = lean_unbox_usize(v_x_522_);
lean_dec(v_x_522_);
v_res_527_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0(v_00_u03b2_519_, v_x_520_, v_x_4368__boxed_525_, v_x_4369__boxed_526_, v_x_523_, v_x_524_);
return v_res_527_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4(lean_object* v_00_u03b2_528_, lean_object* v_x_529_, size_t v_x_530_, lean_object* v_x_531_){
_start:
{
uint8_t v___x_532_; 
v___x_532_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_529_, v_x_530_, v_x_531_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___boxed(lean_object* v_00_u03b2_533_, lean_object* v_x_534_, lean_object* v_x_535_, lean_object* v_x_536_){
_start:
{
size_t v_x_4385__boxed_537_; uint8_t v_res_538_; lean_object* v_r_539_; 
v_x_4385__boxed_537_ = lean_unbox_usize(v_x_535_);
lean_dec(v_x_535_);
v_res_538_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4(v_00_u03b2_533_, v_x_534_, v_x_4385__boxed_537_, v_x_536_);
lean_dec_ref(v_x_536_);
lean_dec_ref(v_x_534_);
v_r_539_ = lean_box(v_res_538_);
return v_r_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_540_, lean_object* v_n_541_, lean_object* v_k_542_, lean_object* v_v_543_){
_start:
{
lean_object* v___x_544_; 
v___x_544_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1___redArg(v_n_541_, v_k_542_, v_v_543_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_545_, size_t v_depth_546_, lean_object* v_keys_547_, lean_object* v_vals_548_, lean_object* v_heq_549_, lean_object* v_i_550_, lean_object* v_entries_551_){
_start:
{
lean_object* v___x_552_; 
v___x_552_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(v_depth_546_, v_keys_547_, v_vals_548_, v_i_550_, v_entries_551_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_553_, lean_object* v_depth_554_, lean_object* v_keys_555_, lean_object* v_vals_556_, lean_object* v_heq_557_, lean_object* v_i_558_, lean_object* v_entries_559_){
_start:
{
size_t v_depth_boxed_560_; lean_object* v_res_561_; 
v_depth_boxed_560_ = lean_unbox_usize(v_depth_554_);
lean_dec(v_depth_554_);
v_res_561_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2(v_00_u03b2_553_, v_depth_boxed_560_, v_keys_555_, v_vals_556_, v_heq_557_, v_i_558_, v_entries_559_);
lean_dec_ref(v_vals_556_);
lean_dec_ref(v_keys_555_);
return v_res_561_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_562_, lean_object* v_keys_563_, lean_object* v_vals_564_, lean_object* v_heq_565_, lean_object* v_i_566_, lean_object* v_k_567_){
_start:
{
uint8_t v___x_568_; 
v___x_568_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(v_keys_563_, v_i_566_, v_k_567_);
return v___x_568_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b2_569_, lean_object* v_keys_570_, lean_object* v_vals_571_, lean_object* v_heq_572_, lean_object* v_i_573_, lean_object* v_k_574_){
_start:
{
uint8_t v_res_575_; lean_object* v_r_576_; 
v_res_575_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7(v_00_u03b2_569_, v_keys_570_, v_vals_571_, v_heq_572_, v_i_573_, v_k_574_);
lean_dec_ref(v_k_574_);
lean_dec_ref(v_vals_571_);
lean_dec_ref(v_keys_570_);
v_r_576_ = lean_box(v_res_575_);
return v_r_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_577_, lean_object* v_x_578_, lean_object* v_x_579_, lean_object* v_x_580_, lean_object* v_x_581_){
_start:
{
lean_object* v___x_582_; 
v___x_582_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5___redArg(v_x_578_, v_x_579_, v_x_580_, v_x_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__0(lean_object* v_inst_583_, lean_object* v_declName_584_, lean_object* v___x_585_, lean_object* v_type_586_, lean_object* v_inst_587_, lean_object* v_____r_588_){
_start:
{
lean_object* v_canonExpr_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
v_canonExpr_589_ = lean_ctor_get(v_inst_583_, 0);
lean_inc(v_canonExpr_589_);
lean_dec_ref(v_inst_583_);
v___x_590_ = l_Lean_mkConst(v_declName_584_, v___x_585_);
v___x_591_ = l_Lean_mkAppB(v___x_590_, v_type_586_, v_inst_587_);
v___x_592_ = lean_apply_1(v_canonExpr_589_, v___x_591_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__1(lean_object* v_inst_593_, lean_object* v_declName_594_, lean_object* v___x_595_, lean_object* v_type_596_, lean_object* v_expectedInst_597_, lean_object* v_inst_598_, lean_object* v_toBind_599_, lean_object* v_inst_600_){
_start:
{
lean_object* v___f_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; 
lean_inc_ref(v_inst_600_);
lean_inc(v_declName_594_);
v___f_601_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_601_, 0, v_inst_593_);
lean_closure_set(v___f_601_, 1, v_declName_594_);
lean_closure_set(v___f_601_, 2, v___x_595_);
lean_closure_set(v___f_601_, 3, v_type_596_);
lean_closure_set(v___f_601_, 4, v_inst_600_);
v___x_602_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_602_, 0, v_declName_594_);
lean_closure_set(v___x_602_, 1, v_inst_600_);
lean_closure_set(v___x_602_, 2, v_expectedInst_597_);
v___x_603_ = lean_apply_2(v_inst_598_, lean_box(0), v___x_602_);
v___x_604_ = lean_apply_4(v_toBind_599_, lean_box(0), lean_box(0), v___x_603_, v___f_601_);
return v___x_604_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(lean_object* v_inst_605_, lean_object* v_inst_606_, lean_object* v_inst_607_, lean_object* v_inst_608_, lean_object* v_type_609_, lean_object* v_u_610_, lean_object* v_instDeclName_611_, lean_object* v_declName_612_, lean_object* v_expectedInst_613_){
_start:
{
lean_object* v_toBind_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___f_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v_toBind_614_ = lean_ctor_get(v_inst_607_, 1);
lean_inc_n(v_toBind_614_, 2);
v___x_615_ = lean_box(0);
v___x_616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_616_, 0, v_u_610_);
lean_ctor_set(v___x_616_, 1, v___x_615_);
lean_inc_ref(v_type_609_);
lean_inc_ref(v___x_616_);
lean_inc_ref(v_inst_608_);
v___f_617_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__1), 8, 7);
lean_closure_set(v___f_617_, 0, v_inst_608_);
lean_closure_set(v___f_617_, 1, v_declName_612_);
lean_closure_set(v___f_617_, 2, v___x_616_);
lean_closure_set(v___f_617_, 3, v_type_609_);
lean_closure_set(v___f_617_, 4, v_expectedInst_613_);
lean_closure_set(v___f_617_, 5, v_inst_605_);
lean_closure_set(v___f_617_, 6, v_toBind_614_);
v___x_618_ = l_Lean_mkConst(v_instDeclName_611_, v___x_616_);
v___x_619_ = l_Lean_Expr_app___override(v___x_618_, v_type_609_);
v___x_620_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_607_, v_inst_606_, v_inst_608_, v___x_619_);
v___x_621_ = lean_apply_4(v_toBind_614_, lean_box(0), lean_box(0), v___x_620_, v___f_617_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn(lean_object* v_m_622_, lean_object* v_inst_623_, lean_object* v_inst_624_, lean_object* v_inst_625_, lean_object* v_inst_626_, lean_object* v_type_627_, lean_object* v_u_628_, lean_object* v_instDeclName_629_, lean_object* v_declName_630_, lean_object* v_expectedInst_631_){
_start:
{
lean_object* v___x_632_; 
v___x_632_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_623_, v_inst_624_, v_inst_625_, v_inst_626_, v_type_627_, v_u_628_, v_instDeclName_629_, v_declName_630_, v_expectedInst_631_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__0(lean_object* v_inst_633_, lean_object* v_declName_634_, lean_object* v___x_635_, lean_object* v_type_636_, lean_object* v_inst_637_, lean_object* v_____r_638_){
_start:
{
lean_object* v_canonExpr_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v_canonExpr_639_ = lean_ctor_get(v_inst_633_, 0);
lean_inc(v_canonExpr_639_);
lean_dec_ref(v_inst_633_);
v___x_640_ = l_Lean_mkConst(v_declName_634_, v___x_635_);
lean_inc_ref_n(v_type_636_, 2);
v___x_641_ = l_Lean_mkApp4(v___x_640_, v_type_636_, v_type_636_, v_type_636_, v_inst_637_);
v___x_642_ = lean_apply_1(v_canonExpr_639_, v___x_641_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__1(lean_object* v_inst_643_, lean_object* v_declName_644_, lean_object* v___x_645_, lean_object* v_type_646_, lean_object* v_expectedInst_647_, lean_object* v_inst_648_, lean_object* v_toBind_649_, lean_object* v_inst_650_){
_start:
{
lean_object* v___f_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; 
lean_inc_ref(v_inst_650_);
lean_inc(v_declName_644_);
v___f_651_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_651_, 0, v_inst_643_);
lean_closure_set(v___f_651_, 1, v_declName_644_);
lean_closure_set(v___f_651_, 2, v___x_645_);
lean_closure_set(v___f_651_, 3, v_type_646_);
lean_closure_set(v___f_651_, 4, v_inst_650_);
v___x_652_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_652_, 0, v_declName_644_);
lean_closure_set(v___x_652_, 1, v_inst_650_);
lean_closure_set(v___x_652_, 2, v_expectedInst_647_);
v___x_653_ = lean_apply_2(v_inst_648_, lean_box(0), v___x_652_);
v___x_654_ = lean_apply_4(v_toBind_649_, lean_box(0), lean_box(0), v___x_653_, v___f_651_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(lean_object* v_inst_655_, lean_object* v_inst_656_, lean_object* v_inst_657_, lean_object* v_inst_658_, lean_object* v_type_659_, lean_object* v_u_660_, lean_object* v_instDeclName_661_, lean_object* v_declName_662_, lean_object* v_expectedInst_663_){
_start:
{
lean_object* v_toBind_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___f_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
v_toBind_664_ = lean_ctor_get(v_inst_657_, 1);
lean_inc_n(v_toBind_664_, 2);
v___x_665_ = lean_box(0);
lean_inc_n(v_u_660_, 2);
v___x_666_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_666_, 0, v_u_660_);
lean_ctor_set(v___x_666_, 1, v___x_665_);
v___x_667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_667_, 0, v_u_660_);
lean_ctor_set(v___x_667_, 1, v___x_666_);
v___x_668_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_668_, 0, v_u_660_);
lean_ctor_set(v___x_668_, 1, v___x_667_);
lean_inc_ref_n(v_type_659_, 3);
lean_inc_ref(v___x_668_);
lean_inc_ref(v_inst_658_);
v___f_669_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__1), 8, 7);
lean_closure_set(v___f_669_, 0, v_inst_658_);
lean_closure_set(v___f_669_, 1, v_declName_662_);
lean_closure_set(v___f_669_, 2, v___x_668_);
lean_closure_set(v___f_669_, 3, v_type_659_);
lean_closure_set(v___f_669_, 4, v_expectedInst_663_);
lean_closure_set(v___f_669_, 5, v_inst_655_);
lean_closure_set(v___f_669_, 6, v_toBind_664_);
v___x_670_ = l_Lean_mkConst(v_instDeclName_661_, v___x_668_);
v___x_671_ = l_Lean_mkApp3(v___x_670_, v_type_659_, v_type_659_, v_type_659_);
v___x_672_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_657_, v_inst_656_, v_inst_658_, v___x_671_);
v___x_673_ = lean_apply_4(v_toBind_664_, lean_box(0), lean_box(0), v___x_672_, v___f_669_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn(lean_object* v_m_674_, lean_object* v_inst_675_, lean_object* v_inst_676_, lean_object* v_inst_677_, lean_object* v_inst_678_, lean_object* v_type_679_, lean_object* v_u_680_, lean_object* v_instDeclName_681_, lean_object* v_declName_682_, lean_object* v_expectedInst_683_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_675_, v_inst_676_, v_inst_677_, v_inst_678_, v_type_679_, v_u_680_, v_instDeclName_681_, v_declName_682_, v_expectedInst_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__0(lean_object* v_inst_685_, lean_object* v___x_686_, lean_object* v___x_687_, lean_object* v_type_688_, lean_object* v___x_689_, lean_object* v_inst_690_, lean_object* v_____r_691_){
_start:
{
lean_object* v_canonExpr_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
v_canonExpr_692_ = lean_ctor_get(v_inst_685_, 0);
lean_inc(v_canonExpr_692_);
lean_dec_ref(v_inst_685_);
v___x_693_ = l_Lean_mkConst(v___x_686_, v___x_687_);
lean_inc_ref(v_type_688_);
v___x_694_ = l_Lean_mkApp4(v___x_693_, v_type_688_, v___x_689_, v_type_688_, v_inst_690_);
v___x_695_ = lean_apply_1(v_canonExpr_692_, v___x_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1(lean_object* v___x_705_, lean_object* v_type_706_, lean_object* v_semiringInst_707_, lean_object* v___x_708_, lean_object* v_inst_709_, lean_object* v___x_710_, lean_object* v___x_711_, lean_object* v_inst_712_, lean_object* v_toBind_713_, lean_object* v_inst_714_){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v_inst_x27_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___f_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_715_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3));
v___x_716_ = l_Lean_mkConst(v___x_715_, v___x_705_);
lean_inc_ref(v_type_706_);
v_inst_x27_717_ = l_Lean_mkAppB(v___x_716_, v_type_706_, v_semiringInst_707_);
v___x_718_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4));
v___x_719_ = l_Lean_Name_mkStr2(v___x_708_, v___x_718_);
lean_inc_ref(v_inst_714_);
lean_inc(v___x_719_);
v___f_720_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__0), 7, 6);
lean_closure_set(v___f_720_, 0, v_inst_709_);
lean_closure_set(v___f_720_, 1, v___x_719_);
lean_closure_set(v___f_720_, 2, v___x_710_);
lean_closure_set(v___f_720_, 3, v_type_706_);
lean_closure_set(v___f_720_, 4, v___x_711_);
lean_closure_set(v___f_720_, 5, v_inst_714_);
v___x_721_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_721_, 0, v___x_719_);
lean_closure_set(v___x_721_, 1, v_inst_714_);
lean_closure_set(v___x_721_, 2, v_inst_x27_717_);
v___x_722_ = lean_apply_2(v_inst_712_, lean_box(0), v___x_721_);
v___x_723_ = lean_apply_4(v_toBind_713_, lean_box(0), lean_box(0), v___x_722_, v___f_720_);
return v___x_723_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2(void){
_start:
{
lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_727_ = lean_unsigned_to_nat(0u);
v___x_728_ = l_Lean_Level_ofNat(v___x_727_);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(lean_object* v_inst_729_, lean_object* v_inst_730_, lean_object* v_inst_731_, lean_object* v_inst_732_, lean_object* v_u_733_, lean_object* v_type_734_, lean_object* v_semiringInst_735_){
_start:
{
lean_object* v_toBind_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___f_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v_toBind_736_ = lean_ctor_get(v_inst_731_, 1);
lean_inc_n(v_toBind_736_, 2);
v___x_737_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0));
v___x_738_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1));
v___x_739_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_740_ = lean_box(0);
lean_inc(v_u_733_);
v___x_741_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_741_, 0, v_u_733_);
lean_ctor_set(v___x_741_, 1, v___x_740_);
lean_inc_ref(v___x_741_);
v___x_742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_742_, 0, v___x_739_);
lean_ctor_set(v___x_742_, 1, v___x_741_);
v___x_743_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_743_, 0, v_u_733_);
lean_ctor_set(v___x_743_, 1, v___x_742_);
lean_inc_ref(v___x_743_);
v___x_744_ = l_Lean_mkConst(v___x_738_, v___x_743_);
v___x_745_ = l_Lean_Nat_mkType;
lean_inc_ref(v_inst_732_);
lean_inc_ref_n(v_type_734_, 2);
v___f_746_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1), 10, 9);
lean_closure_set(v___f_746_, 0, v___x_741_);
lean_closure_set(v___f_746_, 1, v_type_734_);
lean_closure_set(v___f_746_, 2, v_semiringInst_735_);
lean_closure_set(v___f_746_, 3, v___x_737_);
lean_closure_set(v___f_746_, 4, v_inst_732_);
lean_closure_set(v___f_746_, 5, v___x_743_);
lean_closure_set(v___f_746_, 6, v___x_745_);
lean_closure_set(v___f_746_, 7, v_inst_729_);
lean_closure_set(v___f_746_, 8, v_toBind_736_);
v___x_747_ = l_Lean_mkApp3(v___x_744_, v_type_734_, v___x_745_, v_type_734_);
v___x_748_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_731_, v_inst_730_, v_inst_732_, v___x_747_);
v___x_749_ = lean_apply_4(v_toBind_736_, lean_box(0), lean_box(0), v___x_748_, v___f_746_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn(lean_object* v_m_750_, lean_object* v_inst_751_, lean_object* v_inst_752_, lean_object* v_inst_753_, lean_object* v_inst_754_, lean_object* v_u_755_, lean_object* v_type_756_, lean_object* v_semiringInst_757_){
_start:
{
lean_object* v___x_758_; 
v___x_758_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_751_, v_inst_752_, v_inst_753_, v_inst_754_, v_u_755_, v_type_756_, v_semiringInst_757_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__0(lean_object* v___x_759_, lean_object* v___x_760_, lean_object* v___x_761_, lean_object* v_type_762_, lean_object* v_canonExpr_763_, lean_object* v_inst_764_){
_start:
{
lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_765_ = l_Lean_Name_mkStr2(v___x_759_, v___x_760_);
v___x_766_ = l_Lean_mkConst(v___x_765_, v___x_761_);
v___x_767_ = l_Lean_mkAppB(v___x_766_, v_type_762_, v_inst_764_);
v___x_768_ = lean_apply_1(v_canonExpr_763_, v___x_767_);
return v___x_768_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1(lean_object* v___f_769_, lean_object* v_inst_770_){
_start:
{
lean_object* v___x_771_; 
v___x_771_ = lean_apply_1(v___f_769_, v_inst_770_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3(lean_object* v_toPure_772_, lean_object* v_val_773_, lean_object* v_toBind_774_, lean_object* v___f_775_, lean_object* v_____r_776_){
_start:
{
lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_777_ = lean_apply_2(v_toPure_772_, lean_box(0), v_val_773_);
v___x_778_ = lean_apply_4(v_toBind_774_, lean_box(0), lean_box(0), v___x_777_, v___f_775_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__2(lean_object* v_toPure_779_, lean_object* v_inst_x27_780_, lean_object* v_toBind_781_, lean_object* v___f_782_, lean_object* v___f_783_, lean_object* v___x_784_, lean_object* v___x_785_, lean_object* v_inst_786_, lean_object* v_____do__lift_787_){
_start:
{
if (lean_obj_tag(v_____do__lift_787_) == 0)
{
lean_object* v___x_788_; lean_object* v___x_789_; 
lean_dec(v_inst_786_);
lean_dec_ref(v___x_785_);
lean_dec_ref(v___x_784_);
lean_dec(v___f_783_);
v___x_788_ = lean_apply_2(v_toPure_779_, lean_box(0), v_inst_x27_780_);
v___x_789_ = lean_apply_4(v_toBind_781_, lean_box(0), lean_box(0), v___x_788_, v___f_782_);
return v___x_789_;
}
else
{
lean_object* v_val_790_; lean_object* v___f_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
lean_dec(v___f_782_);
v_val_790_ = lean_ctor_get(v_____do__lift_787_, 0);
lean_inc_n(v_val_790_, 2);
lean_dec_ref_known(v_____do__lift_787_, 1);
lean_inc(v_toBind_781_);
v___f_791_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_791_, 0, v_toPure_779_);
lean_closure_set(v___f_791_, 1, v_val_790_);
lean_closure_set(v___f_791_, 2, v_toBind_781_);
lean_closure_set(v___f_791_, 3, v___f_783_);
v___x_792_ = l_Lean_Name_mkStr2(v___x_784_, v___x_785_);
v___x_793_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_793_, 0, v___x_792_);
lean_closure_set(v___x_793_, 1, v_val_790_);
lean_closure_set(v___x_793_, 2, v_inst_x27_780_);
v___x_794_ = lean_apply_2(v_inst_786_, lean_box(0), v___x_793_);
v___x_795_ = lean_apply_4(v_toBind_781_, lean_box(0), lean_box(0), v___x_794_, v___f_791_);
return v___x_795_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(lean_object* v_inst_805_, lean_object* v_inst_806_, lean_object* v_inst_807_, lean_object* v_u_808_, lean_object* v_type_809_, lean_object* v_semiringInst_810_){
_start:
{
lean_object* v_toApplicative_811_; lean_object* v_toBind_812_; lean_object* v_canonExpr_813_; lean_object* v_synthInstance_x3f_814_; lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_836_; 
v_toApplicative_811_ = lean_ctor_get(v_inst_806_, 0);
lean_inc_ref(v_toApplicative_811_);
v_toBind_812_ = lean_ctor_get(v_inst_806_, 1);
lean_inc(v_toBind_812_);
lean_dec_ref(v_inst_806_);
v_canonExpr_813_ = lean_ctor_get(v_inst_807_, 0);
v_synthInstance_x3f_814_ = lean_ctor_get(v_inst_807_, 1);
v_isSharedCheck_836_ = !lean_is_exclusive(v_inst_807_);
if (v_isSharedCheck_836_ == 0)
{
v___x_816_ = v_inst_807_;
v_isShared_817_ = v_isSharedCheck_836_;
goto v_resetjp_815_;
}
else
{
lean_inc(v_synthInstance_x3f_814_);
lean_inc(v_canonExpr_813_);
lean_dec(v_inst_807_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_836_;
goto v_resetjp_815_;
}
v_resetjp_815_:
{
lean_object* v_toPure_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_823_; 
v_toPure_818_ = lean_ctor_get(v_toApplicative_811_, 1);
lean_inc(v_toPure_818_);
lean_dec_ref(v_toApplicative_811_);
v___x_819_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__0));
v___x_820_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1));
v___x_821_ = lean_box(0);
if (v_isShared_817_ == 0)
{
lean_ctor_set_tag(v___x_816_, 1);
lean_ctor_set(v___x_816_, 1, v___x_821_);
lean_ctor_set(v___x_816_, 0, v_u_808_);
v___x_823_ = v___x_816_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v_u_808_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v___x_821_);
v___x_823_ = v_reuseFailAlloc_835_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
lean_object* v___x_824_; lean_object* v_inst_x27_825_; lean_object* v___x_826_; lean_object* v___f_827_; lean_object* v___f_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v_instType_831_; lean_object* v___x_832_; lean_object* v___f_833_; lean_object* v___x_834_; 
lean_inc_ref_n(v___x_823_, 2);
v___x_824_ = l_Lean_mkConst(v___x_820_, v___x_823_);
lean_inc_ref_n(v_type_809_, 2);
v_inst_x27_825_ = l_Lean_mkAppB(v___x_824_, v_type_809_, v_semiringInst_810_);
v___x_826_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__2));
v___f_827_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_827_, 0, v___x_826_);
lean_closure_set(v___f_827_, 1, v___x_819_);
lean_closure_set(v___f_827_, 2, v___x_823_);
lean_closure_set(v___f_827_, 3, v_type_809_);
lean_closure_set(v___f_827_, 4, v_canonExpr_813_);
v___f_828_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_828_, 0, v___f_827_);
v___x_829_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__3));
v___x_830_ = l_Lean_mkConst(v___x_829_, v___x_823_);
v_instType_831_ = l_Lean_Expr_app___override(v___x_830_, v_type_809_);
v___x_832_ = lean_apply_1(v_synthInstance_x3f_814_, v_instType_831_);
lean_inc_ref(v___f_828_);
lean_inc(v_toBind_812_);
v___f_833_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__2), 9, 8);
lean_closure_set(v___f_833_, 0, v_toPure_818_);
lean_closure_set(v___f_833_, 1, v_inst_x27_825_);
lean_closure_set(v___f_833_, 2, v_toBind_812_);
lean_closure_set(v___f_833_, 3, v___f_828_);
lean_closure_set(v___f_833_, 4, v___f_828_);
lean_closure_set(v___f_833_, 5, v___x_826_);
lean_closure_set(v___f_833_, 6, v___x_819_);
lean_closure_set(v___f_833_, 7, v_inst_805_);
v___x_834_ = lean_apply_4(v_toBind_812_, lean_box(0), lean_box(0), v___x_832_, v___f_833_);
return v___x_834_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn(lean_object* v_m_837_, lean_object* v_inst_838_, lean_object* v_inst_839_, lean_object* v_inst_840_, lean_object* v_u_841_, lean_object* v_type_842_, lean_object* v_semiringInst_843_){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_838_, v_inst_839_, v_inst_840_, v_u_841_, v_type_842_, v_semiringInst_843_);
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0(lean_object* v___x_846_, lean_object* v___x_847_, lean_object* v_scalar_848_, lean_object* v_type_849_, lean_object* v_canonExpr_850_, lean_object* v_inst_851_){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_852_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0));
v___x_853_ = l_Lean_Name_mkStr2(v___x_846_, v___x_852_);
v___x_854_ = l_Lean_mkConst(v___x_853_, v___x_847_);
lean_inc_ref(v_type_849_);
v___x_855_ = l_Lean_mkApp4(v___x_854_, v_scalar_848_, v_type_849_, v_type_849_, v_inst_851_);
v___x_856_ = lean_apply_1(v_canonExpr_850_, v___x_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__4(lean_object* v_toPure_857_, lean_object* v_inst_x27_858_, lean_object* v_toBind_859_, lean_object* v___f_860_, lean_object* v___f_861_, lean_object* v___x_862_, lean_object* v_inst_863_, lean_object* v_____do__lift_864_){
_start:
{
if (lean_obj_tag(v_____do__lift_864_) == 0)
{
lean_object* v___x_865_; lean_object* v___x_866_; 
lean_dec(v_inst_863_);
lean_dec_ref(v___x_862_);
lean_dec(v___f_861_);
v___x_865_ = lean_apply_2(v_toPure_857_, lean_box(0), v_inst_x27_858_);
v___x_866_ = lean_apply_4(v_toBind_859_, lean_box(0), lean_box(0), v___x_865_, v___f_860_);
return v___x_866_;
}
else
{
lean_object* v_val_867_; lean_object* v___f_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; 
lean_dec(v___f_860_);
v_val_867_ = lean_ctor_get(v_____do__lift_864_, 0);
lean_inc_n(v_val_867_, 2);
lean_dec_ref_known(v_____do__lift_864_, 1);
lean_inc(v_toBind_859_);
v___f_868_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_868_, 0, v_toPure_857_);
lean_closure_set(v___f_868_, 1, v_val_867_);
lean_closure_set(v___f_868_, 2, v_toBind_859_);
lean_closure_set(v___f_868_, 3, v___f_861_);
v___x_869_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0));
v___x_870_ = l_Lean_Name_mkStr2(v___x_862_, v___x_869_);
v___x_871_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_871_, 0, v___x_870_);
lean_closure_set(v___x_871_, 1, v_val_867_);
lean_closure_set(v___x_871_, 2, v_inst_x27_858_);
v___x_872_ = lean_apply_2(v_inst_863_, lean_box(0), v___x_871_);
v___x_873_ = lean_apply_4(v_toBind_859_, lean_box(0), lean_box(0), v___x_872_, v___f_868_);
return v___x_873_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(lean_object* v_inst_880_, lean_object* v_inst_881_, lean_object* v_inst_882_, lean_object* v_u_883_, lean_object* v_type_884_, lean_object* v_scalar_885_, lean_object* v_expectedSMulInst_886_){
_start:
{
lean_object* v_toApplicative_887_; lean_object* v_toBind_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_921_; 
v_toApplicative_887_ = lean_ctor_get(v_inst_881_, 0);
v_toBind_888_ = lean_ctor_get(v_inst_881_, 1);
v_isSharedCheck_921_ = !lean_is_exclusive(v_inst_881_);
if (v_isSharedCheck_921_ == 0)
{
v___x_890_ = v_inst_881_;
v_isShared_891_ = v_isSharedCheck_921_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_toBind_888_);
lean_inc(v_toApplicative_887_);
lean_dec(v_inst_881_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_921_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v_canonExpr_892_; lean_object* v_synthInstance_x3f_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_920_; 
v_canonExpr_892_ = lean_ctor_get(v_inst_882_, 0);
v_synthInstance_x3f_893_ = lean_ctor_get(v_inst_882_, 1);
v_isSharedCheck_920_ = !lean_is_exclusive(v_inst_882_);
if (v_isSharedCheck_920_ == 0)
{
v___x_895_ = v_inst_882_;
v_isShared_896_ = v_isSharedCheck_920_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_synthInstance_x3f_893_);
lean_inc(v_canonExpr_892_);
lean_dec(v_inst_882_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_920_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_901_; 
v___x_897_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__1));
v___x_898_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_899_ = lean_box(0);
lean_inc(v_u_883_);
if (v_isShared_896_ == 0)
{
lean_ctor_set_tag(v___x_895_, 1);
lean_ctor_set(v___x_895_, 1, v___x_899_);
lean_ctor_set(v___x_895_, 0, v_u_883_);
v___x_901_ = v___x_895_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_u_883_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v___x_899_);
v___x_901_ = v_reuseFailAlloc_919_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
lean_object* v___x_903_; 
lean_inc_ref(v___x_901_);
if (v_isShared_891_ == 0)
{
lean_ctor_set_tag(v___x_890_, 1);
lean_ctor_set(v___x_890_, 1, v___x_901_);
lean_ctor_set(v___x_890_, 0, v___x_898_);
v___x_903_ = v___x_890_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v___x_898_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v___x_901_);
v___x_903_ = v_reuseFailAlloc_918_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
lean_object* v___x_904_; lean_object* v_inst_x27_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v_toPure_912_; lean_object* v___f_913_; lean_object* v___f_914_; lean_object* v___x_915_; lean_object* v___f_916_; lean_object* v___x_917_; 
v___x_904_ = l_Lean_mkConst(v___x_897_, v___x_903_);
lean_inc_ref_n(v_type_884_, 3);
lean_inc_ref_n(v_scalar_885_, 2);
v_inst_x27_905_ = l_Lean_mkApp3(v___x_904_, v_scalar_885_, v_type_884_, v_expectedSMulInst_886_);
v___x_906_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__2));
v___x_907_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__3));
v___x_908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_908_, 0, v_u_883_);
lean_ctor_set(v___x_908_, 1, v___x_901_);
v___x_909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_909_, 0, v___x_898_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
lean_inc_ref(v___x_909_);
v___x_910_ = l_Lean_mkConst(v___x_907_, v___x_909_);
v___x_911_ = l_Lean_mkApp3(v___x_910_, v_scalar_885_, v_type_884_, v_type_884_);
v_toPure_912_ = lean_ctor_get(v_toApplicative_887_, 1);
lean_inc(v_toPure_912_);
lean_dec_ref(v_toApplicative_887_);
v___f_913_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_913_, 0, v___x_906_);
lean_closure_set(v___f_913_, 1, v___x_909_);
lean_closure_set(v___f_913_, 2, v_scalar_885_);
lean_closure_set(v___f_913_, 3, v_type_884_);
lean_closure_set(v___f_913_, 4, v_canonExpr_892_);
v___f_914_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_914_, 0, v___f_913_);
v___x_915_ = lean_apply_1(v_synthInstance_x3f_893_, v___x_911_);
lean_inc_ref(v___f_914_);
lean_inc(v_toBind_888_);
v___f_916_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__4), 8, 7);
lean_closure_set(v___f_916_, 0, v_toPure_912_);
lean_closure_set(v___f_916_, 1, v_inst_x27_905_);
lean_closure_set(v___f_916_, 2, v_toBind_888_);
lean_closure_set(v___f_916_, 3, v___f_914_);
lean_closure_set(v___f_916_, 4, v___f_914_);
lean_closure_set(v___f_916_, 5, v___x_906_);
lean_closure_set(v___f_916_, 6, v_inst_880_);
v___x_917_ = lean_apply_4(v_toBind_888_, lean_box(0), lean_box(0), v___x_915_, v___f_916_);
return v___x_917_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn(lean_object* v_m_922_, lean_object* v_inst_923_, lean_object* v_inst_924_, lean_object* v_inst_925_, lean_object* v_u_926_, lean_object* v_type_927_, lean_object* v_scalar_928_, lean_object* v_expectedSMulInst_929_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_923_, v_inst_924_, v_inst_925_, v_u_926_, v_type_927_, v_scalar_928_, v_expectedSMulInst_929_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0(lean_object* v_subFn_931_, lean_object* v_negFn_932_, lean_object* v___x_933_, lean_object* v_type_934_, lean_object* v_u_935_, uint8_t v_integers_936_, lean_object* v_inst_937_, lean_object* v_addFn_938_, lean_object* v_natSMulFn_939_, lean_object* v_zeroNum_940_, lean_object* v_zeroFn_941_, lean_object* v_toPure_942_, lean_object* v_intSMulFn_943_){
_start:
{
lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_944_, 0, v_subFn_931_);
v___x_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_945_, 0, v_negFn_932_);
v___x_946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_946_, 0, v_intSMulFn_943_);
v___x_947_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v___x_947_, 0, v___x_933_);
lean_ctor_set(v___x_947_, 1, v_type_934_);
lean_ctor_set(v___x_947_, 2, v_u_935_);
lean_ctor_set(v___x_947_, 3, v_inst_937_);
lean_ctor_set(v___x_947_, 4, v_addFn_938_);
lean_ctor_set(v___x_947_, 5, v_natSMulFn_939_);
lean_ctor_set(v___x_947_, 6, v_zeroNum_940_);
lean_ctor_set(v___x_947_, 7, v_zeroFn_941_);
lean_ctor_set(v___x_947_, 8, v___x_944_);
lean_ctor_set(v___x_947_, 9, v___x_945_);
lean_ctor_set(v___x_947_, 10, v___x_946_);
lean_ctor_set_uint8(v___x_947_, sizeof(void*)*11, v_integers_936_);
v___x_948_ = lean_apply_2(v_toPure_942_, lean_box(0), v___x_947_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0___boxed(lean_object* v_subFn_949_, lean_object* v_negFn_950_, lean_object* v___x_951_, lean_object* v_type_952_, lean_object* v_u_953_, lean_object* v_integers_954_, lean_object* v_inst_955_, lean_object* v_addFn_956_, lean_object* v_natSMulFn_957_, lean_object* v_zeroNum_958_, lean_object* v_zeroFn_959_, lean_object* v_toPure_960_, lean_object* v_intSMulFn_961_){
_start:
{
uint8_t v_integers_boxed_962_; lean_object* v_res_963_; 
v_integers_boxed_962_ = lean_unbox(v_integers_954_);
v_res_963_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0(v_subFn_949_, v_negFn_950_, v___x_951_, v_type_952_, v_u_953_, v_integers_boxed_962_, v_inst_955_, v_addFn_956_, v_natSMulFn_957_, v_zeroNum_958_, v_zeroFn_959_, v_toPure_960_, v_intSMulFn_961_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1(lean_object* v_subFn_965_, lean_object* v___x_966_, lean_object* v_type_967_, lean_object* v_u_968_, uint8_t v_integers_969_, lean_object* v_inst_970_, lean_object* v_addFn_971_, lean_object* v_natSMulFn_972_, lean_object* v_zeroNum_973_, lean_object* v_zeroFn_974_, lean_object* v_toPure_975_, lean_object* v___x_976_, lean_object* v___x_977_, lean_object* v___x_978_, lean_object* v___x_979_, lean_object* v_inst_980_, lean_object* v_inst_981_, lean_object* v_inst_982_, lean_object* v_toBind_983_, lean_object* v_negFn_984_){
_start:
{
lean_object* v___x_985_; lean_object* v___f_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_985_ = lean_box(v_integers_969_);
lean_inc_ref(v_inst_970_);
lean_inc(v_u_968_);
lean_inc_ref_n(v_type_967_, 2);
v___f_986_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0___boxed), 13, 12);
lean_closure_set(v___f_986_, 0, v_subFn_965_);
lean_closure_set(v___f_986_, 1, v_negFn_984_);
lean_closure_set(v___f_986_, 2, v___x_966_);
lean_closure_set(v___f_986_, 3, v_type_967_);
lean_closure_set(v___f_986_, 4, v_u_968_);
lean_closure_set(v___f_986_, 5, v___x_985_);
lean_closure_set(v___f_986_, 6, v_inst_970_);
lean_closure_set(v___f_986_, 7, v_addFn_971_);
lean_closure_set(v___f_986_, 8, v_natSMulFn_972_);
lean_closure_set(v___f_986_, 9, v_zeroNum_973_);
lean_closure_set(v___f_986_, 10, v_zeroFn_974_);
lean_closure_set(v___f_986_, 11, v_toPure_975_);
v___x_987_ = l_Lean_Int_mkType;
v___x_988_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___closed__0));
v___x_989_ = l_Lean_Name_mkStr4(v___x_976_, v___x_977_, v___x_978_, v___x_988_);
v___x_990_ = l_Lean_mkConst(v___x_989_, v___x_979_);
v___x_991_ = l_Lean_mkAppB(v___x_990_, v_type_967_, v_inst_970_);
v___x_992_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_980_, v_inst_981_, v_inst_982_, v_u_968_, v_type_967_, v___x_987_, v___x_991_);
v___x_993_ = lean_apply_4(v_toBind_983_, lean_box(0), lean_box(0), v___x_992_, v___f_986_);
return v___x_993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___boxed(lean_object** _args){
lean_object* v_subFn_994_ = _args[0];
lean_object* v___x_995_ = _args[1];
lean_object* v_type_996_ = _args[2];
lean_object* v_u_997_ = _args[3];
lean_object* v_integers_998_ = _args[4];
lean_object* v_inst_999_ = _args[5];
lean_object* v_addFn_1000_ = _args[6];
lean_object* v_natSMulFn_1001_ = _args[7];
lean_object* v_zeroNum_1002_ = _args[8];
lean_object* v_zeroFn_1003_ = _args[9];
lean_object* v_toPure_1004_ = _args[10];
lean_object* v___x_1005_ = _args[11];
lean_object* v___x_1006_ = _args[12];
lean_object* v___x_1007_ = _args[13];
lean_object* v___x_1008_ = _args[14];
lean_object* v_inst_1009_ = _args[15];
lean_object* v_inst_1010_ = _args[16];
lean_object* v_inst_1011_ = _args[17];
lean_object* v_toBind_1012_ = _args[18];
lean_object* v_negFn_1013_ = _args[19];
_start:
{
uint8_t v_integers_boxed_1014_; lean_object* v_res_1015_; 
v_integers_boxed_1014_ = lean_unbox(v_integers_998_);
v_res_1015_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1(v_subFn_994_, v___x_995_, v_type_996_, v_u_997_, v_integers_boxed_1014_, v_inst_999_, v_addFn_1000_, v_natSMulFn_1001_, v_zeroNum_1002_, v_zeroFn_1003_, v_toPure_1004_, v___x_1005_, v___x_1006_, v___x_1007_, v___x_1008_, v_inst_1009_, v_inst_1010_, v_inst_1011_, v_toBind_1012_, v_negFn_1013_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2(lean_object* v___x_1024_, lean_object* v_type_1025_, lean_object* v_u_1026_, uint8_t v_integers_1027_, lean_object* v_inst_1028_, lean_object* v_addFn_1029_, lean_object* v_natSMulFn_1030_, lean_object* v_zeroNum_1031_, lean_object* v_zeroFn_1032_, lean_object* v_toPure_1033_, lean_object* v___x_1034_, lean_object* v___x_1035_, lean_object* v___x_1036_, lean_object* v___x_1037_, lean_object* v_inst_1038_, lean_object* v_inst_1039_, lean_object* v_inst_1040_, lean_object* v_toBind_1041_, lean_object* v___x_1042_, lean_object* v_group_1043_, lean_object* v_inst_1044_, lean_object* v_subFn_1045_){
_start:
{
lean_object* v___x_1046_; lean_object* v___f_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; 
v___x_1046_ = lean_box(v_integers_1027_);
lean_inc(v_toBind_1041_);
lean_inc_ref(v_inst_1040_);
lean_inc_ref(v_inst_1039_);
lean_inc(v_inst_1038_);
lean_inc(v___x_1037_);
lean_inc_ref(v___x_1035_);
lean_inc_ref(v___x_1034_);
lean_inc(v_u_1026_);
lean_inc_ref_n(v_type_1025_, 2);
v___f_1047_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___boxed), 20, 19);
lean_closure_set(v___f_1047_, 0, v_subFn_1045_);
lean_closure_set(v___f_1047_, 1, v___x_1024_);
lean_closure_set(v___f_1047_, 2, v_type_1025_);
lean_closure_set(v___f_1047_, 3, v_u_1026_);
lean_closure_set(v___f_1047_, 4, v___x_1046_);
lean_closure_set(v___f_1047_, 5, v_inst_1028_);
lean_closure_set(v___f_1047_, 6, v_addFn_1029_);
lean_closure_set(v___f_1047_, 7, v_natSMulFn_1030_);
lean_closure_set(v___f_1047_, 8, v_zeroNum_1031_);
lean_closure_set(v___f_1047_, 9, v_zeroFn_1032_);
lean_closure_set(v___f_1047_, 10, v_toPure_1033_);
lean_closure_set(v___f_1047_, 11, v___x_1034_);
lean_closure_set(v___f_1047_, 12, v___x_1035_);
lean_closure_set(v___f_1047_, 13, v___x_1036_);
lean_closure_set(v___f_1047_, 14, v___x_1037_);
lean_closure_set(v___f_1047_, 15, v_inst_1038_);
lean_closure_set(v___f_1047_, 16, v_inst_1039_);
lean_closure_set(v___f_1047_, 17, v_inst_1040_);
lean_closure_set(v___f_1047_, 18, v_toBind_1041_);
v___x_1048_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1));
v___x_1049_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3));
v___x_1050_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__4));
v___x_1051_ = l_Lean_Name_mkStr4(v___x_1034_, v___x_1035_, v___x_1042_, v___x_1050_);
v___x_1052_ = l_Lean_mkConst(v___x_1051_, v___x_1037_);
v___x_1053_ = l_Lean_mkAppB(v___x_1052_, v_type_1025_, v_group_1043_);
v___x_1054_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_1038_, v_inst_1044_, v_inst_1039_, v_inst_1040_, v_type_1025_, v_u_1026_, v___x_1048_, v___x_1049_, v___x_1053_);
v___x_1055_ = lean_apply_4(v_toBind_1041_, lean_box(0), lean_box(0), v___x_1054_, v___f_1047_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_1056_ = _args[0];
lean_object* v_type_1057_ = _args[1];
lean_object* v_u_1058_ = _args[2];
lean_object* v_integers_1059_ = _args[3];
lean_object* v_inst_1060_ = _args[4];
lean_object* v_addFn_1061_ = _args[5];
lean_object* v_natSMulFn_1062_ = _args[6];
lean_object* v_zeroNum_1063_ = _args[7];
lean_object* v_zeroFn_1064_ = _args[8];
lean_object* v_toPure_1065_ = _args[9];
lean_object* v___x_1066_ = _args[10];
lean_object* v___x_1067_ = _args[11];
lean_object* v___x_1068_ = _args[12];
lean_object* v___x_1069_ = _args[13];
lean_object* v_inst_1070_ = _args[14];
lean_object* v_inst_1071_ = _args[15];
lean_object* v_inst_1072_ = _args[16];
lean_object* v_toBind_1073_ = _args[17];
lean_object* v___x_1074_ = _args[18];
lean_object* v_group_1075_ = _args[19];
lean_object* v_inst_1076_ = _args[20];
lean_object* v_subFn_1077_ = _args[21];
_start:
{
uint8_t v_integers_boxed_1078_; lean_object* v_res_1079_; 
v_integers_boxed_1078_ = lean_unbox(v_integers_1059_);
v_res_1079_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2(v___x_1056_, v_type_1057_, v_u_1058_, v_integers_boxed_1078_, v_inst_1060_, v_addFn_1061_, v_natSMulFn_1062_, v_zeroNum_1063_, v_zeroFn_1064_, v_toPure_1065_, v___x_1066_, v___x_1067_, v___x_1068_, v___x_1069_, v_inst_1070_, v_inst_1071_, v_inst_1072_, v_toBind_1073_, v___x_1074_, v_group_1075_, v_inst_1076_, v_subFn_1077_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3(lean_object* v___x_1094_, lean_object* v_type_1095_, lean_object* v_u_1096_, uint8_t v_integers_1097_, lean_object* v_inst_1098_, lean_object* v_addFn_1099_, lean_object* v_natSMulFn_1100_, lean_object* v_zeroFn_1101_, lean_object* v_toPure_1102_, lean_object* v___x_1103_, lean_object* v___x_1104_, lean_object* v___x_1105_, lean_object* v_inst_1106_, lean_object* v_inst_1107_, lean_object* v_inst_1108_, lean_object* v_toBind_1109_, lean_object* v_inst_1110_, lean_object* v_zeroNum_1111_){
_start:
{
lean_object* v___x_1112_; lean_object* v_mod_1113_; 
v___x_1112_ = lean_box(0);
lean_inc_ref(v_zeroFn_1101_);
lean_inc_ref(v_zeroNum_1111_);
lean_inc_ref(v_natSMulFn_1100_);
lean_inc_ref(v_addFn_1099_);
lean_inc_ref(v_inst_1098_);
lean_inc(v_u_1096_);
lean_inc_ref(v_type_1095_);
lean_inc(v___x_1094_);
v_mod_1113_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v_mod_1113_, 0, v___x_1094_);
lean_ctor_set(v_mod_1113_, 1, v_type_1095_);
lean_ctor_set(v_mod_1113_, 2, v_u_1096_);
lean_ctor_set(v_mod_1113_, 3, v_inst_1098_);
lean_ctor_set(v_mod_1113_, 4, v_addFn_1099_);
lean_ctor_set(v_mod_1113_, 5, v_natSMulFn_1100_);
lean_ctor_set(v_mod_1113_, 6, v_zeroNum_1111_);
lean_ctor_set(v_mod_1113_, 7, v_zeroFn_1101_);
lean_ctor_set(v_mod_1113_, 8, v___x_1112_);
lean_ctor_set(v_mod_1113_, 9, v___x_1112_);
lean_ctor_set(v_mod_1113_, 10, v___x_1112_);
lean_ctor_set_uint8(v_mod_1113_, sizeof(void*)*11, v_integers_1097_);
if (v_integers_1097_ == 0)
{
lean_object* v___x_1114_; 
lean_dec_ref(v_zeroNum_1111_);
lean_dec_ref(v_inst_1110_);
lean_dec(v_toBind_1109_);
lean_dec_ref(v_inst_1108_);
lean_dec_ref(v_inst_1107_);
lean_dec(v_inst_1106_);
lean_dec(v___x_1105_);
lean_dec_ref(v___x_1104_);
lean_dec_ref(v___x_1103_);
lean_dec_ref(v_zeroFn_1101_);
lean_dec_ref(v_natSMulFn_1100_);
lean_dec_ref(v_addFn_1099_);
lean_dec_ref(v_inst_1098_);
lean_dec(v_u_1096_);
lean_dec_ref(v_type_1095_);
lean_dec(v___x_1094_);
v___x_1114_ = lean_apply_2(v_toPure_1102_, lean_box(0), v_mod_1113_);
return v___x_1114_;
}
else
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v_group_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___f_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
lean_dec_ref_known(v_mod_1113_, 11);
v___x_1115_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__0));
v___x_1116_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__1));
lean_inc_ref_n(v___x_1104_, 2);
lean_inc_ref_n(v___x_1103_, 2);
v___x_1117_ = l_Lean_Name_mkStr4(v___x_1103_, v___x_1104_, v___x_1115_, v___x_1116_);
lean_inc_n(v___x_1105_, 3);
v___x_1118_ = l_Lean_mkConst(v___x_1117_, v___x_1105_);
lean_inc_ref(v_inst_1098_);
lean_inc_ref_n(v_type_1095_, 4);
v_group_1119_ = l_Lean_mkAppB(v___x_1118_, v_type_1095_, v_inst_1098_);
v___x_1120_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3));
v___x_1121_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5));
v___x_1122_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7));
v___x_1123_ = l_Lean_mkConst(v___x_1122_, v___x_1105_);
v___x_1124_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__8));
v___x_1125_ = lean_box(v_integers_1097_);
lean_inc_ref(v_inst_1110_);
lean_inc_ref(v_group_1119_);
lean_inc(v_toBind_1109_);
lean_inc_ref(v_inst_1108_);
lean_inc_ref(v_inst_1107_);
lean_inc(v_inst_1106_);
lean_inc(v_u_1096_);
v___f_1126_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___boxed), 22, 21);
lean_closure_set(v___f_1126_, 0, v___x_1094_);
lean_closure_set(v___f_1126_, 1, v_type_1095_);
lean_closure_set(v___f_1126_, 2, v_u_1096_);
lean_closure_set(v___f_1126_, 3, v___x_1125_);
lean_closure_set(v___f_1126_, 4, v_inst_1098_);
lean_closure_set(v___f_1126_, 5, v_addFn_1099_);
lean_closure_set(v___f_1126_, 6, v_natSMulFn_1100_);
lean_closure_set(v___f_1126_, 7, v_zeroNum_1111_);
lean_closure_set(v___f_1126_, 8, v_zeroFn_1101_);
lean_closure_set(v___f_1126_, 9, v_toPure_1102_);
lean_closure_set(v___f_1126_, 10, v___x_1103_);
lean_closure_set(v___f_1126_, 11, v___x_1104_);
lean_closure_set(v___f_1126_, 12, v___x_1115_);
lean_closure_set(v___f_1126_, 13, v___x_1105_);
lean_closure_set(v___f_1126_, 14, v_inst_1106_);
lean_closure_set(v___f_1126_, 15, v_inst_1107_);
lean_closure_set(v___f_1126_, 16, v_inst_1108_);
lean_closure_set(v___f_1126_, 17, v_toBind_1109_);
lean_closure_set(v___f_1126_, 18, v___x_1124_);
lean_closure_set(v___f_1126_, 19, v_group_1119_);
lean_closure_set(v___f_1126_, 20, v_inst_1110_);
v___x_1127_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__9));
v___x_1128_ = l_Lean_Name_mkStr4(v___x_1103_, v___x_1104_, v___x_1124_, v___x_1127_);
v___x_1129_ = l_Lean_mkConst(v___x_1128_, v___x_1105_);
v___x_1130_ = l_Lean_mkAppB(v___x_1129_, v_type_1095_, v_group_1119_);
v___x_1131_ = l_Lean_mkAppB(v___x_1123_, v_type_1095_, v___x_1130_);
v___x_1132_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1106_, v_inst_1110_, v_inst_1107_, v_inst_1108_, v_type_1095_, v_u_1096_, v___x_1120_, v___x_1121_, v___x_1131_);
v___x_1133_ = lean_apply_4(v_toBind_1109_, lean_box(0), lean_box(0), v___x_1132_, v___f_1126_);
return v___x_1133_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_1134_ = _args[0];
lean_object* v_type_1135_ = _args[1];
lean_object* v_u_1136_ = _args[2];
lean_object* v_integers_1137_ = _args[3];
lean_object* v_inst_1138_ = _args[4];
lean_object* v_addFn_1139_ = _args[5];
lean_object* v_natSMulFn_1140_ = _args[6];
lean_object* v_zeroFn_1141_ = _args[7];
lean_object* v_toPure_1142_ = _args[8];
lean_object* v___x_1143_ = _args[9];
lean_object* v___x_1144_ = _args[10];
lean_object* v___x_1145_ = _args[11];
lean_object* v_inst_1146_ = _args[12];
lean_object* v_inst_1147_ = _args[13];
lean_object* v_inst_1148_ = _args[14];
lean_object* v_toBind_1149_ = _args[15];
lean_object* v_inst_1150_ = _args[16];
lean_object* v_zeroNum_1151_ = _args[17];
_start:
{
uint8_t v_integers_boxed_1152_; lean_object* v_res_1153_; 
v_integers_boxed_1152_ = lean_unbox(v_integers_1137_);
v_res_1153_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3(v___x_1134_, v_type_1135_, v_u_1136_, v_integers_boxed_1152_, v_inst_1138_, v_addFn_1139_, v_natSMulFn_1140_, v_zeroFn_1141_, v_toPure_1142_, v___x_1143_, v___x_1144_, v___x_1145_, v_inst_1146_, v_inst_1147_, v_inst_1148_, v_toBind_1149_, v_inst_1150_, v_zeroNum_1151_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4(lean_object* v___x_1155_, lean_object* v___x_1156_, lean_object* v_type_1157_, lean_object* v___x_1158_, lean_object* v_canonExpr_1159_, lean_object* v_toBind_1160_, lean_object* v___f_1161_, lean_object* v_ofNatInst_1162_){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1163_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0));
v___x_1164_ = l_Lean_Name_mkStr2(v___x_1155_, v___x_1163_);
v___x_1165_ = l_Lean_mkConst(v___x_1164_, v___x_1156_);
v___x_1166_ = l_Lean_mkApp3(v___x_1165_, v_type_1157_, v___x_1158_, v_ofNatInst_1162_);
v___x_1167_ = lean_apply_1(v_canonExpr_1159_, v___x_1166_);
v___x_1168_ = lean_apply_4(v_toBind_1160_, lean_box(0), lean_box(0), v___x_1167_, v___f_1161_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__5(lean_object* v___f_1169_, lean_object* v_ofNatInst_1170_){
_start:
{
lean_object* v___x_1171_; 
v___x_1171_ = lean_apply_1(v___f_1169_, v_ofNatInst_1170_);
return v___x_1171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__8(lean_object* v_toPure_1172_, lean_object* v_ofNatInst_x27_1173_, lean_object* v_toBind_1174_, lean_object* v___f_1175_, lean_object* v___f_1176_, lean_object* v___x_1177_, lean_object* v_inst_1178_, lean_object* v_____do__lift_1179_){
_start:
{
if (lean_obj_tag(v_____do__lift_1179_) == 0)
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
lean_dec(v_inst_1178_);
lean_dec_ref(v___x_1177_);
lean_dec(v___f_1176_);
v___x_1180_ = lean_apply_2(v_toPure_1172_, lean_box(0), v_ofNatInst_x27_1173_);
v___x_1181_ = lean_apply_4(v_toBind_1174_, lean_box(0), lean_box(0), v___x_1180_, v___f_1175_);
return v___x_1181_;
}
else
{
lean_object* v_val_1182_; lean_object* v___f_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; 
lean_dec(v___f_1175_);
v_val_1182_ = lean_ctor_get(v_____do__lift_1179_, 0);
lean_inc_n(v_val_1182_, 2);
lean_dec_ref_known(v_____do__lift_1179_, 1);
lean_inc(v_toBind_1174_);
v___f_1183_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1183_, 0, v_toPure_1172_);
lean_closure_set(v___f_1183_, 1, v_val_1182_);
lean_closure_set(v___f_1183_, 2, v_toBind_1174_);
lean_closure_set(v___f_1183_, 3, v___f_1176_);
v___x_1184_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0));
v___x_1185_ = l_Lean_Name_mkStr2(v___x_1177_, v___x_1184_);
v___x_1186_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_1186_, 0, v___x_1185_);
lean_closure_set(v___x_1186_, 1, v_val_1182_);
lean_closure_set(v___x_1186_, 2, v_ofNatInst_x27_1173_);
v___x_1187_ = lean_apply_2(v_inst_1178_, lean_box(0), v___x_1186_);
v___x_1188_ = lean_apply_4(v_toBind_1174_, lean_box(0), lean_box(0), v___x_1187_, v___f_1183_);
return v___x_1188_;
}
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3(void){
_start:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1193_ = lean_unsigned_to_nat(0u);
v___x_1194_ = l_Lean_mkRawNatLit(v___x_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6(lean_object* v___x_1195_, lean_object* v___x_1196_, lean_object* v_type_1197_, lean_object* v_zeroInst_1198_, lean_object* v_u_1199_, uint8_t v_integers_1200_, lean_object* v_inst_1201_, lean_object* v_addFn_1202_, lean_object* v_natSMulFn_1203_, lean_object* v_toPure_1204_, lean_object* v___x_1205_, lean_object* v___x_1206_, lean_object* v_inst_1207_, lean_object* v_inst_1208_, lean_object* v_inst_1209_, lean_object* v_toBind_1210_, lean_object* v_inst_1211_, lean_object* v_canonExpr_1212_, lean_object* v_synthInstance_x3f_1213_, lean_object* v_zeroFn_1214_){
_start:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v_ofNatInst_x27_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___f_1224_; lean_object* v___x_1225_; lean_object* v___f_1226_; lean_object* v___f_1227_; lean_object* v___f_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1215_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__0));
v___x_1216_ = l_Lean_Name_mkStr2(v___x_1195_, v___x_1215_);
lean_inc_n(v___x_1196_, 3);
v___x_1217_ = l_Lean_mkConst(v___x_1216_, v___x_1196_);
lean_inc_ref_n(v_type_1197_, 3);
v_ofNatInst_x27_1218_ = l_Lean_mkAppB(v___x_1217_, v_type_1197_, v_zeroInst_1198_);
v___x_1219_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__1));
v___x_1220_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__2));
v___x_1221_ = l_Lean_mkConst(v___x_1220_, v___x_1196_);
v___x_1222_ = lean_unsigned_to_nat(0u);
v___x_1223_ = lean_box(v_integers_1200_);
lean_inc_n(v_toBind_1210_, 3);
lean_inc(v_inst_1207_);
lean_inc(v_toPure_1204_);
v___f_1224_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_1224_, 0, v___x_1222_);
lean_closure_set(v___f_1224_, 1, v_type_1197_);
lean_closure_set(v___f_1224_, 2, v_u_1199_);
lean_closure_set(v___f_1224_, 3, v___x_1223_);
lean_closure_set(v___f_1224_, 4, v_inst_1201_);
lean_closure_set(v___f_1224_, 5, v_addFn_1202_);
lean_closure_set(v___f_1224_, 6, v_natSMulFn_1203_);
lean_closure_set(v___f_1224_, 7, v_zeroFn_1214_);
lean_closure_set(v___f_1224_, 8, v_toPure_1204_);
lean_closure_set(v___f_1224_, 9, v___x_1205_);
lean_closure_set(v___f_1224_, 10, v___x_1206_);
lean_closure_set(v___f_1224_, 11, v___x_1196_);
lean_closure_set(v___f_1224_, 12, v_inst_1207_);
lean_closure_set(v___f_1224_, 13, v_inst_1208_);
lean_closure_set(v___f_1224_, 14, v_inst_1209_);
lean_closure_set(v___f_1224_, 15, v_toBind_1210_);
lean_closure_set(v___f_1224_, 16, v_inst_1211_);
v___x_1225_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3, &l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3_once, _init_l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3);
v___f_1226_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4), 8, 7);
lean_closure_set(v___f_1226_, 0, v___x_1219_);
lean_closure_set(v___f_1226_, 1, v___x_1196_);
lean_closure_set(v___f_1226_, 2, v_type_1197_);
lean_closure_set(v___f_1226_, 3, v___x_1225_);
lean_closure_set(v___f_1226_, 4, v_canonExpr_1212_);
lean_closure_set(v___f_1226_, 5, v_toBind_1210_);
lean_closure_set(v___f_1226_, 6, v___f_1224_);
v___f_1227_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1227_, 0, v___f_1226_);
lean_inc_ref(v___f_1227_);
v___f_1228_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__8), 8, 7);
lean_closure_set(v___f_1228_, 0, v_toPure_1204_);
lean_closure_set(v___f_1228_, 1, v_ofNatInst_x27_1218_);
lean_closure_set(v___f_1228_, 2, v_toBind_1210_);
lean_closure_set(v___f_1228_, 3, v___f_1227_);
lean_closure_set(v___f_1228_, 4, v___f_1227_);
lean_closure_set(v___f_1228_, 5, v___x_1219_);
lean_closure_set(v___f_1228_, 6, v_inst_1207_);
v___x_1229_ = l_Lean_mkAppB(v___x_1221_, v_type_1197_, v___x_1225_);
v___x_1230_ = lean_apply_1(v_synthInstance_x3f_1213_, v___x_1229_);
v___x_1231_ = lean_apply_4(v_toBind_1210_, lean_box(0), lean_box(0), v___x_1230_, v___f_1228_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___boxed(lean_object** _args){
lean_object* v___x_1232_ = _args[0];
lean_object* v___x_1233_ = _args[1];
lean_object* v_type_1234_ = _args[2];
lean_object* v_zeroInst_1235_ = _args[3];
lean_object* v_u_1236_ = _args[4];
lean_object* v_integers_1237_ = _args[5];
lean_object* v_inst_1238_ = _args[6];
lean_object* v_addFn_1239_ = _args[7];
lean_object* v_natSMulFn_1240_ = _args[8];
lean_object* v_toPure_1241_ = _args[9];
lean_object* v___x_1242_ = _args[10];
lean_object* v___x_1243_ = _args[11];
lean_object* v_inst_1244_ = _args[12];
lean_object* v_inst_1245_ = _args[13];
lean_object* v_inst_1246_ = _args[14];
lean_object* v_toBind_1247_ = _args[15];
lean_object* v_inst_1248_ = _args[16];
lean_object* v_canonExpr_1249_ = _args[17];
lean_object* v_synthInstance_x3f_1250_ = _args[18];
lean_object* v_zeroFn_1251_ = _args[19];
_start:
{
uint8_t v_integers_boxed_1252_; lean_object* v_res_1253_; 
v_integers_boxed_1252_ = lean_unbox(v_integers_1237_);
v_res_1253_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6(v___x_1232_, v___x_1233_, v_type_1234_, v_zeroInst_1235_, v_u_1236_, v_integers_boxed_1252_, v_inst_1238_, v_addFn_1239_, v_natSMulFn_1240_, v_toPure_1241_, v___x_1242_, v___x_1243_, v_inst_1244_, v_inst_1245_, v_inst_1246_, v_toBind_1247_, v_inst_1248_, v_canonExpr_1249_, v_synthInstance_x3f_1250_, v_zeroFn_1251_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7(lean_object* v___x_1255_, lean_object* v___x_1256_, lean_object* v_type_1257_, lean_object* v_u_1258_, uint8_t v_integers_1259_, lean_object* v_inst_1260_, lean_object* v_addFn_1261_, lean_object* v_natSMulFn_1262_, lean_object* v_toPure_1263_, lean_object* v___x_1264_, lean_object* v___x_1265_, lean_object* v_inst_1266_, lean_object* v_inst_1267_, lean_object* v_inst_1268_, lean_object* v_toBind_1269_, lean_object* v_inst_1270_, lean_object* v_canonExpr_1271_, lean_object* v_synthInstance_x3f_1272_, lean_object* v_zeroInst_1273_){
_start:
{
lean_object* v___x_1274_; lean_object* v___f_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1274_ = lean_box(v_integers_1259_);
lean_inc(v_canonExpr_1271_);
lean_inc(v_toBind_1269_);
lean_inc_ref(v_zeroInst_1273_);
lean_inc_ref(v_type_1257_);
lean_inc(v___x_1256_);
lean_inc_ref(v___x_1255_);
v___f_1275_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___boxed), 20, 19);
lean_closure_set(v___f_1275_, 0, v___x_1255_);
lean_closure_set(v___f_1275_, 1, v___x_1256_);
lean_closure_set(v___f_1275_, 2, v_type_1257_);
lean_closure_set(v___f_1275_, 3, v_zeroInst_1273_);
lean_closure_set(v___f_1275_, 4, v_u_1258_);
lean_closure_set(v___f_1275_, 5, v___x_1274_);
lean_closure_set(v___f_1275_, 6, v_inst_1260_);
lean_closure_set(v___f_1275_, 7, v_addFn_1261_);
lean_closure_set(v___f_1275_, 8, v_natSMulFn_1262_);
lean_closure_set(v___f_1275_, 9, v_toPure_1263_);
lean_closure_set(v___f_1275_, 10, v___x_1264_);
lean_closure_set(v___f_1275_, 11, v___x_1265_);
lean_closure_set(v___f_1275_, 12, v_inst_1266_);
lean_closure_set(v___f_1275_, 13, v_inst_1267_);
lean_closure_set(v___f_1275_, 14, v_inst_1268_);
lean_closure_set(v___f_1275_, 15, v_toBind_1269_);
lean_closure_set(v___f_1275_, 16, v_inst_1270_);
lean_closure_set(v___f_1275_, 17, v_canonExpr_1271_);
lean_closure_set(v___f_1275_, 18, v_synthInstance_x3f_1272_);
v___x_1276_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0));
v___x_1277_ = l_Lean_Name_mkStr2(v___x_1255_, v___x_1276_);
v___x_1278_ = l_Lean_mkConst(v___x_1277_, v___x_1256_);
v___x_1279_ = l_Lean_mkAppB(v___x_1278_, v_type_1257_, v_zeroInst_1273_);
v___x_1280_ = lean_apply_1(v_canonExpr_1271_, v___x_1279_);
v___x_1281_ = lean_apply_4(v_toBind_1269_, lean_box(0), lean_box(0), v___x_1280_, v___f_1275_);
return v___x_1281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___boxed(lean_object** _args){
lean_object* v___x_1282_ = _args[0];
lean_object* v___x_1283_ = _args[1];
lean_object* v_type_1284_ = _args[2];
lean_object* v_u_1285_ = _args[3];
lean_object* v_integers_1286_ = _args[4];
lean_object* v_inst_1287_ = _args[5];
lean_object* v_addFn_1288_ = _args[6];
lean_object* v_natSMulFn_1289_ = _args[7];
lean_object* v_toPure_1290_ = _args[8];
lean_object* v___x_1291_ = _args[9];
lean_object* v___x_1292_ = _args[10];
lean_object* v_inst_1293_ = _args[11];
lean_object* v_inst_1294_ = _args[12];
lean_object* v_inst_1295_ = _args[13];
lean_object* v_toBind_1296_ = _args[14];
lean_object* v_inst_1297_ = _args[15];
lean_object* v_canonExpr_1298_ = _args[16];
lean_object* v_synthInstance_x3f_1299_ = _args[17];
lean_object* v_zeroInst_1300_ = _args[18];
_start:
{
uint8_t v_integers_boxed_1301_; lean_object* v_res_1302_; 
v_integers_boxed_1301_ = lean_unbox(v_integers_1286_);
v_res_1302_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7(v___x_1282_, v___x_1283_, v_type_1284_, v_u_1285_, v_integers_boxed_1301_, v_inst_1287_, v_addFn_1288_, v_natSMulFn_1289_, v_toPure_1290_, v___x_1291_, v___x_1292_, v_inst_1293_, v_inst_1294_, v_inst_1295_, v_toBind_1296_, v_inst_1297_, v_canonExpr_1298_, v_synthInstance_x3f_1299_, v_zeroInst_1300_);
return v_res_1302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__9(lean_object* v___f_1303_, lean_object* v_zeroInst_1304_){
_start:
{
lean_object* v___x_1305_; 
v___x_1305_ = lean_apply_1(v___f_1303_, v_zeroInst_1304_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__12(lean_object* v_toPure_1306_, lean_object* v_zeroInst_x27_1307_, lean_object* v_toBind_1308_, lean_object* v___f_1309_, lean_object* v___f_1310_, lean_object* v___x_1311_, lean_object* v_inst_1312_, lean_object* v_____do__lift_1313_){
_start:
{
if (lean_obj_tag(v_____do__lift_1313_) == 0)
{
lean_object* v___x_1314_; lean_object* v___x_1315_; 
lean_dec(v_inst_1312_);
lean_dec_ref(v___x_1311_);
lean_dec(v___f_1310_);
v___x_1314_ = lean_apply_2(v_toPure_1306_, lean_box(0), v_zeroInst_x27_1307_);
v___x_1315_ = lean_apply_4(v_toBind_1308_, lean_box(0), lean_box(0), v___x_1314_, v___f_1309_);
return v___x_1315_;
}
else
{
lean_object* v_val_1316_; lean_object* v___f_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
lean_dec(v___f_1309_);
v_val_1316_ = lean_ctor_get(v_____do__lift_1313_, 0);
lean_inc_n(v_val_1316_, 2);
lean_dec_ref_known(v_____do__lift_1313_, 1);
lean_inc(v_toBind_1308_);
v___f_1317_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1317_, 0, v_toPure_1306_);
lean_closure_set(v___f_1317_, 1, v_val_1316_);
lean_closure_set(v___f_1317_, 2, v_toBind_1308_);
lean_closure_set(v___f_1317_, 3, v___f_1310_);
v___x_1318_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0));
v___x_1319_ = l_Lean_Name_mkStr2(v___x_1311_, v___x_1318_);
v___x_1320_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_1320_, 0, v___x_1319_);
lean_closure_set(v___x_1320_, 1, v_val_1316_);
lean_closure_set(v___x_1320_, 2, v_zeroInst_x27_1307_);
v___x_1321_ = lean_apply_2(v_inst_1312_, lean_box(0), v___x_1320_);
v___x_1322_ = lean_apply_4(v_toBind_1308_, lean_box(0), lean_box(0), v___x_1321_, v___f_1317_);
return v___x_1322_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10(lean_object* v_inst_1327_, lean_object* v___x_1328_, lean_object* v___x_1329_, lean_object* v___x_1330_, lean_object* v___x_1331_, lean_object* v_type_1332_, lean_object* v_monoid_1333_, lean_object* v_u_1334_, uint8_t v_integers_1335_, lean_object* v_inst_1336_, lean_object* v_addFn_1337_, lean_object* v_toPure_1338_, lean_object* v_inst_1339_, lean_object* v_inst_1340_, lean_object* v_toBind_1341_, lean_object* v_inst_1342_, lean_object* v_natSMulFn_1343_){
_start:
{
lean_object* v_canonExpr_1344_; lean_object* v_synthInstance_x3f_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v_zeroInst_x27_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___f_1352_; lean_object* v___f_1353_; lean_object* v___f_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; 
v_canonExpr_1344_ = lean_ctor_get(v_inst_1327_, 0);
lean_inc(v_canonExpr_1344_);
v_synthInstance_x3f_1345_ = lean_ctor_get(v_inst_1327_, 1);
lean_inc_n(v_synthInstance_x3f_1345_, 2);
v___x_1346_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__0));
lean_inc_ref(v___x_1329_);
lean_inc_ref(v___x_1328_);
v___x_1347_ = l_Lean_Name_mkStr4(v___x_1328_, v___x_1329_, v___x_1330_, v___x_1346_);
lean_inc_n(v___x_1331_, 2);
v___x_1348_ = l_Lean_mkConst(v___x_1347_, v___x_1331_);
lean_inc_ref_n(v_type_1332_, 2);
v_zeroInst_x27_1349_ = l_Lean_mkAppB(v___x_1348_, v_type_1332_, v_monoid_1333_);
v___x_1350_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__1));
v___x_1351_ = lean_box(v_integers_1335_);
lean_inc_n(v_toBind_1341_, 2);
lean_inc(v_inst_1339_);
lean_inc(v_toPure_1338_);
v___f_1352_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___boxed), 19, 18);
lean_closure_set(v___f_1352_, 0, v___x_1350_);
lean_closure_set(v___f_1352_, 1, v___x_1331_);
lean_closure_set(v___f_1352_, 2, v_type_1332_);
lean_closure_set(v___f_1352_, 3, v_u_1334_);
lean_closure_set(v___f_1352_, 4, v___x_1351_);
lean_closure_set(v___f_1352_, 5, v_inst_1336_);
lean_closure_set(v___f_1352_, 6, v_addFn_1337_);
lean_closure_set(v___f_1352_, 7, v_natSMulFn_1343_);
lean_closure_set(v___f_1352_, 8, v_toPure_1338_);
lean_closure_set(v___f_1352_, 9, v___x_1328_);
lean_closure_set(v___f_1352_, 10, v___x_1329_);
lean_closure_set(v___f_1352_, 11, v_inst_1339_);
lean_closure_set(v___f_1352_, 12, v_inst_1340_);
lean_closure_set(v___f_1352_, 13, v_inst_1327_);
lean_closure_set(v___f_1352_, 14, v_toBind_1341_);
lean_closure_set(v___f_1352_, 15, v_inst_1342_);
lean_closure_set(v___f_1352_, 16, v_canonExpr_1344_);
lean_closure_set(v___f_1352_, 17, v_synthInstance_x3f_1345_);
v___f_1353_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__9), 2, 1);
lean_closure_set(v___f_1353_, 0, v___f_1352_);
lean_inc_ref(v___f_1353_);
v___f_1354_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__12), 8, 7);
lean_closure_set(v___f_1354_, 0, v_toPure_1338_);
lean_closure_set(v___f_1354_, 1, v_zeroInst_x27_1349_);
lean_closure_set(v___f_1354_, 2, v_toBind_1341_);
lean_closure_set(v___f_1354_, 3, v___f_1353_);
lean_closure_set(v___f_1354_, 4, v___f_1353_);
lean_closure_set(v___f_1354_, 5, v___x_1350_);
lean_closure_set(v___f_1354_, 6, v_inst_1339_);
v___x_1355_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__2));
v___x_1356_ = l_Lean_mkConst(v___x_1355_, v___x_1331_);
v___x_1357_ = l_Lean_Expr_app___override(v___x_1356_, v_type_1332_);
v___x_1358_ = lean_apply_1(v_synthInstance_x3f_1345_, v___x_1357_);
v___x_1359_ = lean_apply_4(v_toBind_1341_, lean_box(0), lean_box(0), v___x_1358_, v___f_1354_);
return v___x_1359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_inst_1360_ = _args[0];
lean_object* v___x_1361_ = _args[1];
lean_object* v___x_1362_ = _args[2];
lean_object* v___x_1363_ = _args[3];
lean_object* v___x_1364_ = _args[4];
lean_object* v_type_1365_ = _args[5];
lean_object* v_monoid_1366_ = _args[6];
lean_object* v_u_1367_ = _args[7];
lean_object* v_integers_1368_ = _args[8];
lean_object* v_inst_1369_ = _args[9];
lean_object* v_addFn_1370_ = _args[10];
lean_object* v_toPure_1371_ = _args[11];
lean_object* v_inst_1372_ = _args[12];
lean_object* v_inst_1373_ = _args[13];
lean_object* v_toBind_1374_ = _args[14];
lean_object* v_inst_1375_ = _args[15];
lean_object* v_natSMulFn_1376_ = _args[16];
_start:
{
uint8_t v_integers_boxed_1377_; lean_object* v_res_1378_; 
v_integers_boxed_1377_ = lean_unbox(v_integers_1368_);
v_res_1378_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10(v_inst_1360_, v___x_1361_, v___x_1362_, v___x_1363_, v___x_1364_, v_type_1365_, v_monoid_1366_, v_u_1367_, v_integers_boxed_1377_, v_inst_1369_, v_addFn_1370_, v_toPure_1371_, v_inst_1372_, v_inst_1373_, v_toBind_1374_, v_inst_1375_, v_natSMulFn_1376_);
return v_res_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11(lean_object* v_inst_1380_, lean_object* v___x_1381_, lean_object* v___x_1382_, lean_object* v___x_1383_, lean_object* v___x_1384_, lean_object* v_type_1385_, lean_object* v_monoid_1386_, lean_object* v_u_1387_, uint8_t v_integers_1388_, lean_object* v_inst_1389_, lean_object* v_toPure_1390_, lean_object* v_inst_1391_, lean_object* v_inst_1392_, lean_object* v_toBind_1393_, lean_object* v_inst_1394_, lean_object* v___x_1395_, lean_object* v___y_1396_, lean_object* v_addFn_1397_){
_start:
{
lean_object* v___x_1398_; lean_object* v___f_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v___x_1398_ = lean_box(v_integers_1388_);
lean_inc(v_toBind_1393_);
lean_inc_ref(v_inst_1392_);
lean_inc(v_inst_1391_);
lean_inc(v_u_1387_);
lean_inc_ref_n(v_type_1385_, 2);
lean_inc(v___x_1384_);
lean_inc_ref(v___x_1382_);
lean_inc_ref(v___x_1381_);
lean_inc_ref(v_inst_1380_);
v___f_1399_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_1399_, 0, v_inst_1380_);
lean_closure_set(v___f_1399_, 1, v___x_1381_);
lean_closure_set(v___f_1399_, 2, v___x_1382_);
lean_closure_set(v___f_1399_, 3, v___x_1383_);
lean_closure_set(v___f_1399_, 4, v___x_1384_);
lean_closure_set(v___f_1399_, 5, v_type_1385_);
lean_closure_set(v___f_1399_, 6, v_monoid_1386_);
lean_closure_set(v___f_1399_, 7, v_u_1387_);
lean_closure_set(v___f_1399_, 8, v___x_1398_);
lean_closure_set(v___f_1399_, 9, v_inst_1389_);
lean_closure_set(v___f_1399_, 10, v_addFn_1397_);
lean_closure_set(v___f_1399_, 11, v_toPure_1390_);
lean_closure_set(v___f_1399_, 12, v_inst_1391_);
lean_closure_set(v___f_1399_, 13, v_inst_1392_);
lean_closure_set(v___f_1399_, 14, v_toBind_1393_);
lean_closure_set(v___f_1399_, 15, v_inst_1394_);
v___x_1400_ = l_Lean_Nat_mkType;
v___x_1401_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___closed__0));
v___x_1402_ = l_Lean_Name_mkStr4(v___x_1381_, v___x_1382_, v___x_1395_, v___x_1401_);
v___x_1403_ = l_Lean_mkConst(v___x_1402_, v___x_1384_);
v___x_1404_ = l_Lean_mkAppB(v___x_1403_, v_type_1385_, v___y_1396_);
v___x_1405_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1391_, v_inst_1392_, v_inst_1380_, v_u_1387_, v_type_1385_, v___x_1400_, v___x_1404_);
v___x_1406_ = lean_apply_4(v_toBind_1393_, lean_box(0), lean_box(0), v___x_1405_, v___f_1399_);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_inst_1407_ = _args[0];
lean_object* v___x_1408_ = _args[1];
lean_object* v___x_1409_ = _args[2];
lean_object* v___x_1410_ = _args[3];
lean_object* v___x_1411_ = _args[4];
lean_object* v_type_1412_ = _args[5];
lean_object* v_monoid_1413_ = _args[6];
lean_object* v_u_1414_ = _args[7];
lean_object* v_integers_1415_ = _args[8];
lean_object* v_inst_1416_ = _args[9];
lean_object* v_toPure_1417_ = _args[10];
lean_object* v_inst_1418_ = _args[11];
lean_object* v_inst_1419_ = _args[12];
lean_object* v_toBind_1420_ = _args[13];
lean_object* v_inst_1421_ = _args[14];
lean_object* v___x_1422_ = _args[15];
lean_object* v___y_1423_ = _args[16];
lean_object* v_addFn_1424_ = _args[17];
_start:
{
uint8_t v_integers_boxed_1425_; lean_object* v_res_1426_; 
v_integers_boxed_1425_ = lean_unbox(v_integers_1415_);
v_res_1426_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11(v_inst_1407_, v___x_1408_, v___x_1409_, v___x_1410_, v___x_1411_, v_type_1412_, v_monoid_1413_, v_u_1414_, v_integers_boxed_1425_, v_inst_1416_, v_toPure_1417_, v_inst_1418_, v_inst_1419_, v_toBind_1420_, v_inst_1421_, v___x_1422_, v___y_1423_, v_addFn_1424_);
return v_res_1426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg(lean_object* v_inst_1457_, lean_object* v_inst_1458_, lean_object* v_inst_1459_, lean_object* v_inst_1460_, lean_object* v_type_1461_, lean_object* v_u_1462_, lean_object* v_inst_1463_, uint8_t v_integers_1464_){
_start:
{
lean_object* v_toApplicative_1465_; lean_object* v_toBind_1466_; lean_object* v_toPure_1467_; lean_object* v___y_1469_; 
v_toApplicative_1465_ = lean_ctor_get(v_inst_1459_, 0);
v_toBind_1466_ = lean_ctor_get(v_inst_1459_, 1);
lean_inc(v_toBind_1466_);
v_toPure_1467_ = lean_ctor_get(v_toApplicative_1465_, 1);
if (v_integers_1464_ == 0)
{
lean_inc_ref(v_inst_1463_);
v___y_1469_ = v_inst_1463_;
goto v___jp_1468_;
}
else
{
lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1491_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13));
v___x_1492_ = lean_box(0);
lean_inc(v_u_1462_);
v___x_1493_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1493_, 0, v_u_1462_);
lean_ctor_set(v___x_1493_, 1, v___x_1492_);
v___x_1494_ = l_Lean_mkConst(v___x_1491_, v___x_1493_);
lean_inc_ref(v_inst_1463_);
lean_inc_ref(v_type_1461_);
v___x_1495_ = l_Lean_mkAppB(v___x_1494_, v_type_1461_, v_inst_1463_);
v___y_1469_ = v___x_1495_;
goto v___jp_1468_;
}
v___jp_1468_:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v_monoid_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___f_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1470_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_));
v___x_1471_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0));
v___x_1472_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__0));
v___x_1473_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2));
v___x_1474_ = lean_box(0);
lean_inc_n(v_u_1462_, 2);
v___x_1475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1475_, 0, v_u_1462_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
lean_inc_ref_n(v___x_1475_, 3);
v___x_1476_ = l_Lean_mkConst(v___x_1473_, v___x_1475_);
lean_inc_ref(v___y_1469_);
lean_inc_ref_n(v_type_1461_, 4);
v_monoid_1477_ = l_Lean_mkAppB(v___x_1476_, v_type_1461_, v___y_1469_);
v___x_1478_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_1479_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_1480_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_1481_ = l_Lean_mkConst(v___x_1480_, v___x_1475_);
v___x_1482_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__9));
v___x_1483_ = lean_box(v_integers_1464_);
lean_inc_ref(v_inst_1458_);
lean_inc(v_toBind_1466_);
lean_inc_ref(v_inst_1459_);
lean_inc(v_inst_1457_);
lean_inc(v_toPure_1467_);
lean_inc_ref(v_monoid_1477_);
lean_inc_ref(v_inst_1460_);
v___f_1484_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___boxed), 18, 17);
lean_closure_set(v___f_1484_, 0, v_inst_1460_);
lean_closure_set(v___f_1484_, 1, v___x_1470_);
lean_closure_set(v___f_1484_, 2, v___x_1471_);
lean_closure_set(v___f_1484_, 3, v___x_1482_);
lean_closure_set(v___f_1484_, 4, v___x_1475_);
lean_closure_set(v___f_1484_, 5, v_type_1461_);
lean_closure_set(v___f_1484_, 6, v_monoid_1477_);
lean_closure_set(v___f_1484_, 7, v_u_1462_);
lean_closure_set(v___f_1484_, 8, v___x_1483_);
lean_closure_set(v___f_1484_, 9, v_inst_1463_);
lean_closure_set(v___f_1484_, 10, v_toPure_1467_);
lean_closure_set(v___f_1484_, 11, v_inst_1457_);
lean_closure_set(v___f_1484_, 12, v_inst_1459_);
lean_closure_set(v___f_1484_, 13, v_toBind_1466_);
lean_closure_set(v___f_1484_, 14, v_inst_1458_);
lean_closure_set(v___f_1484_, 15, v___x_1472_);
lean_closure_set(v___f_1484_, 16, v___y_1469_);
v___x_1485_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11));
v___x_1486_ = l_Lean_mkConst(v___x_1485_, v___x_1475_);
v___x_1487_ = l_Lean_mkAppB(v___x_1486_, v_type_1461_, v_monoid_1477_);
v___x_1488_ = l_Lean_mkAppB(v___x_1481_, v_type_1461_, v___x_1487_);
v___x_1489_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1457_, v_inst_1458_, v_inst_1459_, v_inst_1460_, v_type_1461_, v_u_1462_, v___x_1478_, v___x_1479_, v___x_1488_);
v___x_1490_ = lean_apply_4(v_toBind_1466_, lean_box(0), lean_box(0), v___x_1489_, v___f_1484_);
return v___x_1490_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___boxed(lean_object* v_inst_1496_, lean_object* v_inst_1497_, lean_object* v_inst_1498_, lean_object* v_inst_1499_, lean_object* v_type_1500_, lean_object* v_u_1501_, lean_object* v_inst_1502_, lean_object* v_integers_1503_){
_start:
{
uint8_t v_integers_boxed_1504_; lean_object* v_res_1505_; 
v_integers_boxed_1504_ = lean_unbox(v_integers_1503_);
v_res_1505_ = l_Lean_Meta_Sym_Arith_mkModule___redArg(v_inst_1496_, v_inst_1497_, v_inst_1498_, v_inst_1499_, v_type_1500_, v_u_1501_, v_inst_1502_, v_integers_boxed_1504_);
return v_res_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule(lean_object* v_m_1506_, lean_object* v_inst_1507_, lean_object* v_inst_1508_, lean_object* v_inst_1509_, lean_object* v_inst_1510_, lean_object* v_type_1511_, lean_object* v_u_1512_, lean_object* v_inst_1513_, uint8_t v_integers_1514_){
_start:
{
lean_object* v___x_1515_; 
v___x_1515_ = l_Lean_Meta_Sym_Arith_mkModule___redArg(v_inst_1507_, v_inst_1508_, v_inst_1509_, v_inst_1510_, v_type_1511_, v_u_1512_, v_inst_1513_, v_integers_1514_);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___boxed(lean_object* v_m_1516_, lean_object* v_inst_1517_, lean_object* v_inst_1518_, lean_object* v_inst_1519_, lean_object* v_inst_1520_, lean_object* v_type_1521_, lean_object* v_u_1522_, lean_object* v_inst_1523_, lean_object* v_integers_1524_){
_start:
{
uint8_t v_integers_boxed_1525_; lean_object* v_res_1526_; 
v_integers_boxed_1525_ = lean_unbox(v_integers_1524_);
v_res_1526_ = l_Lean_Meta_Sym_Arith_mkModule(v_m_1516_, v_inst_1517_, v_inst_1518_, v_inst_1519_, v_inst_1520_, v_type_1521_, v_u_1522_, v_inst_1523_, v_integers_boxed_1525_);
return v_res_1526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__0(lean_object* v_fn_1527_, lean_object* v_s_1528_){
_start:
{
lean_object* v_id_1529_; lean_object* v_type_1530_; lean_object* v_u_1531_; lean_object* v_ringInst_1532_; lean_object* v_semiringInst_1533_; lean_object* v_charInst_x3f_1534_; uint8_t v_symbolicChar_1535_; lean_object* v_addFn_x3f_1536_; lean_object* v_mulFn_x3f_1537_; lean_object* v_subFn_x3f_1538_; lean_object* v_negFn_x3f_1539_; lean_object* v_powFn_x3f_1540_; lean_object* v_intCastFn_x3f_1541_; lean_object* v_natCastFn_x3f_1542_; lean_object* v_intSMulFn_x3f_1543_; lean_object* v_one_x3f_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1552_; 
v_id_1529_ = lean_ctor_get(v_s_1528_, 0);
v_type_1530_ = lean_ctor_get(v_s_1528_, 1);
v_u_1531_ = lean_ctor_get(v_s_1528_, 2);
v_ringInst_1532_ = lean_ctor_get(v_s_1528_, 3);
v_semiringInst_1533_ = lean_ctor_get(v_s_1528_, 4);
v_charInst_x3f_1534_ = lean_ctor_get(v_s_1528_, 5);
v_symbolicChar_1535_ = lean_ctor_get_uint8(v_s_1528_, sizeof(void*)*16);
v_addFn_x3f_1536_ = lean_ctor_get(v_s_1528_, 6);
v_mulFn_x3f_1537_ = lean_ctor_get(v_s_1528_, 7);
v_subFn_x3f_1538_ = lean_ctor_get(v_s_1528_, 8);
v_negFn_x3f_1539_ = lean_ctor_get(v_s_1528_, 9);
v_powFn_x3f_1540_ = lean_ctor_get(v_s_1528_, 10);
v_intCastFn_x3f_1541_ = lean_ctor_get(v_s_1528_, 11);
v_natCastFn_x3f_1542_ = lean_ctor_get(v_s_1528_, 12);
v_intSMulFn_x3f_1543_ = lean_ctor_get(v_s_1528_, 14);
v_one_x3f_1544_ = lean_ctor_get(v_s_1528_, 15);
v_isSharedCheck_1552_ = !lean_is_exclusive(v_s_1528_);
if (v_isSharedCheck_1552_ == 0)
{
lean_object* v_unused_1553_; 
v_unused_1553_ = lean_ctor_get(v_s_1528_, 13);
lean_dec(v_unused_1553_);
v___x_1546_ = v_s_1528_;
v_isShared_1547_ = v_isSharedCheck_1552_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_one_x3f_1544_);
lean_inc(v_intSMulFn_x3f_1543_);
lean_inc(v_natCastFn_x3f_1542_);
lean_inc(v_intCastFn_x3f_1541_);
lean_inc(v_powFn_x3f_1540_);
lean_inc(v_negFn_x3f_1539_);
lean_inc(v_subFn_x3f_1538_);
lean_inc(v_mulFn_x3f_1537_);
lean_inc(v_addFn_x3f_1536_);
lean_inc(v_charInst_x3f_1534_);
lean_inc(v_semiringInst_1533_);
lean_inc(v_ringInst_1532_);
lean_inc(v_u_1531_);
lean_inc(v_type_1530_);
lean_inc(v_id_1529_);
lean_dec(v_s_1528_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1552_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___x_1548_; lean_object* v___x_1550_; 
v___x_1548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1548_, 0, v_fn_1527_);
if (v_isShared_1547_ == 0)
{
lean_ctor_set(v___x_1546_, 13, v___x_1548_);
v___x_1550_ = v___x_1546_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v_id_1529_);
lean_ctor_set(v_reuseFailAlloc_1551_, 1, v_type_1530_);
lean_ctor_set(v_reuseFailAlloc_1551_, 2, v_u_1531_);
lean_ctor_set(v_reuseFailAlloc_1551_, 3, v_ringInst_1532_);
lean_ctor_set(v_reuseFailAlloc_1551_, 4, v_semiringInst_1533_);
lean_ctor_set(v_reuseFailAlloc_1551_, 5, v_charInst_x3f_1534_);
lean_ctor_set(v_reuseFailAlloc_1551_, 6, v_addFn_x3f_1536_);
lean_ctor_set(v_reuseFailAlloc_1551_, 7, v_mulFn_x3f_1537_);
lean_ctor_set(v_reuseFailAlloc_1551_, 8, v_subFn_x3f_1538_);
lean_ctor_set(v_reuseFailAlloc_1551_, 9, v_negFn_x3f_1539_);
lean_ctor_set(v_reuseFailAlloc_1551_, 10, v_powFn_x3f_1540_);
lean_ctor_set(v_reuseFailAlloc_1551_, 11, v_intCastFn_x3f_1541_);
lean_ctor_set(v_reuseFailAlloc_1551_, 12, v_natCastFn_x3f_1542_);
lean_ctor_set(v_reuseFailAlloc_1551_, 13, v___x_1548_);
lean_ctor_set(v_reuseFailAlloc_1551_, 14, v_intSMulFn_x3f_1543_);
lean_ctor_set(v_reuseFailAlloc_1551_, 15, v_one_x3f_1544_);
lean_ctor_set_uint8(v_reuseFailAlloc_1551_, sizeof(void*)*16, v_symbolicChar_1535_);
v___x_1550_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
return v___x_1550_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1(lean_object* v_toPure_1554_, lean_object* v_fn_1555_, lean_object* v_____r_1556_){
_start:
{
lean_object* v___x_1557_; 
v___x_1557_ = lean_apply_2(v_toPure_1554_, lean_box(0), v_fn_1555_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__2(lean_object* v_toPure_1558_, lean_object* v_modifyRing_1559_, lean_object* v_toBind_1560_, lean_object* v_fn_1561_){
_start:
{
lean_object* v___f_1562_; lean_object* v___f_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
lean_inc_ref(v_fn_1561_);
v___f_1562_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1562_, 0, v_fn_1561_);
v___f_1563_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1563_, 0, v_toPure_1558_);
lean_closure_set(v___f_1563_, 1, v_fn_1561_);
v___x_1564_ = lean_apply_1(v_modifyRing_1559_, v___f_1562_);
v___x_1565_ = lean_apply_4(v_toBind_1560_, lean_box(0), lean_box(0), v___x_1564_, v___f_1563_);
return v___x_1565_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3(lean_object* v_toPure_1571_, lean_object* v_inst_1572_, lean_object* v_inst_1573_, lean_object* v_inst_1574_, lean_object* v_toBind_1575_, lean_object* v___f_1576_, lean_object* v_ring_1577_){
_start:
{
lean_object* v_natSMulFn_x3f_1578_; 
v_natSMulFn_x3f_1578_ = lean_ctor_get(v_ring_1577_, 13);
if (lean_obj_tag(v_natSMulFn_x3f_1578_) == 1)
{
lean_object* v_val_1579_; lean_object* v___x_1580_; 
lean_inc_ref(v_natSMulFn_x3f_1578_);
lean_dec_ref(v_ring_1577_);
lean_dec(v___f_1576_);
lean_dec(v_toBind_1575_);
lean_dec_ref(v_inst_1574_);
lean_dec_ref(v_inst_1573_);
lean_dec(v_inst_1572_);
v_val_1579_ = lean_ctor_get(v_natSMulFn_x3f_1578_, 0);
lean_inc(v_val_1579_);
lean_dec_ref_known(v_natSMulFn_x3f_1578_, 1);
v___x_1580_ = lean_apply_2(v_toPure_1571_, lean_box(0), v_val_1579_);
return v___x_1580_;
}
else
{
lean_object* v_type_1581_; lean_object* v_u_1582_; lean_object* v_semiringInst_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; 
lean_dec(v_toPure_1571_);
v_type_1581_ = lean_ctor_get(v_ring_1577_, 1);
lean_inc_ref_n(v_type_1581_, 2);
v_u_1582_ = lean_ctor_get(v_ring_1577_, 2);
lean_inc_n(v_u_1582_, 2);
v_semiringInst_1583_ = lean_ctor_get(v_ring_1577_, 4);
lean_inc_ref(v_semiringInst_1583_);
lean_dec_ref(v_ring_1577_);
v___x_1584_ = l_Lean_Nat_mkType;
v___x_1585_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0));
v___x_1586_ = lean_box(0);
v___x_1587_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1587_, 0, v_u_1582_);
lean_ctor_set(v___x_1587_, 1, v___x_1586_);
v___x_1588_ = l_Lean_mkConst(v___x_1585_, v___x_1587_);
v___x_1589_ = l_Lean_mkAppB(v___x_1588_, v_type_1581_, v_semiringInst_1583_);
v___x_1590_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1572_, v_inst_1573_, v_inst_1574_, v_u_1582_, v_type_1581_, v___x_1584_, v___x_1589_);
v___x_1591_ = lean_apply_4(v_toBind_1575_, lean_box(0), lean_box(0), v___x_1590_, v___f_1576_);
return v___x_1591_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg(lean_object* v_inst_1592_, lean_object* v_inst_1593_, lean_object* v_inst_1594_, lean_object* v_inst_1595_){
_start:
{
lean_object* v_toApplicative_1596_; lean_object* v_toBind_1597_; lean_object* v_getRing_1598_; lean_object* v_modifyRing_1599_; lean_object* v_toPure_1600_; lean_object* v___f_1601_; lean_object* v___f_1602_; lean_object* v___x_1603_; 
v_toApplicative_1596_ = lean_ctor_get(v_inst_1593_, 0);
v_toBind_1597_ = lean_ctor_get(v_inst_1593_, 1);
lean_inc_n(v_toBind_1597_, 3);
v_getRing_1598_ = lean_ctor_get(v_inst_1595_, 0);
lean_inc(v_getRing_1598_);
v_modifyRing_1599_ = lean_ctor_get(v_inst_1595_, 1);
lean_inc(v_modifyRing_1599_);
lean_dec_ref(v_inst_1595_);
v_toPure_1600_ = lean_ctor_get(v_toApplicative_1596_, 1);
lean_inc_n(v_toPure_1600_, 2);
v___f_1601_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1601_, 0, v_toPure_1600_);
lean_closure_set(v___f_1601_, 1, v_modifyRing_1599_);
lean_closure_set(v___f_1601_, 2, v_toBind_1597_);
v___f_1602_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3), 7, 6);
lean_closure_set(v___f_1602_, 0, v_toPure_1600_);
lean_closure_set(v___f_1602_, 1, v_inst_1592_);
lean_closure_set(v___f_1602_, 2, v_inst_1593_);
lean_closure_set(v___f_1602_, 3, v_inst_1594_);
lean_closure_set(v___f_1602_, 4, v_toBind_1597_);
lean_closure_set(v___f_1602_, 5, v___f_1601_);
v___x_1603_ = lean_apply_4(v_toBind_1597_, lean_box(0), lean_box(0), v_getRing_1598_, v___f_1602_);
return v___x_1603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn(lean_object* v_m_1604_, lean_object* v_inst_1605_, lean_object* v_inst_1606_, lean_object* v_inst_1607_, lean_object* v_inst_1608_){
_start:
{
lean_object* v___x_1609_; 
v___x_1609_ = l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg(v_inst_1605_, v_inst_1606_, v_inst_1607_, v_inst_1608_);
return v___x_1609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__0(lean_object* v_fn_1610_, lean_object* v_s_1611_){
_start:
{
lean_object* v_id_1612_; lean_object* v_type_1613_; lean_object* v_u_1614_; lean_object* v_ringInst_1615_; lean_object* v_semiringInst_1616_; lean_object* v_charInst_x3f_1617_; uint8_t v_symbolicChar_1618_; lean_object* v_addFn_x3f_1619_; lean_object* v_mulFn_x3f_1620_; lean_object* v_subFn_x3f_1621_; lean_object* v_negFn_x3f_1622_; lean_object* v_powFn_x3f_1623_; lean_object* v_intCastFn_x3f_1624_; lean_object* v_natCastFn_x3f_1625_; lean_object* v_natSMulFn_x3f_1626_; lean_object* v_one_x3f_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1635_; 
v_id_1612_ = lean_ctor_get(v_s_1611_, 0);
v_type_1613_ = lean_ctor_get(v_s_1611_, 1);
v_u_1614_ = lean_ctor_get(v_s_1611_, 2);
v_ringInst_1615_ = lean_ctor_get(v_s_1611_, 3);
v_semiringInst_1616_ = lean_ctor_get(v_s_1611_, 4);
v_charInst_x3f_1617_ = lean_ctor_get(v_s_1611_, 5);
v_symbolicChar_1618_ = lean_ctor_get_uint8(v_s_1611_, sizeof(void*)*16);
v_addFn_x3f_1619_ = lean_ctor_get(v_s_1611_, 6);
v_mulFn_x3f_1620_ = lean_ctor_get(v_s_1611_, 7);
v_subFn_x3f_1621_ = lean_ctor_get(v_s_1611_, 8);
v_negFn_x3f_1622_ = lean_ctor_get(v_s_1611_, 9);
v_powFn_x3f_1623_ = lean_ctor_get(v_s_1611_, 10);
v_intCastFn_x3f_1624_ = lean_ctor_get(v_s_1611_, 11);
v_natCastFn_x3f_1625_ = lean_ctor_get(v_s_1611_, 12);
v_natSMulFn_x3f_1626_ = lean_ctor_get(v_s_1611_, 13);
v_one_x3f_1627_ = lean_ctor_get(v_s_1611_, 15);
v_isSharedCheck_1635_ = !lean_is_exclusive(v_s_1611_);
if (v_isSharedCheck_1635_ == 0)
{
lean_object* v_unused_1636_; 
v_unused_1636_ = lean_ctor_get(v_s_1611_, 14);
lean_dec(v_unused_1636_);
v___x_1629_ = v_s_1611_;
v_isShared_1630_ = v_isSharedCheck_1635_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_one_x3f_1627_);
lean_inc(v_natSMulFn_x3f_1626_);
lean_inc(v_natCastFn_x3f_1625_);
lean_inc(v_intCastFn_x3f_1624_);
lean_inc(v_powFn_x3f_1623_);
lean_inc(v_negFn_x3f_1622_);
lean_inc(v_subFn_x3f_1621_);
lean_inc(v_mulFn_x3f_1620_);
lean_inc(v_addFn_x3f_1619_);
lean_inc(v_charInst_x3f_1617_);
lean_inc(v_semiringInst_1616_);
lean_inc(v_ringInst_1615_);
lean_inc(v_u_1614_);
lean_inc(v_type_1613_);
lean_inc(v_id_1612_);
lean_dec(v_s_1611_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1635_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
lean_object* v___x_1631_; lean_object* v___x_1633_; 
v___x_1631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1631_, 0, v_fn_1610_);
if (v_isShared_1630_ == 0)
{
lean_ctor_set(v___x_1629_, 14, v___x_1631_);
v___x_1633_ = v___x_1629_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v_id_1612_);
lean_ctor_set(v_reuseFailAlloc_1634_, 1, v_type_1613_);
lean_ctor_set(v_reuseFailAlloc_1634_, 2, v_u_1614_);
lean_ctor_set(v_reuseFailAlloc_1634_, 3, v_ringInst_1615_);
lean_ctor_set(v_reuseFailAlloc_1634_, 4, v_semiringInst_1616_);
lean_ctor_set(v_reuseFailAlloc_1634_, 5, v_charInst_x3f_1617_);
lean_ctor_set(v_reuseFailAlloc_1634_, 6, v_addFn_x3f_1619_);
lean_ctor_set(v_reuseFailAlloc_1634_, 7, v_mulFn_x3f_1620_);
lean_ctor_set(v_reuseFailAlloc_1634_, 8, v_subFn_x3f_1621_);
lean_ctor_set(v_reuseFailAlloc_1634_, 9, v_negFn_x3f_1622_);
lean_ctor_set(v_reuseFailAlloc_1634_, 10, v_powFn_x3f_1623_);
lean_ctor_set(v_reuseFailAlloc_1634_, 11, v_intCastFn_x3f_1624_);
lean_ctor_set(v_reuseFailAlloc_1634_, 12, v_natCastFn_x3f_1625_);
lean_ctor_set(v_reuseFailAlloc_1634_, 13, v_natSMulFn_x3f_1626_);
lean_ctor_set(v_reuseFailAlloc_1634_, 14, v___x_1631_);
lean_ctor_set(v_reuseFailAlloc_1634_, 15, v_one_x3f_1627_);
lean_ctor_set_uint8(v_reuseFailAlloc_1634_, sizeof(void*)*16, v_symbolicChar_1618_);
v___x_1633_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
return v___x_1633_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__2(lean_object* v_toPure_1637_, lean_object* v_modifyRing_1638_, lean_object* v_toBind_1639_, lean_object* v_fn_1640_){
_start:
{
lean_object* v___f_1641_; lean_object* v___f_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
lean_inc_ref(v_fn_1640_);
v___f_1641_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1641_, 0, v_fn_1640_);
v___f_1642_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1642_, 0, v_toPure_1637_);
lean_closure_set(v___f_1642_, 1, v_fn_1640_);
v___x_1643_ = lean_apply_1(v_modifyRing_1638_, v___f_1641_);
v___x_1644_ = lean_apply_4(v_toBind_1639_, lean_box(0), lean_box(0), v___x_1643_, v___f_1642_);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1(lean_object* v_toPure_1651_, lean_object* v_inst_1652_, lean_object* v_inst_1653_, lean_object* v_inst_1654_, lean_object* v_toBind_1655_, lean_object* v___f_1656_, lean_object* v_ring_1657_){
_start:
{
lean_object* v_intSMulFn_x3f_1658_; 
v_intSMulFn_x3f_1658_ = lean_ctor_get(v_ring_1657_, 14);
if (lean_obj_tag(v_intSMulFn_x3f_1658_) == 1)
{
lean_object* v_val_1659_; lean_object* v___x_1660_; 
lean_inc_ref(v_intSMulFn_x3f_1658_);
lean_dec_ref(v_ring_1657_);
lean_dec(v___f_1656_);
lean_dec(v_toBind_1655_);
lean_dec_ref(v_inst_1654_);
lean_dec_ref(v_inst_1653_);
lean_dec(v_inst_1652_);
v_val_1659_ = lean_ctor_get(v_intSMulFn_x3f_1658_, 0);
lean_inc(v_val_1659_);
lean_dec_ref_known(v_intSMulFn_x3f_1658_, 1);
v___x_1660_ = lean_apply_2(v_toPure_1651_, lean_box(0), v_val_1659_);
return v___x_1660_;
}
else
{
lean_object* v_type_1661_; lean_object* v_u_1662_; lean_object* v_ringInst_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
lean_dec(v_toPure_1651_);
v_type_1661_ = lean_ctor_get(v_ring_1657_, 1);
lean_inc_ref_n(v_type_1661_, 2);
v_u_1662_ = lean_ctor_get(v_ring_1657_, 2);
lean_inc_n(v_u_1662_, 2);
v_ringInst_1663_ = lean_ctor_get(v_ring_1657_, 3);
lean_inc_ref(v_ringInst_1663_);
lean_dec_ref(v_ring_1657_);
v___x_1664_ = l_Lean_Int_mkType;
v___x_1665_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1));
v___x_1666_ = lean_box(0);
v___x_1667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1667_, 0, v_u_1662_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = l_Lean_mkConst(v___x_1665_, v___x_1667_);
v___x_1669_ = l_Lean_mkAppB(v___x_1668_, v_type_1661_, v_ringInst_1663_);
v___x_1670_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1652_, v_inst_1653_, v_inst_1654_, v_u_1662_, v_type_1661_, v___x_1664_, v___x_1669_);
v___x_1671_ = lean_apply_4(v_toBind_1655_, lean_box(0), lean_box(0), v___x_1670_, v___f_1656_);
return v___x_1671_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg(lean_object* v_inst_1672_, lean_object* v_inst_1673_, lean_object* v_inst_1674_, lean_object* v_inst_1675_){
_start:
{
lean_object* v_toApplicative_1676_; lean_object* v_toBind_1677_; lean_object* v_getRing_1678_; lean_object* v_modifyRing_1679_; lean_object* v_toPure_1680_; lean_object* v___f_1681_; lean_object* v___f_1682_; lean_object* v___x_1683_; 
v_toApplicative_1676_ = lean_ctor_get(v_inst_1673_, 0);
v_toBind_1677_ = lean_ctor_get(v_inst_1673_, 1);
lean_inc_n(v_toBind_1677_, 3);
v_getRing_1678_ = lean_ctor_get(v_inst_1675_, 0);
lean_inc(v_getRing_1678_);
v_modifyRing_1679_ = lean_ctor_get(v_inst_1675_, 1);
lean_inc(v_modifyRing_1679_);
lean_dec_ref(v_inst_1675_);
v_toPure_1680_ = lean_ctor_get(v_toApplicative_1676_, 1);
lean_inc_n(v_toPure_1680_, 2);
v___f_1681_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1681_, 0, v_toPure_1680_);
lean_closure_set(v___f_1681_, 1, v_modifyRing_1679_);
lean_closure_set(v___f_1681_, 2, v_toBind_1677_);
v___f_1682_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1), 7, 6);
lean_closure_set(v___f_1682_, 0, v_toPure_1680_);
lean_closure_set(v___f_1682_, 1, v_inst_1672_);
lean_closure_set(v___f_1682_, 2, v_inst_1673_);
lean_closure_set(v___f_1682_, 3, v_inst_1674_);
lean_closure_set(v___f_1682_, 4, v_toBind_1677_);
lean_closure_set(v___f_1682_, 5, v___f_1681_);
v___x_1683_ = lean_apply_4(v_toBind_1677_, lean_box(0), lean_box(0), v_getRing_1678_, v___f_1682_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn(lean_object* v_m_1684_, lean_object* v_inst_1685_, lean_object* v_inst_1686_, lean_object* v_inst_1687_, lean_object* v_inst_1688_){
_start:
{
lean_object* v___x_1689_; 
v___x_1689_ = l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg(v_inst_1685_, v_inst_1686_, v_inst_1687_, v_inst_1688_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__0(lean_object* v_addFn_1690_, lean_object* v_s_1691_){
_start:
{
lean_object* v_id_1692_; lean_object* v_type_1693_; lean_object* v_u_1694_; lean_object* v_ringInst_1695_; lean_object* v_semiringInst_1696_; lean_object* v_charInst_x3f_1697_; uint8_t v_symbolicChar_1698_; lean_object* v_mulFn_x3f_1699_; lean_object* v_subFn_x3f_1700_; lean_object* v_negFn_x3f_1701_; lean_object* v_powFn_x3f_1702_; lean_object* v_intCastFn_x3f_1703_; lean_object* v_natCastFn_x3f_1704_; lean_object* v_natSMulFn_x3f_1705_; lean_object* v_intSMulFn_x3f_1706_; lean_object* v_one_x3f_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1715_; 
v_id_1692_ = lean_ctor_get(v_s_1691_, 0);
v_type_1693_ = lean_ctor_get(v_s_1691_, 1);
v_u_1694_ = lean_ctor_get(v_s_1691_, 2);
v_ringInst_1695_ = lean_ctor_get(v_s_1691_, 3);
v_semiringInst_1696_ = lean_ctor_get(v_s_1691_, 4);
v_charInst_x3f_1697_ = lean_ctor_get(v_s_1691_, 5);
v_symbolicChar_1698_ = lean_ctor_get_uint8(v_s_1691_, sizeof(void*)*16);
v_mulFn_x3f_1699_ = lean_ctor_get(v_s_1691_, 7);
v_subFn_x3f_1700_ = lean_ctor_get(v_s_1691_, 8);
v_negFn_x3f_1701_ = lean_ctor_get(v_s_1691_, 9);
v_powFn_x3f_1702_ = lean_ctor_get(v_s_1691_, 10);
v_intCastFn_x3f_1703_ = lean_ctor_get(v_s_1691_, 11);
v_natCastFn_x3f_1704_ = lean_ctor_get(v_s_1691_, 12);
v_natSMulFn_x3f_1705_ = lean_ctor_get(v_s_1691_, 13);
v_intSMulFn_x3f_1706_ = lean_ctor_get(v_s_1691_, 14);
v_one_x3f_1707_ = lean_ctor_get(v_s_1691_, 15);
v_isSharedCheck_1715_ = !lean_is_exclusive(v_s_1691_);
if (v_isSharedCheck_1715_ == 0)
{
lean_object* v_unused_1716_; 
v_unused_1716_ = lean_ctor_get(v_s_1691_, 6);
lean_dec(v_unused_1716_);
v___x_1709_ = v_s_1691_;
v_isShared_1710_ = v_isSharedCheck_1715_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_one_x3f_1707_);
lean_inc(v_intSMulFn_x3f_1706_);
lean_inc(v_natSMulFn_x3f_1705_);
lean_inc(v_natCastFn_x3f_1704_);
lean_inc(v_intCastFn_x3f_1703_);
lean_inc(v_powFn_x3f_1702_);
lean_inc(v_negFn_x3f_1701_);
lean_inc(v_subFn_x3f_1700_);
lean_inc(v_mulFn_x3f_1699_);
lean_inc(v_charInst_x3f_1697_);
lean_inc(v_semiringInst_1696_);
lean_inc(v_ringInst_1695_);
lean_inc(v_u_1694_);
lean_inc(v_type_1693_);
lean_inc(v_id_1692_);
lean_dec(v_s_1691_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1715_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v___x_1711_; lean_object* v___x_1713_; 
v___x_1711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1711_, 0, v_addFn_1690_);
if (v_isShared_1710_ == 0)
{
lean_ctor_set(v___x_1709_, 6, v___x_1711_);
v___x_1713_ = v___x_1709_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_id_1692_);
lean_ctor_set(v_reuseFailAlloc_1714_, 1, v_type_1693_);
lean_ctor_set(v_reuseFailAlloc_1714_, 2, v_u_1694_);
lean_ctor_set(v_reuseFailAlloc_1714_, 3, v_ringInst_1695_);
lean_ctor_set(v_reuseFailAlloc_1714_, 4, v_semiringInst_1696_);
lean_ctor_set(v_reuseFailAlloc_1714_, 5, v_charInst_x3f_1697_);
lean_ctor_set(v_reuseFailAlloc_1714_, 6, v___x_1711_);
lean_ctor_set(v_reuseFailAlloc_1714_, 7, v_mulFn_x3f_1699_);
lean_ctor_set(v_reuseFailAlloc_1714_, 8, v_subFn_x3f_1700_);
lean_ctor_set(v_reuseFailAlloc_1714_, 9, v_negFn_x3f_1701_);
lean_ctor_set(v_reuseFailAlloc_1714_, 10, v_powFn_x3f_1702_);
lean_ctor_set(v_reuseFailAlloc_1714_, 11, v_intCastFn_x3f_1703_);
lean_ctor_set(v_reuseFailAlloc_1714_, 12, v_natCastFn_x3f_1704_);
lean_ctor_set(v_reuseFailAlloc_1714_, 13, v_natSMulFn_x3f_1705_);
lean_ctor_set(v_reuseFailAlloc_1714_, 14, v_intSMulFn_x3f_1706_);
lean_ctor_set(v_reuseFailAlloc_1714_, 15, v_one_x3f_1707_);
lean_ctor_set_uint8(v_reuseFailAlloc_1714_, sizeof(void*)*16, v_symbolicChar_1698_);
v___x_1713_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
return v___x_1713_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1(lean_object* v_toPure_1717_, lean_object* v_addFn_1718_, lean_object* v_____r_1719_){
_start:
{
lean_object* v___x_1720_; 
v___x_1720_ = lean_apply_2(v_toPure_1717_, lean_box(0), v_addFn_1718_);
return v___x_1720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__2(lean_object* v_toPure_1721_, lean_object* v_modifyRing_1722_, lean_object* v_toBind_1723_, lean_object* v_addFn_1724_){
_start:
{
lean_object* v___f_1725_; lean_object* v___f_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
lean_inc_ref(v_addFn_1724_);
v___f_1725_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1725_, 0, v_addFn_1724_);
v___f_1726_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1726_, 0, v_toPure_1721_);
lean_closure_set(v___f_1726_, 1, v_addFn_1724_);
v___x_1727_ = lean_apply_1(v_modifyRing_1722_, v___f_1725_);
v___x_1728_ = lean_apply_4(v_toBind_1723_, lean_box(0), lean_box(0), v___x_1727_, v___f_1726_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3(lean_object* v_toPure_1734_, lean_object* v_inst_1735_, lean_object* v_inst_1736_, lean_object* v_inst_1737_, lean_object* v_inst_1738_, lean_object* v_toBind_1739_, lean_object* v___f_1740_, lean_object* v_ring_1741_){
_start:
{
lean_object* v_addFn_x3f_1742_; 
v_addFn_x3f_1742_ = lean_ctor_get(v_ring_1741_, 6);
if (lean_obj_tag(v_addFn_x3f_1742_) == 1)
{
lean_object* v_val_1743_; lean_object* v___x_1744_; 
lean_inc_ref(v_addFn_x3f_1742_);
lean_dec_ref(v_ring_1741_);
lean_dec(v___f_1740_);
lean_dec(v_toBind_1739_);
lean_dec_ref(v_inst_1738_);
lean_dec_ref(v_inst_1737_);
lean_dec_ref(v_inst_1736_);
lean_dec(v_inst_1735_);
v_val_1743_ = lean_ctor_get(v_addFn_x3f_1742_, 0);
lean_inc(v_val_1743_);
lean_dec_ref_known(v_addFn_x3f_1742_, 1);
v___x_1744_ = lean_apply_2(v_toPure_1734_, lean_box(0), v_val_1743_);
return v___x_1744_;
}
else
{
lean_object* v_type_1745_; lean_object* v_u_1746_; lean_object* v_semiringInst_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v_expectedInst_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; 
lean_dec(v_toPure_1734_);
v_type_1745_ = lean_ctor_get(v_ring_1741_, 1);
lean_inc_ref_n(v_type_1745_, 3);
v_u_1746_ = lean_ctor_get(v_ring_1741_, 2);
lean_inc_n(v_u_1746_, 2);
v_semiringInst_1747_ = lean_ctor_get(v_ring_1741_, 4);
lean_inc_ref(v_semiringInst_1747_);
lean_dec_ref(v_ring_1741_);
v___x_1748_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_1749_ = lean_box(0);
v___x_1750_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1750_, 0, v_u_1746_);
lean_ctor_set(v___x_1750_, 1, v___x_1749_);
lean_inc_ref(v___x_1750_);
v___x_1751_ = l_Lean_mkConst(v___x_1748_, v___x_1750_);
v___x_1752_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0));
v___x_1753_ = l_Lean_mkConst(v___x_1752_, v___x_1750_);
v___x_1754_ = l_Lean_mkAppB(v___x_1753_, v_type_1745_, v_semiringInst_1747_);
v_expectedInst_1755_ = l_Lean_mkAppB(v___x_1751_, v_type_1745_, v___x_1754_);
v___x_1756_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_1757_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_1758_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1735_, v_inst_1736_, v_inst_1737_, v_inst_1738_, v_type_1745_, v_u_1746_, v___x_1756_, v___x_1757_, v_expectedInst_1755_);
v___x_1759_ = lean_apply_4(v_toBind_1739_, lean_box(0), lean_box(0), v___x_1758_, v___f_1740_);
return v___x_1759_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg(lean_object* v_inst_1760_, lean_object* v_inst_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_, lean_object* v_inst_1764_){
_start:
{
lean_object* v_toApplicative_1765_; lean_object* v_toBind_1766_; lean_object* v_getRing_1767_; lean_object* v_modifyRing_1768_; lean_object* v_toPure_1769_; lean_object* v___f_1770_; lean_object* v___f_1771_; lean_object* v___x_1772_; 
v_toApplicative_1765_ = lean_ctor_get(v_inst_1762_, 0);
v_toBind_1766_ = lean_ctor_get(v_inst_1762_, 1);
lean_inc_n(v_toBind_1766_, 3);
v_getRing_1767_ = lean_ctor_get(v_inst_1764_, 0);
lean_inc(v_getRing_1767_);
v_modifyRing_1768_ = lean_ctor_get(v_inst_1764_, 1);
lean_inc(v_modifyRing_1768_);
lean_dec_ref(v_inst_1764_);
v_toPure_1769_ = lean_ctor_get(v_toApplicative_1765_, 1);
lean_inc_n(v_toPure_1769_, 2);
v___f_1770_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1770_, 0, v_toPure_1769_);
lean_closure_set(v___f_1770_, 1, v_modifyRing_1768_);
lean_closure_set(v___f_1770_, 2, v_toBind_1766_);
v___f_1771_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1771_, 0, v_toPure_1769_);
lean_closure_set(v___f_1771_, 1, v_inst_1760_);
lean_closure_set(v___f_1771_, 2, v_inst_1761_);
lean_closure_set(v___f_1771_, 3, v_inst_1762_);
lean_closure_set(v___f_1771_, 4, v_inst_1763_);
lean_closure_set(v___f_1771_, 5, v_toBind_1766_);
lean_closure_set(v___f_1771_, 6, v___f_1770_);
v___x_1772_ = lean_apply_4(v_toBind_1766_, lean_box(0), lean_box(0), v_getRing_1767_, v___f_1771_);
return v___x_1772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn(lean_object* v_m_1773_, lean_object* v_inst_1774_, lean_object* v_inst_1775_, lean_object* v_inst_1776_, lean_object* v_inst_1777_, lean_object* v_inst_1778_){
_start:
{
lean_object* v___x_1779_; 
v___x_1779_ = l_Lean_Meta_Sym_Arith_getAddFn___redArg(v_inst_1774_, v_inst_1775_, v_inst_1776_, v_inst_1777_, v_inst_1778_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__0(lean_object* v_mulFn_1780_, lean_object* v_s_1781_){
_start:
{
lean_object* v_id_1782_; lean_object* v_type_1783_; lean_object* v_u_1784_; lean_object* v_ringInst_1785_; lean_object* v_semiringInst_1786_; lean_object* v_charInst_x3f_1787_; uint8_t v_symbolicChar_1788_; lean_object* v_addFn_x3f_1789_; lean_object* v_subFn_x3f_1790_; lean_object* v_negFn_x3f_1791_; lean_object* v_powFn_x3f_1792_; lean_object* v_intCastFn_x3f_1793_; lean_object* v_natCastFn_x3f_1794_; lean_object* v_natSMulFn_x3f_1795_; lean_object* v_intSMulFn_x3f_1796_; lean_object* v_one_x3f_1797_; lean_object* v___x_1799_; uint8_t v_isShared_1800_; uint8_t v_isSharedCheck_1805_; 
v_id_1782_ = lean_ctor_get(v_s_1781_, 0);
v_type_1783_ = lean_ctor_get(v_s_1781_, 1);
v_u_1784_ = lean_ctor_get(v_s_1781_, 2);
v_ringInst_1785_ = lean_ctor_get(v_s_1781_, 3);
v_semiringInst_1786_ = lean_ctor_get(v_s_1781_, 4);
v_charInst_x3f_1787_ = lean_ctor_get(v_s_1781_, 5);
v_symbolicChar_1788_ = lean_ctor_get_uint8(v_s_1781_, sizeof(void*)*16);
v_addFn_x3f_1789_ = lean_ctor_get(v_s_1781_, 6);
v_subFn_x3f_1790_ = lean_ctor_get(v_s_1781_, 8);
v_negFn_x3f_1791_ = lean_ctor_get(v_s_1781_, 9);
v_powFn_x3f_1792_ = lean_ctor_get(v_s_1781_, 10);
v_intCastFn_x3f_1793_ = lean_ctor_get(v_s_1781_, 11);
v_natCastFn_x3f_1794_ = lean_ctor_get(v_s_1781_, 12);
v_natSMulFn_x3f_1795_ = lean_ctor_get(v_s_1781_, 13);
v_intSMulFn_x3f_1796_ = lean_ctor_get(v_s_1781_, 14);
v_one_x3f_1797_ = lean_ctor_get(v_s_1781_, 15);
v_isSharedCheck_1805_ = !lean_is_exclusive(v_s_1781_);
if (v_isSharedCheck_1805_ == 0)
{
lean_object* v_unused_1806_; 
v_unused_1806_ = lean_ctor_get(v_s_1781_, 7);
lean_dec(v_unused_1806_);
v___x_1799_ = v_s_1781_;
v_isShared_1800_ = v_isSharedCheck_1805_;
goto v_resetjp_1798_;
}
else
{
lean_inc(v_one_x3f_1797_);
lean_inc(v_intSMulFn_x3f_1796_);
lean_inc(v_natSMulFn_x3f_1795_);
lean_inc(v_natCastFn_x3f_1794_);
lean_inc(v_intCastFn_x3f_1793_);
lean_inc(v_powFn_x3f_1792_);
lean_inc(v_negFn_x3f_1791_);
lean_inc(v_subFn_x3f_1790_);
lean_inc(v_addFn_x3f_1789_);
lean_inc(v_charInst_x3f_1787_);
lean_inc(v_semiringInst_1786_);
lean_inc(v_ringInst_1785_);
lean_inc(v_u_1784_);
lean_inc(v_type_1783_);
lean_inc(v_id_1782_);
lean_dec(v_s_1781_);
v___x_1799_ = lean_box(0);
v_isShared_1800_ = v_isSharedCheck_1805_;
goto v_resetjp_1798_;
}
v_resetjp_1798_:
{
lean_object* v___x_1801_; lean_object* v___x_1803_; 
v___x_1801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1801_, 0, v_mulFn_1780_);
if (v_isShared_1800_ == 0)
{
lean_ctor_set(v___x_1799_, 7, v___x_1801_);
v___x_1803_ = v___x_1799_;
goto v_reusejp_1802_;
}
else
{
lean_object* v_reuseFailAlloc_1804_; 
v_reuseFailAlloc_1804_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1804_, 0, v_id_1782_);
lean_ctor_set(v_reuseFailAlloc_1804_, 1, v_type_1783_);
lean_ctor_set(v_reuseFailAlloc_1804_, 2, v_u_1784_);
lean_ctor_set(v_reuseFailAlloc_1804_, 3, v_ringInst_1785_);
lean_ctor_set(v_reuseFailAlloc_1804_, 4, v_semiringInst_1786_);
lean_ctor_set(v_reuseFailAlloc_1804_, 5, v_charInst_x3f_1787_);
lean_ctor_set(v_reuseFailAlloc_1804_, 6, v_addFn_x3f_1789_);
lean_ctor_set(v_reuseFailAlloc_1804_, 7, v___x_1801_);
lean_ctor_set(v_reuseFailAlloc_1804_, 8, v_subFn_x3f_1790_);
lean_ctor_set(v_reuseFailAlloc_1804_, 9, v_negFn_x3f_1791_);
lean_ctor_set(v_reuseFailAlloc_1804_, 10, v_powFn_x3f_1792_);
lean_ctor_set(v_reuseFailAlloc_1804_, 11, v_intCastFn_x3f_1793_);
lean_ctor_set(v_reuseFailAlloc_1804_, 12, v_natCastFn_x3f_1794_);
lean_ctor_set(v_reuseFailAlloc_1804_, 13, v_natSMulFn_x3f_1795_);
lean_ctor_set(v_reuseFailAlloc_1804_, 14, v_intSMulFn_x3f_1796_);
lean_ctor_set(v_reuseFailAlloc_1804_, 15, v_one_x3f_1797_);
lean_ctor_set_uint8(v_reuseFailAlloc_1804_, sizeof(void*)*16, v_symbolicChar_1788_);
v___x_1803_ = v_reuseFailAlloc_1804_;
goto v_reusejp_1802_;
}
v_reusejp_1802_:
{
return v___x_1803_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1(lean_object* v_toPure_1807_, lean_object* v_mulFn_1808_, lean_object* v_____r_1809_){
_start:
{
lean_object* v___x_1810_; 
v___x_1810_ = lean_apply_2(v_toPure_1807_, lean_box(0), v_mulFn_1808_);
return v___x_1810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__2(lean_object* v_toPure_1811_, lean_object* v_modifyRing_1812_, lean_object* v_toBind_1813_, lean_object* v_mulFn_1814_){
_start:
{
lean_object* v___f_1815_; lean_object* v___f_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; 
lean_inc_ref(v_mulFn_1814_);
v___f_1815_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1815_, 0, v_mulFn_1814_);
v___f_1816_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1816_, 0, v_toPure_1811_);
lean_closure_set(v___f_1816_, 1, v_mulFn_1814_);
v___x_1817_ = lean_apply_1(v_modifyRing_1812_, v___f_1815_);
v___x_1818_ = lean_apply_4(v_toBind_1813_, lean_box(0), lean_box(0), v___x_1817_, v___f_1816_);
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3(lean_object* v_toPure_1835_, lean_object* v_inst_1836_, lean_object* v_inst_1837_, lean_object* v_inst_1838_, lean_object* v_inst_1839_, lean_object* v_toBind_1840_, lean_object* v___f_1841_, lean_object* v_ring_1842_){
_start:
{
lean_object* v_mulFn_x3f_1843_; 
v_mulFn_x3f_1843_ = lean_ctor_get(v_ring_1842_, 7);
if (lean_obj_tag(v_mulFn_x3f_1843_) == 1)
{
lean_object* v_val_1844_; lean_object* v___x_1845_; 
lean_inc_ref(v_mulFn_x3f_1843_);
lean_dec_ref(v_ring_1842_);
lean_dec(v___f_1841_);
lean_dec(v_toBind_1840_);
lean_dec_ref(v_inst_1839_);
lean_dec_ref(v_inst_1838_);
lean_dec_ref(v_inst_1837_);
lean_dec(v_inst_1836_);
v_val_1844_ = lean_ctor_get(v_mulFn_x3f_1843_, 0);
lean_inc(v_val_1844_);
lean_dec_ref_known(v_mulFn_x3f_1843_, 1);
v___x_1845_ = lean_apply_2(v_toPure_1835_, lean_box(0), v_val_1844_);
return v___x_1845_;
}
else
{
lean_object* v_type_1846_; lean_object* v_u_1847_; lean_object* v_semiringInst_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v_expectedInst_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; 
lean_dec(v_toPure_1835_);
v_type_1846_ = lean_ctor_get(v_ring_1842_, 1);
lean_inc_ref_n(v_type_1846_, 3);
v_u_1847_ = lean_ctor_get(v_ring_1842_, 2);
lean_inc_n(v_u_1847_, 2);
v_semiringInst_1848_ = lean_ctor_get(v_ring_1842_, 4);
lean_inc_ref(v_semiringInst_1848_);
lean_dec_ref(v_ring_1842_);
v___x_1849_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1));
v___x_1850_ = lean_box(0);
v___x_1851_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1851_, 0, v_u_1847_);
lean_ctor_set(v___x_1851_, 1, v___x_1850_);
lean_inc_ref(v___x_1851_);
v___x_1852_ = l_Lean_mkConst(v___x_1849_, v___x_1851_);
v___x_1853_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3));
v___x_1854_ = l_Lean_mkConst(v___x_1853_, v___x_1851_);
v___x_1855_ = l_Lean_mkAppB(v___x_1854_, v_type_1846_, v_semiringInst_1848_);
v_expectedInst_1856_ = l_Lean_mkAppB(v___x_1852_, v_type_1846_, v___x_1855_);
v___x_1857_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5));
v___x_1858_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7));
v___x_1859_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1836_, v_inst_1837_, v_inst_1838_, v_inst_1839_, v_type_1846_, v_u_1847_, v___x_1857_, v___x_1858_, v_expectedInst_1856_);
v___x_1860_ = lean_apply_4(v_toBind_1840_, lean_box(0), lean_box(0), v___x_1859_, v___f_1841_);
return v___x_1860_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg(lean_object* v_inst_1861_, lean_object* v_inst_1862_, lean_object* v_inst_1863_, lean_object* v_inst_1864_, lean_object* v_inst_1865_){
_start:
{
lean_object* v_toApplicative_1866_; lean_object* v_toBind_1867_; lean_object* v_getRing_1868_; lean_object* v_modifyRing_1869_; lean_object* v_toPure_1870_; lean_object* v___f_1871_; lean_object* v___f_1872_; lean_object* v___x_1873_; 
v_toApplicative_1866_ = lean_ctor_get(v_inst_1863_, 0);
v_toBind_1867_ = lean_ctor_get(v_inst_1863_, 1);
lean_inc_n(v_toBind_1867_, 3);
v_getRing_1868_ = lean_ctor_get(v_inst_1865_, 0);
lean_inc(v_getRing_1868_);
v_modifyRing_1869_ = lean_ctor_get(v_inst_1865_, 1);
lean_inc(v_modifyRing_1869_);
lean_dec_ref(v_inst_1865_);
v_toPure_1870_ = lean_ctor_get(v_toApplicative_1866_, 1);
lean_inc_n(v_toPure_1870_, 2);
v___f_1871_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1871_, 0, v_toPure_1870_);
lean_closure_set(v___f_1871_, 1, v_modifyRing_1869_);
lean_closure_set(v___f_1871_, 2, v_toBind_1867_);
v___f_1872_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1872_, 0, v_toPure_1870_);
lean_closure_set(v___f_1872_, 1, v_inst_1861_);
lean_closure_set(v___f_1872_, 2, v_inst_1862_);
lean_closure_set(v___f_1872_, 3, v_inst_1863_);
lean_closure_set(v___f_1872_, 4, v_inst_1864_);
lean_closure_set(v___f_1872_, 5, v_toBind_1867_);
lean_closure_set(v___f_1872_, 6, v___f_1871_);
v___x_1873_ = lean_apply_4(v_toBind_1867_, lean_box(0), lean_box(0), v_getRing_1868_, v___f_1872_);
return v___x_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn(lean_object* v_m_1874_, lean_object* v_inst_1875_, lean_object* v_inst_1876_, lean_object* v_inst_1877_, lean_object* v_inst_1878_, lean_object* v_inst_1879_){
_start:
{
lean_object* v___x_1880_; 
v___x_1880_ = l_Lean_Meta_Sym_Arith_getMulFn___redArg(v_inst_1875_, v_inst_1876_, v_inst_1877_, v_inst_1878_, v_inst_1879_);
return v___x_1880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__0(lean_object* v_subFn_1881_, lean_object* v_s_1882_){
_start:
{
lean_object* v_id_1883_; lean_object* v_type_1884_; lean_object* v_u_1885_; lean_object* v_ringInst_1886_; lean_object* v_semiringInst_1887_; lean_object* v_charInst_x3f_1888_; uint8_t v_symbolicChar_1889_; lean_object* v_addFn_x3f_1890_; lean_object* v_mulFn_x3f_1891_; lean_object* v_negFn_x3f_1892_; lean_object* v_powFn_x3f_1893_; lean_object* v_intCastFn_x3f_1894_; lean_object* v_natCastFn_x3f_1895_; lean_object* v_natSMulFn_x3f_1896_; lean_object* v_intSMulFn_x3f_1897_; lean_object* v_one_x3f_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1906_; 
v_id_1883_ = lean_ctor_get(v_s_1882_, 0);
v_type_1884_ = lean_ctor_get(v_s_1882_, 1);
v_u_1885_ = lean_ctor_get(v_s_1882_, 2);
v_ringInst_1886_ = lean_ctor_get(v_s_1882_, 3);
v_semiringInst_1887_ = lean_ctor_get(v_s_1882_, 4);
v_charInst_x3f_1888_ = lean_ctor_get(v_s_1882_, 5);
v_symbolicChar_1889_ = lean_ctor_get_uint8(v_s_1882_, sizeof(void*)*16);
v_addFn_x3f_1890_ = lean_ctor_get(v_s_1882_, 6);
v_mulFn_x3f_1891_ = lean_ctor_get(v_s_1882_, 7);
v_negFn_x3f_1892_ = lean_ctor_get(v_s_1882_, 9);
v_powFn_x3f_1893_ = lean_ctor_get(v_s_1882_, 10);
v_intCastFn_x3f_1894_ = lean_ctor_get(v_s_1882_, 11);
v_natCastFn_x3f_1895_ = lean_ctor_get(v_s_1882_, 12);
v_natSMulFn_x3f_1896_ = lean_ctor_get(v_s_1882_, 13);
v_intSMulFn_x3f_1897_ = lean_ctor_get(v_s_1882_, 14);
v_one_x3f_1898_ = lean_ctor_get(v_s_1882_, 15);
v_isSharedCheck_1906_ = !lean_is_exclusive(v_s_1882_);
if (v_isSharedCheck_1906_ == 0)
{
lean_object* v_unused_1907_; 
v_unused_1907_ = lean_ctor_get(v_s_1882_, 8);
lean_dec(v_unused_1907_);
v___x_1900_ = v_s_1882_;
v_isShared_1901_ = v_isSharedCheck_1906_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_one_x3f_1898_);
lean_inc(v_intSMulFn_x3f_1897_);
lean_inc(v_natSMulFn_x3f_1896_);
lean_inc(v_natCastFn_x3f_1895_);
lean_inc(v_intCastFn_x3f_1894_);
lean_inc(v_powFn_x3f_1893_);
lean_inc(v_negFn_x3f_1892_);
lean_inc(v_mulFn_x3f_1891_);
lean_inc(v_addFn_x3f_1890_);
lean_inc(v_charInst_x3f_1888_);
lean_inc(v_semiringInst_1887_);
lean_inc(v_ringInst_1886_);
lean_inc(v_u_1885_);
lean_inc(v_type_1884_);
lean_inc(v_id_1883_);
lean_dec(v_s_1882_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1906_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v___x_1902_; lean_object* v___x_1904_; 
v___x_1902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1902_, 0, v_subFn_1881_);
if (v_isShared_1901_ == 0)
{
lean_ctor_set(v___x_1900_, 8, v___x_1902_);
v___x_1904_ = v___x_1900_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1905_; 
v_reuseFailAlloc_1905_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1905_, 0, v_id_1883_);
lean_ctor_set(v_reuseFailAlloc_1905_, 1, v_type_1884_);
lean_ctor_set(v_reuseFailAlloc_1905_, 2, v_u_1885_);
lean_ctor_set(v_reuseFailAlloc_1905_, 3, v_ringInst_1886_);
lean_ctor_set(v_reuseFailAlloc_1905_, 4, v_semiringInst_1887_);
lean_ctor_set(v_reuseFailAlloc_1905_, 5, v_charInst_x3f_1888_);
lean_ctor_set(v_reuseFailAlloc_1905_, 6, v_addFn_x3f_1890_);
lean_ctor_set(v_reuseFailAlloc_1905_, 7, v_mulFn_x3f_1891_);
lean_ctor_set(v_reuseFailAlloc_1905_, 8, v___x_1902_);
lean_ctor_set(v_reuseFailAlloc_1905_, 9, v_negFn_x3f_1892_);
lean_ctor_set(v_reuseFailAlloc_1905_, 10, v_powFn_x3f_1893_);
lean_ctor_set(v_reuseFailAlloc_1905_, 11, v_intCastFn_x3f_1894_);
lean_ctor_set(v_reuseFailAlloc_1905_, 12, v_natCastFn_x3f_1895_);
lean_ctor_set(v_reuseFailAlloc_1905_, 13, v_natSMulFn_x3f_1896_);
lean_ctor_set(v_reuseFailAlloc_1905_, 14, v_intSMulFn_x3f_1897_);
lean_ctor_set(v_reuseFailAlloc_1905_, 15, v_one_x3f_1898_);
lean_ctor_set_uint8(v_reuseFailAlloc_1905_, sizeof(void*)*16, v_symbolicChar_1889_);
v___x_1904_ = v_reuseFailAlloc_1905_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
return v___x_1904_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__1(lean_object* v_toPure_1908_, lean_object* v_subFn_1909_, lean_object* v_____r_1910_){
_start:
{
lean_object* v___x_1911_; 
v___x_1911_ = lean_apply_2(v_toPure_1908_, lean_box(0), v_subFn_1909_);
return v___x_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__2(lean_object* v_toPure_1912_, lean_object* v_modifyRing_1913_, lean_object* v_toBind_1914_, lean_object* v_subFn_1915_){
_start:
{
lean_object* v___f_1916_; lean_object* v___f_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
lean_inc_ref(v_subFn_1915_);
v___f_1916_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1916_, 0, v_subFn_1915_);
v___f_1917_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1917_, 0, v_toPure_1912_);
lean_closure_set(v___f_1917_, 1, v_subFn_1915_);
v___x_1918_ = lean_apply_1(v_modifyRing_1913_, v___f_1916_);
v___x_1919_ = lean_apply_4(v_toBind_1914_, lean_box(0), lean_box(0), v___x_1918_, v___f_1917_);
return v___x_1919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3(lean_object* v_toPure_1925_, lean_object* v_inst_1926_, lean_object* v_inst_1927_, lean_object* v_inst_1928_, lean_object* v_inst_1929_, lean_object* v_toBind_1930_, lean_object* v___f_1931_, lean_object* v_ring_1932_){
_start:
{
lean_object* v_subFn_x3f_1933_; 
v_subFn_x3f_1933_ = lean_ctor_get(v_ring_1932_, 8);
if (lean_obj_tag(v_subFn_x3f_1933_) == 1)
{
lean_object* v_val_1934_; lean_object* v___x_1935_; 
lean_inc_ref(v_subFn_x3f_1933_);
lean_dec_ref(v_ring_1932_);
lean_dec(v___f_1931_);
lean_dec(v_toBind_1930_);
lean_dec_ref(v_inst_1929_);
lean_dec_ref(v_inst_1928_);
lean_dec_ref(v_inst_1927_);
lean_dec(v_inst_1926_);
v_val_1934_ = lean_ctor_get(v_subFn_x3f_1933_, 0);
lean_inc(v_val_1934_);
lean_dec_ref_known(v_subFn_x3f_1933_, 1);
v___x_1935_ = lean_apply_2(v_toPure_1925_, lean_box(0), v_val_1934_);
return v___x_1935_;
}
else
{
lean_object* v_type_1936_; lean_object* v_u_1937_; lean_object* v_ringInst_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v_expectedInst_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; 
lean_dec(v_toPure_1925_);
v_type_1936_ = lean_ctor_get(v_ring_1932_, 1);
lean_inc_ref_n(v_type_1936_, 3);
v_u_1937_ = lean_ctor_get(v_ring_1932_, 2);
lean_inc_n(v_u_1937_, 2);
v_ringInst_1938_ = lean_ctor_get(v_ring_1932_, 3);
lean_inc_ref(v_ringInst_1938_);
lean_dec_ref(v_ring_1932_);
v___x_1939_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7));
v___x_1940_ = lean_box(0);
v___x_1941_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1941_, 0, v_u_1937_);
lean_ctor_set(v___x_1941_, 1, v___x_1940_);
lean_inc_ref(v___x_1941_);
v___x_1942_ = l_Lean_mkConst(v___x_1939_, v___x_1941_);
v___x_1943_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0));
v___x_1944_ = l_Lean_mkConst(v___x_1943_, v___x_1941_);
v___x_1945_ = l_Lean_mkAppB(v___x_1944_, v_type_1936_, v_ringInst_1938_);
v_expectedInst_1946_ = l_Lean_mkAppB(v___x_1942_, v_type_1936_, v___x_1945_);
v___x_1947_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3));
v___x_1948_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5));
v___x_1949_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1926_, v_inst_1927_, v_inst_1928_, v_inst_1929_, v_type_1936_, v_u_1937_, v___x_1947_, v___x_1948_, v_expectedInst_1946_);
v___x_1950_ = lean_apply_4(v_toBind_1930_, lean_box(0), lean_box(0), v___x_1949_, v___f_1931_);
return v___x_1950_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg(lean_object* v_inst_1951_, lean_object* v_inst_1952_, lean_object* v_inst_1953_, lean_object* v_inst_1954_, lean_object* v_inst_1955_){
_start:
{
lean_object* v_toApplicative_1956_; lean_object* v_toBind_1957_; lean_object* v_getRing_1958_; lean_object* v_modifyRing_1959_; lean_object* v_toPure_1960_; lean_object* v___f_1961_; lean_object* v___f_1962_; lean_object* v___x_1963_; 
v_toApplicative_1956_ = lean_ctor_get(v_inst_1953_, 0);
v_toBind_1957_ = lean_ctor_get(v_inst_1953_, 1);
lean_inc_n(v_toBind_1957_, 3);
v_getRing_1958_ = lean_ctor_get(v_inst_1955_, 0);
lean_inc(v_getRing_1958_);
v_modifyRing_1959_ = lean_ctor_get(v_inst_1955_, 1);
lean_inc(v_modifyRing_1959_);
lean_dec_ref(v_inst_1955_);
v_toPure_1960_ = lean_ctor_get(v_toApplicative_1956_, 1);
lean_inc_n(v_toPure_1960_, 2);
v___f_1961_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1961_, 0, v_toPure_1960_);
lean_closure_set(v___f_1961_, 1, v_modifyRing_1959_);
lean_closure_set(v___f_1961_, 2, v_toBind_1957_);
v___f_1962_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1962_, 0, v_toPure_1960_);
lean_closure_set(v___f_1962_, 1, v_inst_1951_);
lean_closure_set(v___f_1962_, 2, v_inst_1952_);
lean_closure_set(v___f_1962_, 3, v_inst_1953_);
lean_closure_set(v___f_1962_, 4, v_inst_1954_);
lean_closure_set(v___f_1962_, 5, v_toBind_1957_);
lean_closure_set(v___f_1962_, 6, v___f_1961_);
v___x_1963_ = lean_apply_4(v_toBind_1957_, lean_box(0), lean_box(0), v_getRing_1958_, v___f_1962_);
return v___x_1963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn(lean_object* v_m_1964_, lean_object* v_inst_1965_, lean_object* v_inst_1966_, lean_object* v_inst_1967_, lean_object* v_inst_1968_, lean_object* v_inst_1969_){
_start:
{
lean_object* v___x_1970_; 
v___x_1970_ = l_Lean_Meta_Sym_Arith_getSubFn___redArg(v_inst_1965_, v_inst_1966_, v_inst_1967_, v_inst_1968_, v_inst_1969_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__0(lean_object* v_negFn_1971_, lean_object* v_s_1972_){
_start:
{
lean_object* v_id_1973_; lean_object* v_type_1974_; lean_object* v_u_1975_; lean_object* v_ringInst_1976_; lean_object* v_semiringInst_1977_; lean_object* v_charInst_x3f_1978_; uint8_t v_symbolicChar_1979_; lean_object* v_addFn_x3f_1980_; lean_object* v_mulFn_x3f_1981_; lean_object* v_subFn_x3f_1982_; lean_object* v_powFn_x3f_1983_; lean_object* v_intCastFn_x3f_1984_; lean_object* v_natCastFn_x3f_1985_; lean_object* v_natSMulFn_x3f_1986_; lean_object* v_intSMulFn_x3f_1987_; lean_object* v_one_x3f_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_1996_; 
v_id_1973_ = lean_ctor_get(v_s_1972_, 0);
v_type_1974_ = lean_ctor_get(v_s_1972_, 1);
v_u_1975_ = lean_ctor_get(v_s_1972_, 2);
v_ringInst_1976_ = lean_ctor_get(v_s_1972_, 3);
v_semiringInst_1977_ = lean_ctor_get(v_s_1972_, 4);
v_charInst_x3f_1978_ = lean_ctor_get(v_s_1972_, 5);
v_symbolicChar_1979_ = lean_ctor_get_uint8(v_s_1972_, sizeof(void*)*16);
v_addFn_x3f_1980_ = lean_ctor_get(v_s_1972_, 6);
v_mulFn_x3f_1981_ = lean_ctor_get(v_s_1972_, 7);
v_subFn_x3f_1982_ = lean_ctor_get(v_s_1972_, 8);
v_powFn_x3f_1983_ = lean_ctor_get(v_s_1972_, 10);
v_intCastFn_x3f_1984_ = lean_ctor_get(v_s_1972_, 11);
v_natCastFn_x3f_1985_ = lean_ctor_get(v_s_1972_, 12);
v_natSMulFn_x3f_1986_ = lean_ctor_get(v_s_1972_, 13);
v_intSMulFn_x3f_1987_ = lean_ctor_get(v_s_1972_, 14);
v_one_x3f_1988_ = lean_ctor_get(v_s_1972_, 15);
v_isSharedCheck_1996_ = !lean_is_exclusive(v_s_1972_);
if (v_isSharedCheck_1996_ == 0)
{
lean_object* v_unused_1997_; 
v_unused_1997_ = lean_ctor_get(v_s_1972_, 9);
lean_dec(v_unused_1997_);
v___x_1990_ = v_s_1972_;
v_isShared_1991_ = v_isSharedCheck_1996_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_one_x3f_1988_);
lean_inc(v_intSMulFn_x3f_1987_);
lean_inc(v_natSMulFn_x3f_1986_);
lean_inc(v_natCastFn_x3f_1985_);
lean_inc(v_intCastFn_x3f_1984_);
lean_inc(v_powFn_x3f_1983_);
lean_inc(v_subFn_x3f_1982_);
lean_inc(v_mulFn_x3f_1981_);
lean_inc(v_addFn_x3f_1980_);
lean_inc(v_charInst_x3f_1978_);
lean_inc(v_semiringInst_1977_);
lean_inc(v_ringInst_1976_);
lean_inc(v_u_1975_);
lean_inc(v_type_1974_);
lean_inc(v_id_1973_);
lean_dec(v_s_1972_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_1996_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
lean_object* v___x_1992_; lean_object* v___x_1994_; 
v___x_1992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1992_, 0, v_negFn_1971_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 9, v___x_1992_);
v___x_1994_ = v___x_1990_;
goto v_reusejp_1993_;
}
else
{
lean_object* v_reuseFailAlloc_1995_; 
v_reuseFailAlloc_1995_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1995_, 0, v_id_1973_);
lean_ctor_set(v_reuseFailAlloc_1995_, 1, v_type_1974_);
lean_ctor_set(v_reuseFailAlloc_1995_, 2, v_u_1975_);
lean_ctor_set(v_reuseFailAlloc_1995_, 3, v_ringInst_1976_);
lean_ctor_set(v_reuseFailAlloc_1995_, 4, v_semiringInst_1977_);
lean_ctor_set(v_reuseFailAlloc_1995_, 5, v_charInst_x3f_1978_);
lean_ctor_set(v_reuseFailAlloc_1995_, 6, v_addFn_x3f_1980_);
lean_ctor_set(v_reuseFailAlloc_1995_, 7, v_mulFn_x3f_1981_);
lean_ctor_set(v_reuseFailAlloc_1995_, 8, v_subFn_x3f_1982_);
lean_ctor_set(v_reuseFailAlloc_1995_, 9, v___x_1992_);
lean_ctor_set(v_reuseFailAlloc_1995_, 10, v_powFn_x3f_1983_);
lean_ctor_set(v_reuseFailAlloc_1995_, 11, v_intCastFn_x3f_1984_);
lean_ctor_set(v_reuseFailAlloc_1995_, 12, v_natCastFn_x3f_1985_);
lean_ctor_set(v_reuseFailAlloc_1995_, 13, v_natSMulFn_x3f_1986_);
lean_ctor_set(v_reuseFailAlloc_1995_, 14, v_intSMulFn_x3f_1987_);
lean_ctor_set(v_reuseFailAlloc_1995_, 15, v_one_x3f_1988_);
lean_ctor_set_uint8(v_reuseFailAlloc_1995_, sizeof(void*)*16, v_symbolicChar_1979_);
v___x_1994_ = v_reuseFailAlloc_1995_;
goto v_reusejp_1993_;
}
v_reusejp_1993_:
{
return v___x_1994_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__1(lean_object* v_toPure_1998_, lean_object* v_negFn_1999_, lean_object* v_____r_2000_){
_start:
{
lean_object* v___x_2001_; 
v___x_2001_ = lean_apply_2(v_toPure_1998_, lean_box(0), v_negFn_1999_);
return v___x_2001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__2(lean_object* v_toPure_2002_, lean_object* v_modifyRing_2003_, lean_object* v_toBind_2004_, lean_object* v_negFn_2005_){
_start:
{
lean_object* v___f_2006_; lean_object* v___f_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; 
lean_inc_ref(v_negFn_2005_);
v___f_2006_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2006_, 0, v_negFn_2005_);
v___f_2007_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2007_, 0, v_toPure_2002_);
lean_closure_set(v___f_2007_, 1, v_negFn_2005_);
v___x_2008_ = lean_apply_1(v_modifyRing_2003_, v___f_2006_);
v___x_2009_ = lean_apply_4(v_toBind_2004_, lean_box(0), lean_box(0), v___x_2008_, v___f_2007_);
return v___x_2009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3(lean_object* v_toPure_2015_, lean_object* v_inst_2016_, lean_object* v_inst_2017_, lean_object* v_inst_2018_, lean_object* v_inst_2019_, lean_object* v_toBind_2020_, lean_object* v___f_2021_, lean_object* v_ring_2022_){
_start:
{
lean_object* v_negFn_x3f_2023_; 
v_negFn_x3f_2023_ = lean_ctor_get(v_ring_2022_, 9);
if (lean_obj_tag(v_negFn_x3f_2023_) == 1)
{
lean_object* v_val_2024_; lean_object* v___x_2025_; 
lean_inc_ref(v_negFn_x3f_2023_);
lean_dec_ref(v_ring_2022_);
lean_dec(v___f_2021_);
lean_dec(v_toBind_2020_);
lean_dec_ref(v_inst_2019_);
lean_dec_ref(v_inst_2018_);
lean_dec_ref(v_inst_2017_);
lean_dec(v_inst_2016_);
v_val_2024_ = lean_ctor_get(v_negFn_x3f_2023_, 0);
lean_inc(v_val_2024_);
lean_dec_ref_known(v_negFn_x3f_2023_, 1);
v___x_2025_ = lean_apply_2(v_toPure_2015_, lean_box(0), v_val_2024_);
return v___x_2025_;
}
else
{
lean_object* v_type_2026_; lean_object* v_u_2027_; lean_object* v_ringInst_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v_expectedInst_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
lean_dec(v_toPure_2015_);
v_type_2026_ = lean_ctor_get(v_ring_2022_, 1);
lean_inc_ref_n(v_type_2026_, 2);
v_u_2027_ = lean_ctor_get(v_ring_2022_, 2);
lean_inc_n(v_u_2027_, 2);
v_ringInst_2028_ = lean_ctor_get(v_ring_2022_, 3);
lean_inc_ref(v_ringInst_2028_);
lean_dec_ref(v_ring_2022_);
v___x_2029_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0));
v___x_2030_ = lean_box(0);
v___x_2031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2031_, 0, v_u_2027_);
lean_ctor_set(v___x_2031_, 1, v___x_2030_);
v___x_2032_ = l_Lean_mkConst(v___x_2029_, v___x_2031_);
v_expectedInst_2033_ = l_Lean_mkAppB(v___x_2032_, v_type_2026_, v_ringInst_2028_);
v___x_2034_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1));
v___x_2035_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3));
v___x_2036_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_2016_, v_inst_2017_, v_inst_2018_, v_inst_2019_, v_type_2026_, v_u_2027_, v___x_2034_, v___x_2035_, v_expectedInst_2033_);
v___x_2037_ = lean_apply_4(v_toBind_2020_, lean_box(0), lean_box(0), v___x_2036_, v___f_2021_);
return v___x_2037_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg(lean_object* v_inst_2038_, lean_object* v_inst_2039_, lean_object* v_inst_2040_, lean_object* v_inst_2041_, lean_object* v_inst_2042_){
_start:
{
lean_object* v_toApplicative_2043_; lean_object* v_toBind_2044_; lean_object* v_getRing_2045_; lean_object* v_modifyRing_2046_; lean_object* v_toPure_2047_; lean_object* v___f_2048_; lean_object* v___f_2049_; lean_object* v___x_2050_; 
v_toApplicative_2043_ = lean_ctor_get(v_inst_2040_, 0);
v_toBind_2044_ = lean_ctor_get(v_inst_2040_, 1);
lean_inc_n(v_toBind_2044_, 3);
v_getRing_2045_ = lean_ctor_get(v_inst_2042_, 0);
lean_inc(v_getRing_2045_);
v_modifyRing_2046_ = lean_ctor_get(v_inst_2042_, 1);
lean_inc(v_modifyRing_2046_);
lean_dec_ref(v_inst_2042_);
v_toPure_2047_ = lean_ctor_get(v_toApplicative_2043_, 1);
lean_inc_n(v_toPure_2047_, 2);
v___f_2048_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2048_, 0, v_toPure_2047_);
lean_closure_set(v___f_2048_, 1, v_modifyRing_2046_);
lean_closure_set(v___f_2048_, 2, v_toBind_2044_);
v___f_2049_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2049_, 0, v_toPure_2047_);
lean_closure_set(v___f_2049_, 1, v_inst_2038_);
lean_closure_set(v___f_2049_, 2, v_inst_2039_);
lean_closure_set(v___f_2049_, 3, v_inst_2040_);
lean_closure_set(v___f_2049_, 4, v_inst_2041_);
lean_closure_set(v___f_2049_, 5, v_toBind_2044_);
lean_closure_set(v___f_2049_, 6, v___f_2048_);
v___x_2050_ = lean_apply_4(v_toBind_2044_, lean_box(0), lean_box(0), v_getRing_2045_, v___f_2049_);
return v___x_2050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn(lean_object* v_m_2051_, lean_object* v_inst_2052_, lean_object* v_inst_2053_, lean_object* v_inst_2054_, lean_object* v_inst_2055_, lean_object* v_inst_2056_){
_start:
{
lean_object* v___x_2057_; 
v___x_2057_ = l_Lean_Meta_Sym_Arith_getNegFn___redArg(v_inst_2052_, v_inst_2053_, v_inst_2054_, v_inst_2055_, v_inst_2056_);
return v___x_2057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__0(lean_object* v_powFn_2058_, lean_object* v_s_2059_){
_start:
{
lean_object* v_id_2060_; lean_object* v_type_2061_; lean_object* v_u_2062_; lean_object* v_ringInst_2063_; lean_object* v_semiringInst_2064_; lean_object* v_charInst_x3f_2065_; uint8_t v_symbolicChar_2066_; lean_object* v_addFn_x3f_2067_; lean_object* v_mulFn_x3f_2068_; lean_object* v_subFn_x3f_2069_; lean_object* v_negFn_x3f_2070_; lean_object* v_intCastFn_x3f_2071_; lean_object* v_natCastFn_x3f_2072_; lean_object* v_natSMulFn_x3f_2073_; lean_object* v_intSMulFn_x3f_2074_; lean_object* v_one_x3f_2075_; lean_object* v___x_2077_; uint8_t v_isShared_2078_; uint8_t v_isSharedCheck_2083_; 
v_id_2060_ = lean_ctor_get(v_s_2059_, 0);
v_type_2061_ = lean_ctor_get(v_s_2059_, 1);
v_u_2062_ = lean_ctor_get(v_s_2059_, 2);
v_ringInst_2063_ = lean_ctor_get(v_s_2059_, 3);
v_semiringInst_2064_ = lean_ctor_get(v_s_2059_, 4);
v_charInst_x3f_2065_ = lean_ctor_get(v_s_2059_, 5);
v_symbolicChar_2066_ = lean_ctor_get_uint8(v_s_2059_, sizeof(void*)*16);
v_addFn_x3f_2067_ = lean_ctor_get(v_s_2059_, 6);
v_mulFn_x3f_2068_ = lean_ctor_get(v_s_2059_, 7);
v_subFn_x3f_2069_ = lean_ctor_get(v_s_2059_, 8);
v_negFn_x3f_2070_ = lean_ctor_get(v_s_2059_, 9);
v_intCastFn_x3f_2071_ = lean_ctor_get(v_s_2059_, 11);
v_natCastFn_x3f_2072_ = lean_ctor_get(v_s_2059_, 12);
v_natSMulFn_x3f_2073_ = lean_ctor_get(v_s_2059_, 13);
v_intSMulFn_x3f_2074_ = lean_ctor_get(v_s_2059_, 14);
v_one_x3f_2075_ = lean_ctor_get(v_s_2059_, 15);
v_isSharedCheck_2083_ = !lean_is_exclusive(v_s_2059_);
if (v_isSharedCheck_2083_ == 0)
{
lean_object* v_unused_2084_; 
v_unused_2084_ = lean_ctor_get(v_s_2059_, 10);
lean_dec(v_unused_2084_);
v___x_2077_ = v_s_2059_;
v_isShared_2078_ = v_isSharedCheck_2083_;
goto v_resetjp_2076_;
}
else
{
lean_inc(v_one_x3f_2075_);
lean_inc(v_intSMulFn_x3f_2074_);
lean_inc(v_natSMulFn_x3f_2073_);
lean_inc(v_natCastFn_x3f_2072_);
lean_inc(v_intCastFn_x3f_2071_);
lean_inc(v_negFn_x3f_2070_);
lean_inc(v_subFn_x3f_2069_);
lean_inc(v_mulFn_x3f_2068_);
lean_inc(v_addFn_x3f_2067_);
lean_inc(v_charInst_x3f_2065_);
lean_inc(v_semiringInst_2064_);
lean_inc(v_ringInst_2063_);
lean_inc(v_u_2062_);
lean_inc(v_type_2061_);
lean_inc(v_id_2060_);
lean_dec(v_s_2059_);
v___x_2077_ = lean_box(0);
v_isShared_2078_ = v_isSharedCheck_2083_;
goto v_resetjp_2076_;
}
v_resetjp_2076_:
{
lean_object* v___x_2079_; lean_object* v___x_2081_; 
v___x_2079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2079_, 0, v_powFn_2058_);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 10, v___x_2079_);
v___x_2081_ = v___x_2077_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v_id_2060_);
lean_ctor_set(v_reuseFailAlloc_2082_, 1, v_type_2061_);
lean_ctor_set(v_reuseFailAlloc_2082_, 2, v_u_2062_);
lean_ctor_set(v_reuseFailAlloc_2082_, 3, v_ringInst_2063_);
lean_ctor_set(v_reuseFailAlloc_2082_, 4, v_semiringInst_2064_);
lean_ctor_set(v_reuseFailAlloc_2082_, 5, v_charInst_x3f_2065_);
lean_ctor_set(v_reuseFailAlloc_2082_, 6, v_addFn_x3f_2067_);
lean_ctor_set(v_reuseFailAlloc_2082_, 7, v_mulFn_x3f_2068_);
lean_ctor_set(v_reuseFailAlloc_2082_, 8, v_subFn_x3f_2069_);
lean_ctor_set(v_reuseFailAlloc_2082_, 9, v_negFn_x3f_2070_);
lean_ctor_set(v_reuseFailAlloc_2082_, 10, v___x_2079_);
lean_ctor_set(v_reuseFailAlloc_2082_, 11, v_intCastFn_x3f_2071_);
lean_ctor_set(v_reuseFailAlloc_2082_, 12, v_natCastFn_x3f_2072_);
lean_ctor_set(v_reuseFailAlloc_2082_, 13, v_natSMulFn_x3f_2073_);
lean_ctor_set(v_reuseFailAlloc_2082_, 14, v_intSMulFn_x3f_2074_);
lean_ctor_set(v_reuseFailAlloc_2082_, 15, v_one_x3f_2075_);
lean_ctor_set_uint8(v_reuseFailAlloc_2082_, sizeof(void*)*16, v_symbolicChar_2066_);
v___x_2081_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
return v___x_2081_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1(lean_object* v_toPure_2085_, lean_object* v_powFn_2086_, lean_object* v_____r_2087_){
_start:
{
lean_object* v___x_2088_; 
v___x_2088_ = lean_apply_2(v_toPure_2085_, lean_box(0), v_powFn_2086_);
return v___x_2088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__2(lean_object* v_toPure_2089_, lean_object* v_modifyRing_2090_, lean_object* v_toBind_2091_, lean_object* v_powFn_2092_){
_start:
{
lean_object* v___f_2093_; lean_object* v___f_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
lean_inc_ref(v_powFn_2092_);
v___f_2093_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2093_, 0, v_powFn_2092_);
v___f_2094_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2094_, 0, v_toPure_2089_);
lean_closure_set(v___f_2094_, 1, v_powFn_2092_);
v___x_2095_ = lean_apply_1(v_modifyRing_2090_, v___f_2093_);
v___x_2096_ = lean_apply_4(v_toBind_2091_, lean_box(0), lean_box(0), v___x_2095_, v___f_2094_);
return v___x_2096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__3(lean_object* v_toPure_2097_, lean_object* v_inst_2098_, lean_object* v_inst_2099_, lean_object* v_inst_2100_, lean_object* v_inst_2101_, lean_object* v_toBind_2102_, lean_object* v___f_2103_, lean_object* v_ring_2104_){
_start:
{
lean_object* v_powFn_x3f_2105_; 
v_powFn_x3f_2105_ = lean_ctor_get(v_ring_2104_, 10);
if (lean_obj_tag(v_powFn_x3f_2105_) == 1)
{
lean_object* v_val_2106_; lean_object* v___x_2107_; 
lean_inc_ref(v_powFn_x3f_2105_);
lean_dec_ref(v_ring_2104_);
lean_dec(v___f_2103_);
lean_dec(v_toBind_2102_);
lean_dec_ref(v_inst_2101_);
lean_dec_ref(v_inst_2100_);
lean_dec_ref(v_inst_2099_);
lean_dec(v_inst_2098_);
v_val_2106_ = lean_ctor_get(v_powFn_x3f_2105_, 0);
lean_inc(v_val_2106_);
lean_dec_ref_known(v_powFn_x3f_2105_, 1);
v___x_2107_ = lean_apply_2(v_toPure_2097_, lean_box(0), v_val_2106_);
return v___x_2107_;
}
else
{
lean_object* v_type_2108_; lean_object* v_u_2109_; lean_object* v_semiringInst_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; 
lean_dec(v_toPure_2097_);
v_type_2108_ = lean_ctor_get(v_ring_2104_, 1);
lean_inc_ref(v_type_2108_);
v_u_2109_ = lean_ctor_get(v_ring_2104_, 2);
lean_inc(v_u_2109_);
v_semiringInst_2110_ = lean_ctor_get(v_ring_2104_, 4);
lean_inc_ref(v_semiringInst_2110_);
lean_dec_ref(v_ring_2104_);
v___x_2111_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_2098_, v_inst_2099_, v_inst_2100_, v_inst_2101_, v_u_2109_, v_type_2108_, v_semiringInst_2110_);
v___x_2112_ = lean_apply_4(v_toBind_2102_, lean_box(0), lean_box(0), v___x_2111_, v___f_2103_);
return v___x_2112_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg(lean_object* v_inst_2113_, lean_object* v_inst_2114_, lean_object* v_inst_2115_, lean_object* v_inst_2116_, lean_object* v_inst_2117_){
_start:
{
lean_object* v_toApplicative_2118_; lean_object* v_toBind_2119_; lean_object* v_getRing_2120_; lean_object* v_modifyRing_2121_; lean_object* v_toPure_2122_; lean_object* v___f_2123_; lean_object* v___f_2124_; lean_object* v___x_2125_; 
v_toApplicative_2118_ = lean_ctor_get(v_inst_2115_, 0);
v_toBind_2119_ = lean_ctor_get(v_inst_2115_, 1);
lean_inc_n(v_toBind_2119_, 3);
v_getRing_2120_ = lean_ctor_get(v_inst_2117_, 0);
lean_inc(v_getRing_2120_);
v_modifyRing_2121_ = lean_ctor_get(v_inst_2117_, 1);
lean_inc(v_modifyRing_2121_);
lean_dec_ref(v_inst_2117_);
v_toPure_2122_ = lean_ctor_get(v_toApplicative_2118_, 1);
lean_inc_n(v_toPure_2122_, 2);
v___f_2123_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2123_, 0, v_toPure_2122_);
lean_closure_set(v___f_2123_, 1, v_modifyRing_2121_);
lean_closure_set(v___f_2123_, 2, v_toBind_2119_);
v___f_2124_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2124_, 0, v_toPure_2122_);
lean_closure_set(v___f_2124_, 1, v_inst_2113_);
lean_closure_set(v___f_2124_, 2, v_inst_2114_);
lean_closure_set(v___f_2124_, 3, v_inst_2115_);
lean_closure_set(v___f_2124_, 4, v_inst_2116_);
lean_closure_set(v___f_2124_, 5, v_toBind_2119_);
lean_closure_set(v___f_2124_, 6, v___f_2123_);
v___x_2125_ = lean_apply_4(v_toBind_2119_, lean_box(0), lean_box(0), v_getRing_2120_, v___f_2124_);
return v___x_2125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn(lean_object* v_m_2126_, lean_object* v_inst_2127_, lean_object* v_inst_2128_, lean_object* v_inst_2129_, lean_object* v_inst_2130_, lean_object* v_inst_2131_){
_start:
{
lean_object* v___x_2132_; 
v___x_2132_ = l_Lean_Meta_Sym_Arith_getPowFn___redArg(v_inst_2127_, v_inst_2128_, v_inst_2129_, v_inst_2130_, v_inst_2131_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__0(lean_object* v_intCastFn_2133_, lean_object* v_s_2134_){
_start:
{
lean_object* v_id_2135_; lean_object* v_type_2136_; lean_object* v_u_2137_; lean_object* v_ringInst_2138_; lean_object* v_semiringInst_2139_; lean_object* v_charInst_x3f_2140_; uint8_t v_symbolicChar_2141_; lean_object* v_addFn_x3f_2142_; lean_object* v_mulFn_x3f_2143_; lean_object* v_subFn_x3f_2144_; lean_object* v_negFn_x3f_2145_; lean_object* v_powFn_x3f_2146_; lean_object* v_natCastFn_x3f_2147_; lean_object* v_natSMulFn_x3f_2148_; lean_object* v_intSMulFn_x3f_2149_; lean_object* v_one_x3f_2150_; lean_object* v___x_2152_; uint8_t v_isShared_2153_; uint8_t v_isSharedCheck_2158_; 
v_id_2135_ = lean_ctor_get(v_s_2134_, 0);
v_type_2136_ = lean_ctor_get(v_s_2134_, 1);
v_u_2137_ = lean_ctor_get(v_s_2134_, 2);
v_ringInst_2138_ = lean_ctor_get(v_s_2134_, 3);
v_semiringInst_2139_ = lean_ctor_get(v_s_2134_, 4);
v_charInst_x3f_2140_ = lean_ctor_get(v_s_2134_, 5);
v_symbolicChar_2141_ = lean_ctor_get_uint8(v_s_2134_, sizeof(void*)*16);
v_addFn_x3f_2142_ = lean_ctor_get(v_s_2134_, 6);
v_mulFn_x3f_2143_ = lean_ctor_get(v_s_2134_, 7);
v_subFn_x3f_2144_ = lean_ctor_get(v_s_2134_, 8);
v_negFn_x3f_2145_ = lean_ctor_get(v_s_2134_, 9);
v_powFn_x3f_2146_ = lean_ctor_get(v_s_2134_, 10);
v_natCastFn_x3f_2147_ = lean_ctor_get(v_s_2134_, 12);
v_natSMulFn_x3f_2148_ = lean_ctor_get(v_s_2134_, 13);
v_intSMulFn_x3f_2149_ = lean_ctor_get(v_s_2134_, 14);
v_one_x3f_2150_ = lean_ctor_get(v_s_2134_, 15);
v_isSharedCheck_2158_ = !lean_is_exclusive(v_s_2134_);
if (v_isSharedCheck_2158_ == 0)
{
lean_object* v_unused_2159_; 
v_unused_2159_ = lean_ctor_get(v_s_2134_, 11);
lean_dec(v_unused_2159_);
v___x_2152_ = v_s_2134_;
v_isShared_2153_ = v_isSharedCheck_2158_;
goto v_resetjp_2151_;
}
else
{
lean_inc(v_one_x3f_2150_);
lean_inc(v_intSMulFn_x3f_2149_);
lean_inc(v_natSMulFn_x3f_2148_);
lean_inc(v_natCastFn_x3f_2147_);
lean_inc(v_powFn_x3f_2146_);
lean_inc(v_negFn_x3f_2145_);
lean_inc(v_subFn_x3f_2144_);
lean_inc(v_mulFn_x3f_2143_);
lean_inc(v_addFn_x3f_2142_);
lean_inc(v_charInst_x3f_2140_);
lean_inc(v_semiringInst_2139_);
lean_inc(v_ringInst_2138_);
lean_inc(v_u_2137_);
lean_inc(v_type_2136_);
lean_inc(v_id_2135_);
lean_dec(v_s_2134_);
v___x_2152_ = lean_box(0);
v_isShared_2153_ = v_isSharedCheck_2158_;
goto v_resetjp_2151_;
}
v_resetjp_2151_:
{
lean_object* v___x_2154_; lean_object* v___x_2156_; 
v___x_2154_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2154_, 0, v_intCastFn_2133_);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 11, v___x_2154_);
v___x_2156_ = v___x_2152_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2157_; 
v_reuseFailAlloc_2157_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2157_, 0, v_id_2135_);
lean_ctor_set(v_reuseFailAlloc_2157_, 1, v_type_2136_);
lean_ctor_set(v_reuseFailAlloc_2157_, 2, v_u_2137_);
lean_ctor_set(v_reuseFailAlloc_2157_, 3, v_ringInst_2138_);
lean_ctor_set(v_reuseFailAlloc_2157_, 4, v_semiringInst_2139_);
lean_ctor_set(v_reuseFailAlloc_2157_, 5, v_charInst_x3f_2140_);
lean_ctor_set(v_reuseFailAlloc_2157_, 6, v_addFn_x3f_2142_);
lean_ctor_set(v_reuseFailAlloc_2157_, 7, v_mulFn_x3f_2143_);
lean_ctor_set(v_reuseFailAlloc_2157_, 8, v_subFn_x3f_2144_);
lean_ctor_set(v_reuseFailAlloc_2157_, 9, v_negFn_x3f_2145_);
lean_ctor_set(v_reuseFailAlloc_2157_, 10, v_powFn_x3f_2146_);
lean_ctor_set(v_reuseFailAlloc_2157_, 11, v___x_2154_);
lean_ctor_set(v_reuseFailAlloc_2157_, 12, v_natCastFn_x3f_2147_);
lean_ctor_set(v_reuseFailAlloc_2157_, 13, v_natSMulFn_x3f_2148_);
lean_ctor_set(v_reuseFailAlloc_2157_, 14, v_intSMulFn_x3f_2149_);
lean_ctor_set(v_reuseFailAlloc_2157_, 15, v_one_x3f_2150_);
lean_ctor_set_uint8(v_reuseFailAlloc_2157_, sizeof(void*)*16, v_symbolicChar_2141_);
v___x_2156_ = v_reuseFailAlloc_2157_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
return v___x_2156_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__1(lean_object* v_toPure_2160_, lean_object* v_intCastFn_2161_, lean_object* v_____r_2162_){
_start:
{
lean_object* v___x_2163_; 
v___x_2163_ = lean_apply_2(v_toPure_2160_, lean_box(0), v_intCastFn_2161_);
return v___x_2163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__2(lean_object* v_toPure_2164_, lean_object* v_modifyRing_2165_, lean_object* v_toBind_2166_, lean_object* v_intCastFn_2167_){
_start:
{
lean_object* v___f_2168_; lean_object* v___f_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; 
lean_inc_ref(v_intCastFn_2167_);
v___f_2168_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2168_, 0, v_intCastFn_2167_);
v___f_2169_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2169_, 0, v_toPure_2164_);
lean_closure_set(v___f_2169_, 1, v_intCastFn_2167_);
v___x_2170_ = lean_apply_1(v_modifyRing_2165_, v___f_2168_);
v___x_2171_ = lean_apply_4(v_toBind_2166_, lean_box(0), lean_box(0), v___x_2170_, v___f_2169_);
return v___x_2171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__3(lean_object* v___x_2172_, lean_object* v___x_2173_, lean_object* v___x_2174_, lean_object* v_type_2175_, lean_object* v_canonExpr_2176_, lean_object* v_toBind_2177_, lean_object* v___f_2178_, lean_object* v_inst_2179_){
_start:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; 
v___x_2180_ = l_Lean_Name_mkStr2(v___x_2172_, v___x_2173_);
v___x_2181_ = l_Lean_mkConst(v___x_2180_, v___x_2174_);
v___x_2182_ = l_Lean_mkAppB(v___x_2181_, v_type_2175_, v_inst_2179_);
v___x_2183_ = lean_apply_1(v_canonExpr_2176_, v___x_2182_);
v___x_2184_ = lean_apply_4(v_toBind_2177_, lean_box(0), lean_box(0), v___x_2183_, v___f_2178_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7(lean_object* v_toPure_2190_, lean_object* v_inst_x27_2191_, lean_object* v_toBind_2192_, lean_object* v___f_2193_, lean_object* v___f_2194_, lean_object* v_inst_2195_, lean_object* v_____do__lift_2196_){
_start:
{
if (lean_obj_tag(v_____do__lift_2196_) == 0)
{
lean_object* v___x_2197_; lean_object* v___x_2198_; 
lean_dec(v_inst_2195_);
lean_dec(v___f_2194_);
v___x_2197_ = lean_apply_2(v_toPure_2190_, lean_box(0), v_inst_x27_2191_);
v___x_2198_ = lean_apply_4(v_toBind_2192_, lean_box(0), lean_box(0), v___x_2197_, v___f_2193_);
return v___x_2198_;
}
else
{
lean_object* v_val_2199_; lean_object* v___f_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
lean_dec(v___f_2193_);
v_val_2199_ = lean_ctor_get(v_____do__lift_2196_, 0);
lean_inc_n(v_val_2199_, 2);
lean_dec_ref_known(v_____do__lift_2196_, 1);
lean_inc(v_toBind_2192_);
v___f_2200_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2200_, 0, v_toPure_2190_);
lean_closure_set(v___f_2200_, 1, v_val_2199_);
lean_closure_set(v___f_2200_, 2, v_toBind_2192_);
lean_closure_set(v___f_2200_, 3, v___f_2194_);
v___x_2201_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__2));
v___x_2202_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_2202_, 0, v___x_2201_);
lean_closure_set(v___x_2202_, 1, v_val_2199_);
lean_closure_set(v___x_2202_, 2, v_inst_x27_2191_);
v___x_2203_ = lean_apply_2(v_inst_2195_, lean_box(0), v___x_2202_);
v___x_2204_ = lean_apply_4(v_toBind_2192_, lean_box(0), lean_box(0), v___x_2203_, v___f_2200_);
return v___x_2204_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4(lean_object* v_toPure_2214_, lean_object* v_inst_2215_, lean_object* v_toBind_2216_, lean_object* v___f_2217_, lean_object* v_inst_2218_, lean_object* v_ring_2219_){
_start:
{
lean_object* v_intCastFn_x3f_2220_; 
v_intCastFn_x3f_2220_ = lean_ctor_get(v_ring_2219_, 11);
if (lean_obj_tag(v_intCastFn_x3f_2220_) == 1)
{
lean_object* v_val_2221_; lean_object* v___x_2222_; 
lean_inc_ref(v_intCastFn_x3f_2220_);
lean_dec_ref(v_ring_2219_);
lean_dec(v_inst_2218_);
lean_dec(v___f_2217_);
lean_dec(v_toBind_2216_);
lean_dec_ref(v_inst_2215_);
v_val_2221_ = lean_ctor_get(v_intCastFn_x3f_2220_, 0);
lean_inc(v_val_2221_);
lean_dec_ref_known(v_intCastFn_x3f_2220_, 1);
v___x_2222_ = lean_apply_2(v_toPure_2214_, lean_box(0), v_val_2221_);
return v___x_2222_;
}
else
{
lean_object* v_type_2223_; lean_object* v_u_2224_; lean_object* v_ringInst_2225_; lean_object* v_canonExpr_2226_; lean_object* v_synthInstance_x3f_2227_; lean_object* v___x_2229_; uint8_t v_isShared_2230_; uint8_t v_isSharedCheck_2248_; 
v_type_2223_ = lean_ctor_get(v_ring_2219_, 1);
lean_inc_ref(v_type_2223_);
v_u_2224_ = lean_ctor_get(v_ring_2219_, 2);
lean_inc(v_u_2224_);
v_ringInst_2225_ = lean_ctor_get(v_ring_2219_, 3);
lean_inc_ref(v_ringInst_2225_);
lean_dec_ref(v_ring_2219_);
v_canonExpr_2226_ = lean_ctor_get(v_inst_2215_, 0);
v_synthInstance_x3f_2227_ = lean_ctor_get(v_inst_2215_, 1);
v_isSharedCheck_2248_ = !lean_is_exclusive(v_inst_2215_);
if (v_isSharedCheck_2248_ == 0)
{
v___x_2229_ = v_inst_2215_;
v_isShared_2230_ = v_isSharedCheck_2248_;
goto v_resetjp_2228_;
}
else
{
lean_inc(v_synthInstance_x3f_2227_);
lean_inc(v_canonExpr_2226_);
lean_dec(v_inst_2215_);
v___x_2229_ = lean_box(0);
v_isShared_2230_ = v_isSharedCheck_2248_;
goto v_resetjp_2228_;
}
v_resetjp_2228_:
{
lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2235_; 
v___x_2231_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__0));
v___x_2232_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1));
v___x_2233_ = lean_box(0);
if (v_isShared_2230_ == 0)
{
lean_ctor_set_tag(v___x_2229_, 1);
lean_ctor_set(v___x_2229_, 1, v___x_2233_);
lean_ctor_set(v___x_2229_, 0, v_u_2224_);
v___x_2235_ = v___x_2229_;
goto v_reusejp_2234_;
}
else
{
lean_object* v_reuseFailAlloc_2247_; 
v_reuseFailAlloc_2247_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2247_, 0, v_u_2224_);
lean_ctor_set(v_reuseFailAlloc_2247_, 1, v___x_2233_);
v___x_2235_ = v_reuseFailAlloc_2247_;
goto v_reusejp_2234_;
}
v_reusejp_2234_:
{
lean_object* v___x_2236_; lean_object* v_inst_x27_2237_; lean_object* v___x_2238_; lean_object* v___f_2239_; lean_object* v___f_2240_; lean_object* v___f_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v_instType_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
lean_inc_ref_n(v___x_2235_, 2);
v___x_2236_ = l_Lean_mkConst(v___x_2232_, v___x_2235_);
lean_inc_ref_n(v_type_2223_, 2);
v_inst_x27_2237_ = l_Lean_mkAppB(v___x_2236_, v_type_2223_, v_ringInst_2225_);
v___x_2238_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__2));
lean_inc_n(v_toBind_2216_, 2);
v___f_2239_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2239_, 0, v___x_2238_);
lean_closure_set(v___f_2239_, 1, v___x_2231_);
lean_closure_set(v___f_2239_, 2, v___x_2235_);
lean_closure_set(v___f_2239_, 3, v_type_2223_);
lean_closure_set(v___f_2239_, 4, v_canonExpr_2226_);
lean_closure_set(v___f_2239_, 5, v_toBind_2216_);
lean_closure_set(v___f_2239_, 6, v___f_2217_);
v___f_2240_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2240_, 0, v___f_2239_);
lean_inc_ref(v___f_2240_);
v___f_2241_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7), 7, 6);
lean_closure_set(v___f_2241_, 0, v_toPure_2214_);
lean_closure_set(v___f_2241_, 1, v_inst_x27_2237_);
lean_closure_set(v___f_2241_, 2, v_toBind_2216_);
lean_closure_set(v___f_2241_, 3, v___f_2240_);
lean_closure_set(v___f_2241_, 4, v___f_2240_);
lean_closure_set(v___f_2241_, 5, v_inst_2218_);
v___x_2242_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__3));
v___x_2243_ = l_Lean_mkConst(v___x_2242_, v___x_2235_);
v_instType_2244_ = l_Lean_Expr_app___override(v___x_2243_, v_type_2223_);
v___x_2245_ = lean_apply_1(v_synthInstance_x3f_2227_, v_instType_2244_);
v___x_2246_ = lean_apply_4(v_toBind_2216_, lean_box(0), lean_box(0), v___x_2245_, v___f_2241_);
return v___x_2246_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(lean_object* v_inst_2249_, lean_object* v_inst_2250_, lean_object* v_inst_2251_, lean_object* v_inst_2252_){
_start:
{
lean_object* v_toApplicative_2253_; lean_object* v_toBind_2254_; lean_object* v_getRing_2255_; lean_object* v_modifyRing_2256_; lean_object* v_toPure_2257_; lean_object* v___f_2258_; lean_object* v___f_2259_; lean_object* v___x_2260_; 
v_toApplicative_2253_ = lean_ctor_get(v_inst_2250_, 0);
lean_inc_ref(v_toApplicative_2253_);
v_toBind_2254_ = lean_ctor_get(v_inst_2250_, 1);
lean_inc_n(v_toBind_2254_, 3);
lean_dec_ref(v_inst_2250_);
v_getRing_2255_ = lean_ctor_get(v_inst_2252_, 0);
lean_inc(v_getRing_2255_);
v_modifyRing_2256_ = lean_ctor_get(v_inst_2252_, 1);
lean_inc(v_modifyRing_2256_);
lean_dec_ref(v_inst_2252_);
v_toPure_2257_ = lean_ctor_get(v_toApplicative_2253_, 1);
lean_inc_n(v_toPure_2257_, 2);
lean_dec_ref(v_toApplicative_2253_);
v___f_2258_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2258_, 0, v_toPure_2257_);
lean_closure_set(v___f_2258_, 1, v_modifyRing_2256_);
lean_closure_set(v___f_2258_, 2, v_toBind_2254_);
v___f_2259_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4), 6, 5);
lean_closure_set(v___f_2259_, 0, v_toPure_2257_);
lean_closure_set(v___f_2259_, 1, v_inst_2251_);
lean_closure_set(v___f_2259_, 2, v_toBind_2254_);
lean_closure_set(v___f_2259_, 3, v___f_2258_);
lean_closure_set(v___f_2259_, 4, v_inst_2249_);
v___x_2260_ = lean_apply_4(v_toBind_2254_, lean_box(0), lean_box(0), v_getRing_2255_, v___f_2259_);
return v___x_2260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn(lean_object* v_m_2261_, lean_object* v_inst_2262_, lean_object* v_inst_2263_, lean_object* v_inst_2264_, lean_object* v_inst_2265_){
_start:
{
lean_object* v___x_2266_; 
v___x_2266_ = l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(v_inst_2262_, v_inst_2263_, v_inst_2264_, v_inst_2265_);
return v___x_2266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__0(lean_object* v_natCastFn_2267_, lean_object* v_s_2268_){
_start:
{
lean_object* v_id_2269_; lean_object* v_type_2270_; lean_object* v_u_2271_; lean_object* v_ringInst_2272_; lean_object* v_semiringInst_2273_; lean_object* v_charInst_x3f_2274_; uint8_t v_symbolicChar_2275_; lean_object* v_addFn_x3f_2276_; lean_object* v_mulFn_x3f_2277_; lean_object* v_subFn_x3f_2278_; lean_object* v_negFn_x3f_2279_; lean_object* v_powFn_x3f_2280_; lean_object* v_intCastFn_x3f_2281_; lean_object* v_natSMulFn_x3f_2282_; lean_object* v_intSMulFn_x3f_2283_; lean_object* v_one_x3f_2284_; lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2292_; 
v_id_2269_ = lean_ctor_get(v_s_2268_, 0);
v_type_2270_ = lean_ctor_get(v_s_2268_, 1);
v_u_2271_ = lean_ctor_get(v_s_2268_, 2);
v_ringInst_2272_ = lean_ctor_get(v_s_2268_, 3);
v_semiringInst_2273_ = lean_ctor_get(v_s_2268_, 4);
v_charInst_x3f_2274_ = lean_ctor_get(v_s_2268_, 5);
v_symbolicChar_2275_ = lean_ctor_get_uint8(v_s_2268_, sizeof(void*)*16);
v_addFn_x3f_2276_ = lean_ctor_get(v_s_2268_, 6);
v_mulFn_x3f_2277_ = lean_ctor_get(v_s_2268_, 7);
v_subFn_x3f_2278_ = lean_ctor_get(v_s_2268_, 8);
v_negFn_x3f_2279_ = lean_ctor_get(v_s_2268_, 9);
v_powFn_x3f_2280_ = lean_ctor_get(v_s_2268_, 10);
v_intCastFn_x3f_2281_ = lean_ctor_get(v_s_2268_, 11);
v_natSMulFn_x3f_2282_ = lean_ctor_get(v_s_2268_, 13);
v_intSMulFn_x3f_2283_ = lean_ctor_get(v_s_2268_, 14);
v_one_x3f_2284_ = lean_ctor_get(v_s_2268_, 15);
v_isSharedCheck_2292_ = !lean_is_exclusive(v_s_2268_);
if (v_isSharedCheck_2292_ == 0)
{
lean_object* v_unused_2293_; 
v_unused_2293_ = lean_ctor_get(v_s_2268_, 12);
lean_dec(v_unused_2293_);
v___x_2286_ = v_s_2268_;
v_isShared_2287_ = v_isSharedCheck_2292_;
goto v_resetjp_2285_;
}
else
{
lean_inc(v_one_x3f_2284_);
lean_inc(v_intSMulFn_x3f_2283_);
lean_inc(v_natSMulFn_x3f_2282_);
lean_inc(v_intCastFn_x3f_2281_);
lean_inc(v_powFn_x3f_2280_);
lean_inc(v_negFn_x3f_2279_);
lean_inc(v_subFn_x3f_2278_);
lean_inc(v_mulFn_x3f_2277_);
lean_inc(v_addFn_x3f_2276_);
lean_inc(v_charInst_x3f_2274_);
lean_inc(v_semiringInst_2273_);
lean_inc(v_ringInst_2272_);
lean_inc(v_u_2271_);
lean_inc(v_type_2270_);
lean_inc(v_id_2269_);
lean_dec(v_s_2268_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2292_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v___x_2288_; lean_object* v___x_2290_; 
v___x_2288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2288_, 0, v_natCastFn_2267_);
if (v_isShared_2287_ == 0)
{
lean_ctor_set(v___x_2286_, 12, v___x_2288_);
v___x_2290_ = v___x_2286_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_id_2269_);
lean_ctor_set(v_reuseFailAlloc_2291_, 1, v_type_2270_);
lean_ctor_set(v_reuseFailAlloc_2291_, 2, v_u_2271_);
lean_ctor_set(v_reuseFailAlloc_2291_, 3, v_ringInst_2272_);
lean_ctor_set(v_reuseFailAlloc_2291_, 4, v_semiringInst_2273_);
lean_ctor_set(v_reuseFailAlloc_2291_, 5, v_charInst_x3f_2274_);
lean_ctor_set(v_reuseFailAlloc_2291_, 6, v_addFn_x3f_2276_);
lean_ctor_set(v_reuseFailAlloc_2291_, 7, v_mulFn_x3f_2277_);
lean_ctor_set(v_reuseFailAlloc_2291_, 8, v_subFn_x3f_2278_);
lean_ctor_set(v_reuseFailAlloc_2291_, 9, v_negFn_x3f_2279_);
lean_ctor_set(v_reuseFailAlloc_2291_, 10, v_powFn_x3f_2280_);
lean_ctor_set(v_reuseFailAlloc_2291_, 11, v_intCastFn_x3f_2281_);
lean_ctor_set(v_reuseFailAlloc_2291_, 12, v___x_2288_);
lean_ctor_set(v_reuseFailAlloc_2291_, 13, v_natSMulFn_x3f_2282_);
lean_ctor_set(v_reuseFailAlloc_2291_, 14, v_intSMulFn_x3f_2283_);
lean_ctor_set(v_reuseFailAlloc_2291_, 15, v_one_x3f_2284_);
lean_ctor_set_uint8(v_reuseFailAlloc_2291_, sizeof(void*)*16, v_symbolicChar_2275_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
return v___x_2290_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1(lean_object* v_toPure_2294_, lean_object* v_natCastFn_2295_, lean_object* v_____r_2296_){
_start:
{
lean_object* v___x_2297_; 
v___x_2297_ = lean_apply_2(v_toPure_2294_, lean_box(0), v_natCastFn_2295_);
return v___x_2297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__2(lean_object* v_toPure_2298_, lean_object* v_modifyRing_2299_, lean_object* v_toBind_2300_, lean_object* v_natCastFn_2301_){
_start:
{
lean_object* v___f_2302_; lean_object* v___f_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; 
lean_inc_ref(v_natCastFn_2301_);
v___f_2302_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2302_, 0, v_natCastFn_2301_);
v___f_2303_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2303_, 0, v_toPure_2298_);
lean_closure_set(v___f_2303_, 1, v_natCastFn_2301_);
v___x_2304_ = lean_apply_1(v_modifyRing_2299_, v___f_2302_);
v___x_2305_ = lean_apply_4(v_toBind_2300_, lean_box(0), lean_box(0), v___x_2304_, v___f_2303_);
return v___x_2305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__3(lean_object* v_toPure_2306_, lean_object* v_inst_2307_, lean_object* v_inst_2308_, lean_object* v_inst_2309_, lean_object* v_toBind_2310_, lean_object* v___f_2311_, lean_object* v_ring_2312_){
_start:
{
lean_object* v_natCastFn_x3f_2313_; 
v_natCastFn_x3f_2313_ = lean_ctor_get(v_ring_2312_, 12);
if (lean_obj_tag(v_natCastFn_x3f_2313_) == 1)
{
lean_object* v_val_2314_; lean_object* v___x_2315_; 
lean_inc_ref(v_natCastFn_x3f_2313_);
lean_dec_ref(v_ring_2312_);
lean_dec(v___f_2311_);
lean_dec(v_toBind_2310_);
lean_dec_ref(v_inst_2309_);
lean_dec_ref(v_inst_2308_);
lean_dec(v_inst_2307_);
v_val_2314_ = lean_ctor_get(v_natCastFn_x3f_2313_, 0);
lean_inc(v_val_2314_);
lean_dec_ref_known(v_natCastFn_x3f_2313_, 1);
v___x_2315_ = lean_apply_2(v_toPure_2306_, lean_box(0), v_val_2314_);
return v___x_2315_;
}
else
{
lean_object* v_type_2316_; lean_object* v_u_2317_; lean_object* v_semiringInst_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; 
lean_dec(v_toPure_2306_);
v_type_2316_ = lean_ctor_get(v_ring_2312_, 1);
lean_inc_ref(v_type_2316_);
v_u_2317_ = lean_ctor_get(v_ring_2312_, 2);
lean_inc(v_u_2317_);
v_semiringInst_2318_ = lean_ctor_get(v_ring_2312_, 4);
lean_inc_ref(v_semiringInst_2318_);
lean_dec_ref(v_ring_2312_);
v___x_2319_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_2307_, v_inst_2308_, v_inst_2309_, v_u_2317_, v_type_2316_, v_semiringInst_2318_);
v___x_2320_ = lean_apply_4(v_toBind_2310_, lean_box(0), lean_box(0), v___x_2319_, v___f_2311_);
return v___x_2320_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(lean_object* v_inst_2321_, lean_object* v_inst_2322_, lean_object* v_inst_2323_, lean_object* v_inst_2324_){
_start:
{
lean_object* v_toApplicative_2325_; lean_object* v_toBind_2326_; lean_object* v_getRing_2327_; lean_object* v_modifyRing_2328_; lean_object* v_toPure_2329_; lean_object* v___f_2330_; lean_object* v___f_2331_; lean_object* v___x_2332_; 
v_toApplicative_2325_ = lean_ctor_get(v_inst_2322_, 0);
v_toBind_2326_ = lean_ctor_get(v_inst_2322_, 1);
lean_inc_n(v_toBind_2326_, 3);
v_getRing_2327_ = lean_ctor_get(v_inst_2324_, 0);
lean_inc(v_getRing_2327_);
v_modifyRing_2328_ = lean_ctor_get(v_inst_2324_, 1);
lean_inc(v_modifyRing_2328_);
lean_dec_ref(v_inst_2324_);
v_toPure_2329_ = lean_ctor_get(v_toApplicative_2325_, 1);
lean_inc_n(v_toPure_2329_, 2);
v___f_2330_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2330_, 0, v_toPure_2329_);
lean_closure_set(v___f_2330_, 1, v_modifyRing_2328_);
lean_closure_set(v___f_2330_, 2, v_toBind_2326_);
v___f_2331_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__3), 7, 6);
lean_closure_set(v___f_2331_, 0, v_toPure_2329_);
lean_closure_set(v___f_2331_, 1, v_inst_2321_);
lean_closure_set(v___f_2331_, 2, v_inst_2322_);
lean_closure_set(v___f_2331_, 3, v_inst_2323_);
lean_closure_set(v___f_2331_, 4, v_toBind_2326_);
lean_closure_set(v___f_2331_, 5, v___f_2330_);
v___x_2332_ = lean_apply_4(v_toBind_2326_, lean_box(0), lean_box(0), v_getRing_2327_, v___f_2331_);
return v___x_2332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn(lean_object* v_m_2333_, lean_object* v_inst_2334_, lean_object* v_inst_2335_, lean_object* v_inst_2336_, lean_object* v_inst_2337_){
_start:
{
lean_object* v___x_2338_; 
v___x_2338_ = l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(v_inst_2334_, v_inst_2335_, v_inst_2336_, v_inst_2337_);
return v___x_2338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__0(lean_object* v_invFn_2339_, lean_object* v_s_2340_){
_start:
{
lean_object* v_toRing_2341_; lean_object* v_divFn_x3f_2342_; lean_object* v_zpowFn_x3f_2343_; lean_object* v_semiringId_x3f_2344_; lean_object* v_commSemiringInst_2345_; lean_object* v_commRingInst_2346_; lean_object* v_noZeroDivInst_x3f_2347_; lean_object* v_fieldInst_x3f_2348_; lean_object* v_powIdentityInst_x3f_2349_; lean_object* v___x_2351_; uint8_t v_isShared_2352_; uint8_t v_isSharedCheck_2357_; 
v_toRing_2341_ = lean_ctor_get(v_s_2340_, 0);
v_divFn_x3f_2342_ = lean_ctor_get(v_s_2340_, 2);
v_zpowFn_x3f_2343_ = lean_ctor_get(v_s_2340_, 3);
v_semiringId_x3f_2344_ = lean_ctor_get(v_s_2340_, 4);
v_commSemiringInst_2345_ = lean_ctor_get(v_s_2340_, 5);
v_commRingInst_2346_ = lean_ctor_get(v_s_2340_, 6);
v_noZeroDivInst_x3f_2347_ = lean_ctor_get(v_s_2340_, 7);
v_fieldInst_x3f_2348_ = lean_ctor_get(v_s_2340_, 8);
v_powIdentityInst_x3f_2349_ = lean_ctor_get(v_s_2340_, 9);
v_isSharedCheck_2357_ = !lean_is_exclusive(v_s_2340_);
if (v_isSharedCheck_2357_ == 0)
{
lean_object* v_unused_2358_; 
v_unused_2358_ = lean_ctor_get(v_s_2340_, 1);
lean_dec(v_unused_2358_);
v___x_2351_ = v_s_2340_;
v_isShared_2352_ = v_isSharedCheck_2357_;
goto v_resetjp_2350_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2349_);
lean_inc(v_fieldInst_x3f_2348_);
lean_inc(v_noZeroDivInst_x3f_2347_);
lean_inc(v_commRingInst_2346_);
lean_inc(v_commSemiringInst_2345_);
lean_inc(v_semiringId_x3f_2344_);
lean_inc(v_zpowFn_x3f_2343_);
lean_inc(v_divFn_x3f_2342_);
lean_inc(v_toRing_2341_);
lean_dec(v_s_2340_);
v___x_2351_ = lean_box(0);
v_isShared_2352_ = v_isSharedCheck_2357_;
goto v_resetjp_2350_;
}
v_resetjp_2350_:
{
lean_object* v___x_2353_; lean_object* v___x_2355_; 
v___x_2353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2353_, 0, v_invFn_2339_);
if (v_isShared_2352_ == 0)
{
lean_ctor_set(v___x_2351_, 1, v___x_2353_);
v___x_2355_ = v___x_2351_;
goto v_reusejp_2354_;
}
else
{
lean_object* v_reuseFailAlloc_2356_; 
v_reuseFailAlloc_2356_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2356_, 0, v_toRing_2341_);
lean_ctor_set(v_reuseFailAlloc_2356_, 1, v___x_2353_);
lean_ctor_set(v_reuseFailAlloc_2356_, 2, v_divFn_x3f_2342_);
lean_ctor_set(v_reuseFailAlloc_2356_, 3, v_zpowFn_x3f_2343_);
lean_ctor_set(v_reuseFailAlloc_2356_, 4, v_semiringId_x3f_2344_);
lean_ctor_set(v_reuseFailAlloc_2356_, 5, v_commSemiringInst_2345_);
lean_ctor_set(v_reuseFailAlloc_2356_, 6, v_commRingInst_2346_);
lean_ctor_set(v_reuseFailAlloc_2356_, 7, v_noZeroDivInst_x3f_2347_);
lean_ctor_set(v_reuseFailAlloc_2356_, 8, v_fieldInst_x3f_2348_);
lean_ctor_set(v_reuseFailAlloc_2356_, 9, v_powIdentityInst_x3f_2349_);
v___x_2355_ = v_reuseFailAlloc_2356_;
goto v_reusejp_2354_;
}
v_reusejp_2354_:
{
return v___x_2355_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__1(lean_object* v_toPure_2359_, lean_object* v_invFn_2360_, lean_object* v_____r_2361_){
_start:
{
lean_object* v___x_2362_; 
v___x_2362_ = lean_apply_2(v_toPure_2359_, lean_box(0), v_invFn_2360_);
return v___x_2362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__2(lean_object* v_toPure_2363_, lean_object* v_modifyCommRing_2364_, lean_object* v_toBind_2365_, lean_object* v_invFn_2366_){
_start:
{
lean_object* v___f_2367_; lean_object* v___f_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; 
lean_inc_ref(v_invFn_2366_);
v___f_2367_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2367_, 0, v_invFn_2366_);
v___f_2368_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2368_, 0, v_toPure_2363_);
lean_closure_set(v___f_2368_, 1, v_invFn_2366_);
v___x_2369_ = lean_apply_1(v_modifyCommRing_2364_, v___f_2367_);
v___x_2370_ = lean_apply_4(v_toBind_2365_, lean_box(0), lean_box(0), v___x_2369_, v___f_2368_);
return v___x_2370_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8(void){
_start:
{
lean_object* v___x_2386_; lean_object* v___x_2387_; 
v___x_2386_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__7));
v___x_2387_ = l_Lean_stringToMessageData(v___x_2386_);
return v___x_2387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3(lean_object* v_toPure_2388_, lean_object* v_inst_2389_, lean_object* v_inst_2390_, lean_object* v_inst_2391_, lean_object* v_inst_2392_, lean_object* v_toBind_2393_, lean_object* v___f_2394_, lean_object* v_ring_2395_){
_start:
{
lean_object* v_fieldInst_x3f_2396_; 
v_fieldInst_x3f_2396_ = lean_ctor_get(v_ring_2395_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2396_) == 1)
{
lean_object* v_invFn_x3f_2397_; 
lean_inc_ref(v_fieldInst_x3f_2396_);
v_invFn_x3f_2397_ = lean_ctor_get(v_ring_2395_, 1);
if (lean_obj_tag(v_invFn_x3f_2397_) == 1)
{
lean_object* v_val_2398_; lean_object* v___x_2399_; 
lean_inc_ref(v_invFn_x3f_2397_);
lean_dec_ref_known(v_fieldInst_x3f_2396_, 1);
lean_dec_ref(v_ring_2395_);
lean_dec(v___f_2394_);
lean_dec(v_toBind_2393_);
lean_dec_ref(v_inst_2392_);
lean_dec_ref(v_inst_2391_);
lean_dec_ref(v_inst_2390_);
lean_dec(v_inst_2389_);
v_val_2398_ = lean_ctor_get(v_invFn_x3f_2397_, 0);
lean_inc(v_val_2398_);
lean_dec_ref_known(v_invFn_x3f_2397_, 1);
v___x_2399_ = lean_apply_2(v_toPure_2388_, lean_box(0), v_val_2398_);
return v___x_2399_;
}
else
{
lean_object* v_toRing_2400_; lean_object* v_val_2401_; lean_object* v_type_2402_; lean_object* v_u_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v_expectedInst_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; 
lean_dec(v_toPure_2388_);
v_toRing_2400_ = lean_ctor_get(v_ring_2395_, 0);
lean_inc_ref(v_toRing_2400_);
lean_dec_ref(v_ring_2395_);
v_val_2401_ = lean_ctor_get(v_fieldInst_x3f_2396_, 0);
lean_inc(v_val_2401_);
lean_dec_ref_known(v_fieldInst_x3f_2396_, 1);
v_type_2402_ = lean_ctor_get(v_toRing_2400_, 1);
lean_inc_ref_n(v_type_2402_, 2);
v_u_2403_ = lean_ctor_get(v_toRing_2400_, 2);
lean_inc_n(v_u_2403_, 2);
lean_dec_ref(v_toRing_2400_);
v___x_2404_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2));
v___x_2405_ = lean_box(0);
v___x_2406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2406_, 0, v_u_2403_);
lean_ctor_set(v___x_2406_, 1, v___x_2405_);
v___x_2407_ = l_Lean_mkConst(v___x_2404_, v___x_2406_);
v_expectedInst_2408_ = l_Lean_mkAppB(v___x_2407_, v_type_2402_, v_val_2401_);
v___x_2409_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__4));
v___x_2410_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__6));
v___x_2411_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_2389_, v_inst_2390_, v_inst_2391_, v_inst_2392_, v_type_2402_, v_u_2403_, v___x_2409_, v___x_2410_, v_expectedInst_2408_);
v___x_2412_ = lean_apply_4(v_toBind_2393_, lean_box(0), lean_box(0), v___x_2411_, v___f_2394_);
return v___x_2412_;
}
}
else
{
lean_object* v_toRing_2413_; lean_object* v_type_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
lean_dec(v___f_2394_);
lean_dec(v_toBind_2393_);
lean_dec_ref(v_inst_2392_);
lean_dec(v_inst_2389_);
lean_dec(v_toPure_2388_);
v_toRing_2413_ = lean_ctor_get(v_ring_2395_, 0);
lean_inc_ref(v_toRing_2413_);
lean_dec_ref(v_ring_2395_);
v_type_2414_ = lean_ctor_get(v_toRing_2413_, 1);
lean_inc_ref(v_type_2414_);
lean_dec_ref(v_toRing_2413_);
v___x_2415_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2416_ = l_Lean_indentExpr(v_type_2414_);
v___x_2417_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2417_, 0, v___x_2415_);
lean_ctor_set(v___x_2417_, 1, v___x_2416_);
v___x_2418_ = l_Lean_throwError___redArg(v_inst_2391_, v_inst_2390_, v___x_2417_);
return v___x_2418_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg(lean_object* v_inst_2419_, lean_object* v_inst_2420_, lean_object* v_inst_2421_, lean_object* v_inst_2422_, lean_object* v_inst_2423_){
_start:
{
lean_object* v_toApplicative_2424_; lean_object* v_toBind_2425_; lean_object* v_getCommRing_2426_; lean_object* v_modifyCommRing_2427_; lean_object* v_toPure_2428_; lean_object* v___f_2429_; lean_object* v___f_2430_; lean_object* v___x_2431_; 
v_toApplicative_2424_ = lean_ctor_get(v_inst_2421_, 0);
v_toBind_2425_ = lean_ctor_get(v_inst_2421_, 1);
lean_inc_n(v_toBind_2425_, 3);
v_getCommRing_2426_ = lean_ctor_get(v_inst_2423_, 0);
lean_inc(v_getCommRing_2426_);
v_modifyCommRing_2427_ = lean_ctor_get(v_inst_2423_, 1);
lean_inc(v_modifyCommRing_2427_);
lean_dec_ref(v_inst_2423_);
v_toPure_2428_ = lean_ctor_get(v_toApplicative_2424_, 1);
lean_inc_n(v_toPure_2428_, 2);
v___f_2429_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2429_, 0, v_toPure_2428_);
lean_closure_set(v___f_2429_, 1, v_modifyCommRing_2427_);
lean_closure_set(v___f_2429_, 2, v_toBind_2425_);
v___f_2430_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2430_, 0, v_toPure_2428_);
lean_closure_set(v___f_2430_, 1, v_inst_2419_);
lean_closure_set(v___f_2430_, 2, v_inst_2420_);
lean_closure_set(v___f_2430_, 3, v_inst_2421_);
lean_closure_set(v___f_2430_, 4, v_inst_2422_);
lean_closure_set(v___f_2430_, 5, v_toBind_2425_);
lean_closure_set(v___f_2430_, 6, v___f_2429_);
v___x_2431_ = lean_apply_4(v_toBind_2425_, lean_box(0), lean_box(0), v_getCommRing_2426_, v___f_2430_);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn(lean_object* v_m_2432_, lean_object* v_inst_2433_, lean_object* v_inst_2434_, lean_object* v_inst_2435_, lean_object* v_inst_2436_, lean_object* v_inst_2437_){
_start:
{
lean_object* v___x_2438_; 
v___x_2438_ = l_Lean_Meta_Sym_Arith_getInvFn___redArg(v_inst_2433_, v_inst_2434_, v_inst_2435_, v_inst_2436_, v_inst_2437_);
return v___x_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__0(lean_object* v_divFn_2439_, lean_object* v_s_2440_){
_start:
{
lean_object* v_toRing_2441_; lean_object* v_invFn_x3f_2442_; lean_object* v_zpowFn_x3f_2443_; lean_object* v_semiringId_x3f_2444_; lean_object* v_commSemiringInst_2445_; lean_object* v_commRingInst_2446_; lean_object* v_noZeroDivInst_x3f_2447_; lean_object* v_fieldInst_x3f_2448_; lean_object* v_powIdentityInst_x3f_2449_; lean_object* v___x_2451_; uint8_t v_isShared_2452_; uint8_t v_isSharedCheck_2457_; 
v_toRing_2441_ = lean_ctor_get(v_s_2440_, 0);
v_invFn_x3f_2442_ = lean_ctor_get(v_s_2440_, 1);
v_zpowFn_x3f_2443_ = lean_ctor_get(v_s_2440_, 3);
v_semiringId_x3f_2444_ = lean_ctor_get(v_s_2440_, 4);
v_commSemiringInst_2445_ = lean_ctor_get(v_s_2440_, 5);
v_commRingInst_2446_ = lean_ctor_get(v_s_2440_, 6);
v_noZeroDivInst_x3f_2447_ = lean_ctor_get(v_s_2440_, 7);
v_fieldInst_x3f_2448_ = lean_ctor_get(v_s_2440_, 8);
v_powIdentityInst_x3f_2449_ = lean_ctor_get(v_s_2440_, 9);
v_isSharedCheck_2457_ = !lean_is_exclusive(v_s_2440_);
if (v_isSharedCheck_2457_ == 0)
{
lean_object* v_unused_2458_; 
v_unused_2458_ = lean_ctor_get(v_s_2440_, 2);
lean_dec(v_unused_2458_);
v___x_2451_ = v_s_2440_;
v_isShared_2452_ = v_isSharedCheck_2457_;
goto v_resetjp_2450_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2449_);
lean_inc(v_fieldInst_x3f_2448_);
lean_inc(v_noZeroDivInst_x3f_2447_);
lean_inc(v_commRingInst_2446_);
lean_inc(v_commSemiringInst_2445_);
lean_inc(v_semiringId_x3f_2444_);
lean_inc(v_zpowFn_x3f_2443_);
lean_inc(v_invFn_x3f_2442_);
lean_inc(v_toRing_2441_);
lean_dec(v_s_2440_);
v___x_2451_ = lean_box(0);
v_isShared_2452_ = v_isSharedCheck_2457_;
goto v_resetjp_2450_;
}
v_resetjp_2450_:
{
lean_object* v___x_2453_; lean_object* v___x_2455_; 
v___x_2453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2453_, 0, v_divFn_2439_);
if (v_isShared_2452_ == 0)
{
lean_ctor_set(v___x_2451_, 2, v___x_2453_);
v___x_2455_ = v___x_2451_;
goto v_reusejp_2454_;
}
else
{
lean_object* v_reuseFailAlloc_2456_; 
v_reuseFailAlloc_2456_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2456_, 0, v_toRing_2441_);
lean_ctor_set(v_reuseFailAlloc_2456_, 1, v_invFn_x3f_2442_);
lean_ctor_set(v_reuseFailAlloc_2456_, 2, v___x_2453_);
lean_ctor_set(v_reuseFailAlloc_2456_, 3, v_zpowFn_x3f_2443_);
lean_ctor_set(v_reuseFailAlloc_2456_, 4, v_semiringId_x3f_2444_);
lean_ctor_set(v_reuseFailAlloc_2456_, 5, v_commSemiringInst_2445_);
lean_ctor_set(v_reuseFailAlloc_2456_, 6, v_commRingInst_2446_);
lean_ctor_set(v_reuseFailAlloc_2456_, 7, v_noZeroDivInst_x3f_2447_);
lean_ctor_set(v_reuseFailAlloc_2456_, 8, v_fieldInst_x3f_2448_);
lean_ctor_set(v_reuseFailAlloc_2456_, 9, v_powIdentityInst_x3f_2449_);
v___x_2455_ = v_reuseFailAlloc_2456_;
goto v_reusejp_2454_;
}
v_reusejp_2454_:
{
return v___x_2455_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__1(lean_object* v_toPure_2459_, lean_object* v_divFn_2460_, lean_object* v_____r_2461_){
_start:
{
lean_object* v___x_2462_; 
v___x_2462_ = lean_apply_2(v_toPure_2459_, lean_box(0), v_divFn_2460_);
return v___x_2462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__2(lean_object* v_toPure_2463_, lean_object* v_modifyCommRing_2464_, lean_object* v_toBind_2465_, lean_object* v_divFn_2466_){
_start:
{
lean_object* v___f_2467_; lean_object* v___f_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; 
lean_inc_ref(v_divFn_2466_);
v___f_2467_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2467_, 0, v_divFn_2466_);
v___f_2468_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2468_, 0, v_toPure_2463_);
lean_closure_set(v___f_2468_, 1, v_divFn_2466_);
v___x_2469_ = lean_apply_1(v_modifyCommRing_2464_, v___f_2467_);
v___x_2470_ = lean_apply_4(v_toBind_2465_, lean_box(0), lean_box(0), v___x_2469_, v___f_2468_);
return v___x_2470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3(lean_object* v_toPure_2487_, lean_object* v_inst_2488_, lean_object* v_inst_2489_, lean_object* v_inst_2490_, lean_object* v_inst_2491_, lean_object* v_toBind_2492_, lean_object* v___f_2493_, lean_object* v_ring_2494_){
_start:
{
lean_object* v_fieldInst_x3f_2495_; 
v_fieldInst_x3f_2495_ = lean_ctor_get(v_ring_2494_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2495_) == 1)
{
lean_object* v_divFn_x3f_2496_; 
lean_inc_ref(v_fieldInst_x3f_2495_);
v_divFn_x3f_2496_ = lean_ctor_get(v_ring_2494_, 2);
if (lean_obj_tag(v_divFn_x3f_2496_) == 1)
{
lean_object* v_val_2497_; lean_object* v___x_2498_; 
lean_inc_ref(v_divFn_x3f_2496_);
lean_dec_ref_known(v_fieldInst_x3f_2495_, 1);
lean_dec_ref(v_ring_2494_);
lean_dec(v___f_2493_);
lean_dec(v_toBind_2492_);
lean_dec_ref(v_inst_2491_);
lean_dec_ref(v_inst_2490_);
lean_dec_ref(v_inst_2489_);
lean_dec(v_inst_2488_);
v_val_2497_ = lean_ctor_get(v_divFn_x3f_2496_, 0);
lean_inc(v_val_2497_);
lean_dec_ref_known(v_divFn_x3f_2496_, 1);
v___x_2498_ = lean_apply_2(v_toPure_2487_, lean_box(0), v_val_2497_);
return v___x_2498_;
}
else
{
lean_object* v_toRing_2499_; lean_object* v_val_2500_; lean_object* v_type_2501_; lean_object* v_u_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v_expectedInst_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; 
lean_dec(v_toPure_2487_);
v_toRing_2499_ = lean_ctor_get(v_ring_2494_, 0);
lean_inc_ref(v_toRing_2499_);
lean_dec_ref(v_ring_2494_);
v_val_2500_ = lean_ctor_get(v_fieldInst_x3f_2495_, 0);
lean_inc(v_val_2500_);
lean_dec_ref_known(v_fieldInst_x3f_2495_, 1);
v_type_2501_ = lean_ctor_get(v_toRing_2499_, 1);
lean_inc_ref_n(v_type_2501_, 3);
v_u_2502_ = lean_ctor_get(v_toRing_2499_, 2);
lean_inc_n(v_u_2502_, 2);
lean_dec_ref(v_toRing_2499_);
v___x_2503_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__1));
v___x_2504_ = lean_box(0);
v___x_2505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2505_, 0, v_u_2502_);
lean_ctor_set(v___x_2505_, 1, v___x_2504_);
lean_inc_ref(v___x_2505_);
v___x_2506_ = l_Lean_mkConst(v___x_2503_, v___x_2505_);
v___x_2507_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3));
v___x_2508_ = l_Lean_mkConst(v___x_2507_, v___x_2505_);
v___x_2509_ = l_Lean_mkAppB(v___x_2508_, v_type_2501_, v_val_2500_);
v_expectedInst_2510_ = l_Lean_mkAppB(v___x_2506_, v_type_2501_, v___x_2509_);
v___x_2511_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__5));
v___x_2512_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__7));
v___x_2513_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2488_, v_inst_2489_, v_inst_2490_, v_inst_2491_, v_type_2501_, v_u_2502_, v___x_2511_, v___x_2512_, v_expectedInst_2510_);
v___x_2514_ = lean_apply_4(v_toBind_2492_, lean_box(0), lean_box(0), v___x_2513_, v___f_2493_);
return v___x_2514_;
}
}
else
{
lean_object* v_toRing_2515_; lean_object* v_type_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; 
lean_dec(v___f_2493_);
lean_dec(v_toBind_2492_);
lean_dec_ref(v_inst_2491_);
lean_dec(v_inst_2488_);
lean_dec(v_toPure_2487_);
v_toRing_2515_ = lean_ctor_get(v_ring_2494_, 0);
lean_inc_ref(v_toRing_2515_);
lean_dec_ref(v_ring_2494_);
v_type_2516_ = lean_ctor_get(v_toRing_2515_, 1);
lean_inc_ref(v_type_2516_);
lean_dec_ref(v_toRing_2515_);
v___x_2517_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2518_ = l_Lean_indentExpr(v_type_2516_);
v___x_2519_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2519_, 0, v___x_2517_);
lean_ctor_set(v___x_2519_, 1, v___x_2518_);
v___x_2520_ = l_Lean_throwError___redArg(v_inst_2490_, v_inst_2489_, v___x_2519_);
return v___x_2520_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg(lean_object* v_inst_2521_, lean_object* v_inst_2522_, lean_object* v_inst_2523_, lean_object* v_inst_2524_, lean_object* v_inst_2525_){
_start:
{
lean_object* v_toApplicative_2526_; lean_object* v_toBind_2527_; lean_object* v_getCommRing_2528_; lean_object* v_modifyCommRing_2529_; lean_object* v_toPure_2530_; lean_object* v___f_2531_; lean_object* v___f_2532_; lean_object* v___x_2533_; 
v_toApplicative_2526_ = lean_ctor_get(v_inst_2523_, 0);
v_toBind_2527_ = lean_ctor_get(v_inst_2523_, 1);
lean_inc_n(v_toBind_2527_, 3);
v_getCommRing_2528_ = lean_ctor_get(v_inst_2525_, 0);
lean_inc(v_getCommRing_2528_);
v_modifyCommRing_2529_ = lean_ctor_get(v_inst_2525_, 1);
lean_inc(v_modifyCommRing_2529_);
lean_dec_ref(v_inst_2525_);
v_toPure_2530_ = lean_ctor_get(v_toApplicative_2526_, 1);
lean_inc_n(v_toPure_2530_, 2);
v___f_2531_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2531_, 0, v_toPure_2530_);
lean_closure_set(v___f_2531_, 1, v_modifyCommRing_2529_);
lean_closure_set(v___f_2531_, 2, v_toBind_2527_);
v___f_2532_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2532_, 0, v_toPure_2530_);
lean_closure_set(v___f_2532_, 1, v_inst_2521_);
lean_closure_set(v___f_2532_, 2, v_inst_2522_);
lean_closure_set(v___f_2532_, 3, v_inst_2523_);
lean_closure_set(v___f_2532_, 4, v_inst_2524_);
lean_closure_set(v___f_2532_, 5, v_toBind_2527_);
lean_closure_set(v___f_2532_, 6, v___f_2531_);
v___x_2533_ = lean_apply_4(v_toBind_2527_, lean_box(0), lean_box(0), v_getCommRing_2528_, v___f_2532_);
return v___x_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn(lean_object* v_m_2534_, lean_object* v_inst_2535_, lean_object* v_inst_2536_, lean_object* v_inst_2537_, lean_object* v_inst_2538_, lean_object* v_inst_2539_){
_start:
{
lean_object* v___x_2540_; 
v___x_2540_ = l_Lean_Meta_Sym_Arith_getDivFn___redArg(v_inst_2535_, v_inst_2536_, v_inst_2537_, v_inst_2538_, v_inst_2539_);
return v___x_2540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__0(lean_object* v_zpowFn_2541_, lean_object* v_s_2542_){
_start:
{
lean_object* v_toRing_2543_; lean_object* v_invFn_x3f_2544_; lean_object* v_divFn_x3f_2545_; lean_object* v_semiringId_x3f_2546_; lean_object* v_commSemiringInst_2547_; lean_object* v_commRingInst_2548_; lean_object* v_noZeroDivInst_x3f_2549_; lean_object* v_fieldInst_x3f_2550_; lean_object* v_powIdentityInst_x3f_2551_; lean_object* v___x_2553_; uint8_t v_isShared_2554_; uint8_t v_isSharedCheck_2559_; 
v_toRing_2543_ = lean_ctor_get(v_s_2542_, 0);
v_invFn_x3f_2544_ = lean_ctor_get(v_s_2542_, 1);
v_divFn_x3f_2545_ = lean_ctor_get(v_s_2542_, 2);
v_semiringId_x3f_2546_ = lean_ctor_get(v_s_2542_, 4);
v_commSemiringInst_2547_ = lean_ctor_get(v_s_2542_, 5);
v_commRingInst_2548_ = lean_ctor_get(v_s_2542_, 6);
v_noZeroDivInst_x3f_2549_ = lean_ctor_get(v_s_2542_, 7);
v_fieldInst_x3f_2550_ = lean_ctor_get(v_s_2542_, 8);
v_powIdentityInst_x3f_2551_ = lean_ctor_get(v_s_2542_, 9);
v_isSharedCheck_2559_ = !lean_is_exclusive(v_s_2542_);
if (v_isSharedCheck_2559_ == 0)
{
lean_object* v_unused_2560_; 
v_unused_2560_ = lean_ctor_get(v_s_2542_, 3);
lean_dec(v_unused_2560_);
v___x_2553_ = v_s_2542_;
v_isShared_2554_ = v_isSharedCheck_2559_;
goto v_resetjp_2552_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2551_);
lean_inc(v_fieldInst_x3f_2550_);
lean_inc(v_noZeroDivInst_x3f_2549_);
lean_inc(v_commRingInst_2548_);
lean_inc(v_commSemiringInst_2547_);
lean_inc(v_semiringId_x3f_2546_);
lean_inc(v_divFn_x3f_2545_);
lean_inc(v_invFn_x3f_2544_);
lean_inc(v_toRing_2543_);
lean_dec(v_s_2542_);
v___x_2553_ = lean_box(0);
v_isShared_2554_ = v_isSharedCheck_2559_;
goto v_resetjp_2552_;
}
v_resetjp_2552_:
{
lean_object* v___x_2555_; lean_object* v___x_2557_; 
v___x_2555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2555_, 0, v_zpowFn_2541_);
if (v_isShared_2554_ == 0)
{
lean_ctor_set(v___x_2553_, 3, v___x_2555_);
v___x_2557_ = v___x_2553_;
goto v_reusejp_2556_;
}
else
{
lean_object* v_reuseFailAlloc_2558_; 
v_reuseFailAlloc_2558_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2558_, 0, v_toRing_2543_);
lean_ctor_set(v_reuseFailAlloc_2558_, 1, v_invFn_x3f_2544_);
lean_ctor_set(v_reuseFailAlloc_2558_, 2, v_divFn_x3f_2545_);
lean_ctor_set(v_reuseFailAlloc_2558_, 3, v___x_2555_);
lean_ctor_set(v_reuseFailAlloc_2558_, 4, v_semiringId_x3f_2546_);
lean_ctor_set(v_reuseFailAlloc_2558_, 5, v_commSemiringInst_2547_);
lean_ctor_set(v_reuseFailAlloc_2558_, 6, v_commRingInst_2548_);
lean_ctor_set(v_reuseFailAlloc_2558_, 7, v_noZeroDivInst_x3f_2549_);
lean_ctor_set(v_reuseFailAlloc_2558_, 8, v_fieldInst_x3f_2550_);
lean_ctor_set(v_reuseFailAlloc_2558_, 9, v_powIdentityInst_x3f_2551_);
v___x_2557_ = v_reuseFailAlloc_2558_;
goto v_reusejp_2556_;
}
v_reusejp_2556_:
{
return v___x_2557_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__1(lean_object* v_toPure_2561_, lean_object* v_zpowFn_2562_, lean_object* v_____r_2563_){
_start:
{
lean_object* v___x_2564_; 
v___x_2564_ = lean_apply_2(v_toPure_2561_, lean_box(0), v_zpowFn_2562_);
return v___x_2564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__2(lean_object* v_toPure_2565_, lean_object* v_modifyCommRing_2566_, lean_object* v_toBind_2567_, lean_object* v_zpowFn_2568_){
_start:
{
lean_object* v___f_2569_; lean_object* v___f_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; 
lean_inc_ref(v_zpowFn_2568_);
v___f_2569_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2569_, 0, v_zpowFn_2568_);
v___f_2570_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2570_, 0, v_toPure_2565_);
lean_closure_set(v___f_2570_, 1, v_zpowFn_2568_);
v___x_2571_ = lean_apply_1(v_modifyCommRing_2566_, v___f_2569_);
v___x_2572_ = lean_apply_4(v_toBind_2567_, lean_box(0), lean_box(0), v___x_2571_, v___f_2570_);
return v___x_2572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__3(lean_object* v_inst_2573_, lean_object* v___x_2574_, lean_object* v___x_2575_, lean_object* v_type_2576_, lean_object* v___x_2577_, lean_object* v_inst_2578_, lean_object* v_toBind_2579_, lean_object* v___f_2580_, lean_object* v_____r_2581_){
_start:
{
lean_object* v_canonExpr_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; 
v_canonExpr_2582_ = lean_ctor_get(v_inst_2573_, 0);
lean_inc(v_canonExpr_2582_);
lean_dec_ref(v_inst_2573_);
v___x_2583_ = l_Lean_mkConst(v___x_2574_, v___x_2575_);
lean_inc_ref(v_type_2576_);
v___x_2584_ = l_Lean_mkApp4(v___x_2583_, v_type_2576_, v___x_2577_, v_type_2576_, v_inst_2578_);
v___x_2585_ = lean_apply_1(v_canonExpr_2582_, v___x_2584_);
v___x_2586_ = lean_apply_4(v_toBind_2579_, lean_box(0), lean_box(0), v___x_2585_, v___f_2580_);
return v___x_2586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4(lean_object* v___x_2593_, lean_object* v_inst_2594_, lean_object* v___x_2595_, lean_object* v_type_2596_, lean_object* v___x_2597_, lean_object* v_toBind_2598_, lean_object* v___f_2599_, lean_object* v___x_2600_, lean_object* v_val_2601_, lean_object* v_inst_2602_, lean_object* v_inst_2603_){
_start:
{
lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___f_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2604_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4));
v___x_2605_ = l_Lean_Name_mkStr2(v___x_2593_, v___x_2604_);
lean_inc(v_toBind_2598_);
lean_inc_ref(v_inst_2603_);
lean_inc_ref(v_type_2596_);
lean_inc(v___x_2605_);
v___f_2606_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__3), 9, 8);
lean_closure_set(v___f_2606_, 0, v_inst_2594_);
lean_closure_set(v___f_2606_, 1, v___x_2605_);
lean_closure_set(v___f_2606_, 2, v___x_2595_);
lean_closure_set(v___f_2606_, 3, v_type_2596_);
lean_closure_set(v___f_2606_, 4, v___x_2597_);
lean_closure_set(v___f_2606_, 5, v_inst_2603_);
lean_closure_set(v___f_2606_, 6, v_toBind_2598_);
lean_closure_set(v___f_2606_, 7, v___f_2599_);
v___x_2607_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1));
v___x_2608_ = l_Lean_mkConst(v___x_2607_, v___x_2600_);
v___x_2609_ = l_Lean_mkAppB(v___x_2608_, v_type_2596_, v_val_2601_);
v___x_2610_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_2610_, 0, v___x_2605_);
lean_closure_set(v___x_2610_, 1, v_inst_2603_);
lean_closure_set(v___x_2610_, 2, v___x_2609_);
v___x_2611_ = lean_apply_2(v_inst_2602_, lean_box(0), v___x_2610_);
v___x_2612_ = lean_apply_4(v_toBind_2598_, lean_box(0), lean_box(0), v___x_2611_, v___f_2606_);
return v___x_2612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__5(lean_object* v_toPure_2613_, lean_object* v_inst_2614_, lean_object* v_toBind_2615_, lean_object* v___f_2616_, lean_object* v_inst_2617_, lean_object* v_inst_2618_, lean_object* v_inst_2619_, lean_object* v_ring_2620_){
_start:
{
lean_object* v_fieldInst_x3f_2621_; 
v_fieldInst_x3f_2621_ = lean_ctor_get(v_ring_2620_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2621_) == 1)
{
lean_object* v_zpowFn_x3f_2622_; 
lean_inc_ref(v_fieldInst_x3f_2621_);
v_zpowFn_x3f_2622_ = lean_ctor_get(v_ring_2620_, 3);
if (lean_obj_tag(v_zpowFn_x3f_2622_) == 1)
{
lean_object* v_val_2623_; lean_object* v___x_2624_; 
lean_inc_ref(v_zpowFn_x3f_2622_);
lean_dec_ref_known(v_fieldInst_x3f_2621_, 1);
lean_dec_ref(v_ring_2620_);
lean_dec_ref(v_inst_2619_);
lean_dec_ref(v_inst_2618_);
lean_dec(v_inst_2617_);
lean_dec(v___f_2616_);
lean_dec(v_toBind_2615_);
lean_dec_ref(v_inst_2614_);
v_val_2623_ = lean_ctor_get(v_zpowFn_x3f_2622_, 0);
lean_inc(v_val_2623_);
lean_dec_ref_known(v_zpowFn_x3f_2622_, 1);
v___x_2624_ = lean_apply_2(v_toPure_2613_, lean_box(0), v_val_2623_);
return v___x_2624_;
}
else
{
lean_object* v_toRing_2625_; lean_object* v_val_2626_; lean_object* v_type_2627_; lean_object* v_u_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___f_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; 
lean_dec(v_toPure_2613_);
v_toRing_2625_ = lean_ctor_get(v_ring_2620_, 0);
lean_inc_ref(v_toRing_2625_);
lean_dec_ref(v_ring_2620_);
v_val_2626_ = lean_ctor_get(v_fieldInst_x3f_2621_, 0);
lean_inc(v_val_2626_);
lean_dec_ref_known(v_fieldInst_x3f_2621_, 1);
v_type_2627_ = lean_ctor_get(v_toRing_2625_, 1);
lean_inc_ref_n(v_type_2627_, 3);
v_u_2628_ = lean_ctor_get(v_toRing_2625_, 2);
lean_inc_n(v_u_2628_, 2);
lean_dec_ref(v_toRing_2625_);
v___x_2629_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0));
v___x_2630_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1));
v___x_2631_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_2632_ = lean_box(0);
v___x_2633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2633_, 0, v_u_2628_);
lean_ctor_set(v___x_2633_, 1, v___x_2632_);
lean_inc_ref(v___x_2633_);
v___x_2634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2634_, 0, v___x_2631_);
lean_ctor_set(v___x_2634_, 1, v___x_2633_);
v___x_2635_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2635_, 0, v_u_2628_);
lean_ctor_set(v___x_2635_, 1, v___x_2634_);
lean_inc_ref(v___x_2635_);
v___x_2636_ = l_Lean_mkConst(v___x_2630_, v___x_2635_);
v___x_2637_ = l_Lean_Int_mkType;
lean_inc(v_toBind_2615_);
lean_inc_ref(v_inst_2614_);
v___f_2638_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4), 11, 10);
lean_closure_set(v___f_2638_, 0, v___x_2629_);
lean_closure_set(v___f_2638_, 1, v_inst_2614_);
lean_closure_set(v___f_2638_, 2, v___x_2635_);
lean_closure_set(v___f_2638_, 3, v_type_2627_);
lean_closure_set(v___f_2638_, 4, v___x_2637_);
lean_closure_set(v___f_2638_, 5, v_toBind_2615_);
lean_closure_set(v___f_2638_, 6, v___f_2616_);
lean_closure_set(v___f_2638_, 7, v___x_2633_);
lean_closure_set(v___f_2638_, 8, v_val_2626_);
lean_closure_set(v___f_2638_, 9, v_inst_2617_);
v___x_2639_ = l_Lean_mkApp3(v___x_2636_, v_type_2627_, v___x_2637_, v_type_2627_);
v___x_2640_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_2618_, v_inst_2619_, v_inst_2614_, v___x_2639_);
v___x_2641_ = lean_apply_4(v_toBind_2615_, lean_box(0), lean_box(0), v___x_2640_, v___f_2638_);
return v___x_2641_;
}
}
else
{
lean_object* v_toRing_2642_; lean_object* v_type_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; 
lean_dec(v_inst_2617_);
lean_dec(v___f_2616_);
lean_dec(v_toBind_2615_);
lean_dec_ref(v_inst_2614_);
lean_dec(v_toPure_2613_);
v_toRing_2642_ = lean_ctor_get(v_ring_2620_, 0);
lean_inc_ref(v_toRing_2642_);
lean_dec_ref(v_ring_2620_);
v_type_2643_ = lean_ctor_get(v_toRing_2642_, 1);
lean_inc_ref(v_type_2643_);
lean_dec_ref(v_toRing_2642_);
v___x_2644_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2645_ = l_Lean_indentExpr(v_type_2643_);
v___x_2646_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2644_);
lean_ctor_set(v___x_2646_, 1, v___x_2645_);
v___x_2647_ = l_Lean_throwError___redArg(v_inst_2618_, v_inst_2619_, v___x_2646_);
return v___x_2647_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg(lean_object* v_inst_2648_, lean_object* v_inst_2649_, lean_object* v_inst_2650_, lean_object* v_inst_2651_, lean_object* v_inst_2652_){
_start:
{
lean_object* v_toApplicative_2653_; lean_object* v_toBind_2654_; lean_object* v_getCommRing_2655_; lean_object* v_modifyCommRing_2656_; lean_object* v_toPure_2657_; lean_object* v___f_2658_; lean_object* v___f_2659_; lean_object* v___x_2660_; 
v_toApplicative_2653_ = lean_ctor_get(v_inst_2650_, 0);
v_toBind_2654_ = lean_ctor_get(v_inst_2650_, 1);
lean_inc_n(v_toBind_2654_, 3);
v_getCommRing_2655_ = lean_ctor_get(v_inst_2652_, 0);
lean_inc(v_getCommRing_2655_);
v_modifyCommRing_2656_ = lean_ctor_get(v_inst_2652_, 1);
lean_inc(v_modifyCommRing_2656_);
lean_dec_ref(v_inst_2652_);
v_toPure_2657_ = lean_ctor_get(v_toApplicative_2653_, 1);
lean_inc_n(v_toPure_2657_, 2);
v___f_2658_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2658_, 0, v_toPure_2657_);
lean_closure_set(v___f_2658_, 1, v_modifyCommRing_2656_);
lean_closure_set(v___f_2658_, 2, v_toBind_2654_);
v___f_2659_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__5), 8, 7);
lean_closure_set(v___f_2659_, 0, v_toPure_2657_);
lean_closure_set(v___f_2659_, 1, v_inst_2651_);
lean_closure_set(v___f_2659_, 2, v_toBind_2654_);
lean_closure_set(v___f_2659_, 3, v___f_2658_);
lean_closure_set(v___f_2659_, 4, v_inst_2648_);
lean_closure_set(v___f_2659_, 5, v_inst_2650_);
lean_closure_set(v___f_2659_, 6, v_inst_2649_);
v___x_2660_ = lean_apply_4(v_toBind_2654_, lean_box(0), lean_box(0), v_getCommRing_2655_, v___f_2659_);
return v___x_2660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn(lean_object* v_m_2661_, lean_object* v_inst_2662_, lean_object* v_inst_2663_, lean_object* v_inst_2664_, lean_object* v_inst_2665_, lean_object* v_inst_2666_){
_start:
{
lean_object* v___x_2667_; 
v___x_2667_ = l_Lean_Meta_Sym_Arith_getZPowFn___redArg(v_inst_2662_, v_inst_2663_, v_inst_2664_, v_inst_2665_, v_inst_2666_);
return v___x_2667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__0(lean_object* v_fn_2668_, lean_object* v_s_2669_){
_start:
{
lean_object* v_id_2670_; lean_object* v_type_2671_; lean_object* v_u_2672_; lean_object* v_semiringInst_2673_; lean_object* v_charInst_x3f_2674_; uint8_t v_symbolicChar_2675_; lean_object* v_addFn_x3f_2676_; lean_object* v_mulFn_x3f_2677_; lean_object* v_powFn_x3f_2678_; lean_object* v_natCastFn_x3f_2679_; lean_object* v___x_2681_; uint8_t v_isShared_2682_; uint8_t v_isSharedCheck_2687_; 
v_id_2670_ = lean_ctor_get(v_s_2669_, 0);
v_type_2671_ = lean_ctor_get(v_s_2669_, 1);
v_u_2672_ = lean_ctor_get(v_s_2669_, 2);
v_semiringInst_2673_ = lean_ctor_get(v_s_2669_, 3);
v_charInst_x3f_2674_ = lean_ctor_get(v_s_2669_, 4);
v_symbolicChar_2675_ = lean_ctor_get_uint8(v_s_2669_, sizeof(void*)*10);
v_addFn_x3f_2676_ = lean_ctor_get(v_s_2669_, 5);
v_mulFn_x3f_2677_ = lean_ctor_get(v_s_2669_, 6);
v_powFn_x3f_2678_ = lean_ctor_get(v_s_2669_, 7);
v_natCastFn_x3f_2679_ = lean_ctor_get(v_s_2669_, 8);
v_isSharedCheck_2687_ = !lean_is_exclusive(v_s_2669_);
if (v_isSharedCheck_2687_ == 0)
{
lean_object* v_unused_2688_; 
v_unused_2688_ = lean_ctor_get(v_s_2669_, 9);
lean_dec(v_unused_2688_);
v___x_2681_ = v_s_2669_;
v_isShared_2682_ = v_isSharedCheck_2687_;
goto v_resetjp_2680_;
}
else
{
lean_inc(v_natCastFn_x3f_2679_);
lean_inc(v_powFn_x3f_2678_);
lean_inc(v_mulFn_x3f_2677_);
lean_inc(v_addFn_x3f_2676_);
lean_inc(v_charInst_x3f_2674_);
lean_inc(v_semiringInst_2673_);
lean_inc(v_u_2672_);
lean_inc(v_type_2671_);
lean_inc(v_id_2670_);
lean_dec(v_s_2669_);
v___x_2681_ = lean_box(0);
v_isShared_2682_ = v_isSharedCheck_2687_;
goto v_resetjp_2680_;
}
v_resetjp_2680_:
{
lean_object* v___x_2683_; lean_object* v___x_2685_; 
v___x_2683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2683_, 0, v_fn_2668_);
if (v_isShared_2682_ == 0)
{
lean_ctor_set(v___x_2681_, 9, v___x_2683_);
v___x_2685_ = v___x_2681_;
goto v_reusejp_2684_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v_id_2670_);
lean_ctor_set(v_reuseFailAlloc_2686_, 1, v_type_2671_);
lean_ctor_set(v_reuseFailAlloc_2686_, 2, v_u_2672_);
lean_ctor_set(v_reuseFailAlloc_2686_, 3, v_semiringInst_2673_);
lean_ctor_set(v_reuseFailAlloc_2686_, 4, v_charInst_x3f_2674_);
lean_ctor_set(v_reuseFailAlloc_2686_, 5, v_addFn_x3f_2676_);
lean_ctor_set(v_reuseFailAlloc_2686_, 6, v_mulFn_x3f_2677_);
lean_ctor_set(v_reuseFailAlloc_2686_, 7, v_powFn_x3f_2678_);
lean_ctor_set(v_reuseFailAlloc_2686_, 8, v_natCastFn_x3f_2679_);
lean_ctor_set(v_reuseFailAlloc_2686_, 9, v___x_2683_);
lean_ctor_set_uint8(v_reuseFailAlloc_2686_, sizeof(void*)*10, v_symbolicChar_2675_);
v___x_2685_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2684_;
}
v_reusejp_2684_:
{
return v___x_2685_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__2(lean_object* v_toPure_2689_, lean_object* v_modifySemiring_2690_, lean_object* v_toBind_2691_, lean_object* v_fn_2692_){
_start:
{
lean_object* v___f_2693_; lean_object* v___f_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; 
lean_inc_ref(v_fn_2692_);
v___f_2693_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2693_, 0, v_fn_2692_);
v___f_2694_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2694_, 0, v_toPure_2689_);
lean_closure_set(v___f_2694_, 1, v_fn_2692_);
v___x_2695_ = lean_apply_1(v_modifySemiring_2690_, v___f_2693_);
v___x_2696_ = lean_apply_4(v_toBind_2691_, lean_box(0), lean_box(0), v___x_2695_, v___f_2694_);
return v___x_2696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__1(lean_object* v_toPure_2697_, lean_object* v_inst_2698_, lean_object* v_inst_2699_, lean_object* v_inst_2700_, lean_object* v_toBind_2701_, lean_object* v___f_2702_, lean_object* v_sr_2703_){
_start:
{
lean_object* v_natSMulFn_x3f_2704_; 
v_natSMulFn_x3f_2704_ = lean_ctor_get(v_sr_2703_, 9);
if (lean_obj_tag(v_natSMulFn_x3f_2704_) == 1)
{
lean_object* v_val_2705_; lean_object* v___x_2706_; 
lean_inc_ref(v_natSMulFn_x3f_2704_);
lean_dec_ref(v_sr_2703_);
lean_dec(v___f_2702_);
lean_dec(v_toBind_2701_);
lean_dec_ref(v_inst_2700_);
lean_dec_ref(v_inst_2699_);
lean_dec(v_inst_2698_);
v_val_2705_ = lean_ctor_get(v_natSMulFn_x3f_2704_, 0);
lean_inc(v_val_2705_);
lean_dec_ref_known(v_natSMulFn_x3f_2704_, 1);
v___x_2706_ = lean_apply_2(v_toPure_2697_, lean_box(0), v_val_2705_);
return v___x_2706_;
}
else
{
lean_object* v_type_2707_; lean_object* v_u_2708_; lean_object* v_semiringInst_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; 
lean_dec(v_toPure_2697_);
v_type_2707_ = lean_ctor_get(v_sr_2703_, 1);
lean_inc_ref_n(v_type_2707_, 2);
v_u_2708_ = lean_ctor_get(v_sr_2703_, 2);
lean_inc_n(v_u_2708_, 2);
v_semiringInst_2709_ = lean_ctor_get(v_sr_2703_, 3);
lean_inc_ref(v_semiringInst_2709_);
lean_dec_ref(v_sr_2703_);
v___x_2710_ = l_Lean_Nat_mkType;
v___x_2711_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0));
v___x_2712_ = lean_box(0);
v___x_2713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2713_, 0, v_u_2708_);
lean_ctor_set(v___x_2713_, 1, v___x_2712_);
v___x_2714_ = l_Lean_mkConst(v___x_2711_, v___x_2713_);
v___x_2715_ = l_Lean_mkAppB(v___x_2714_, v_type_2707_, v_semiringInst_2709_);
v___x_2716_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_2698_, v_inst_2699_, v_inst_2700_, v_u_2708_, v_type_2707_, v___x_2710_, v___x_2715_);
v___x_2717_ = lean_apply_4(v_toBind_2701_, lean_box(0), lean_box(0), v___x_2716_, v___f_2702_);
return v___x_2717_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg(lean_object* v_inst_2718_, lean_object* v_inst_2719_, lean_object* v_inst_2720_, lean_object* v_inst_2721_){
_start:
{
lean_object* v_toApplicative_2722_; lean_object* v_toBind_2723_; lean_object* v_getSemiring_2724_; lean_object* v_modifySemiring_2725_; lean_object* v_toPure_2726_; lean_object* v___f_2727_; lean_object* v___f_2728_; lean_object* v___x_2729_; 
v_toApplicative_2722_ = lean_ctor_get(v_inst_2719_, 0);
v_toBind_2723_ = lean_ctor_get(v_inst_2719_, 1);
lean_inc_n(v_toBind_2723_, 3);
v_getSemiring_2724_ = lean_ctor_get(v_inst_2721_, 0);
lean_inc(v_getSemiring_2724_);
v_modifySemiring_2725_ = lean_ctor_get(v_inst_2721_, 1);
lean_inc(v_modifySemiring_2725_);
lean_dec_ref(v_inst_2721_);
v_toPure_2726_ = lean_ctor_get(v_toApplicative_2722_, 1);
lean_inc_n(v_toPure_2726_, 2);
v___f_2727_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2727_, 0, v_toPure_2726_);
lean_closure_set(v___f_2727_, 1, v_modifySemiring_2725_);
lean_closure_set(v___f_2727_, 2, v_toBind_2723_);
v___f_2728_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2728_, 0, v_toPure_2726_);
lean_closure_set(v___f_2728_, 1, v_inst_2718_);
lean_closure_set(v___f_2728_, 2, v_inst_2719_);
lean_closure_set(v___f_2728_, 3, v_inst_2720_);
lean_closure_set(v___f_2728_, 4, v_toBind_2723_);
lean_closure_set(v___f_2728_, 5, v___f_2727_);
v___x_2729_ = lean_apply_4(v_toBind_2723_, lean_box(0), lean_box(0), v_getSemiring_2724_, v___f_2728_);
return v___x_2729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27(lean_object* v_m_2730_, lean_object* v_inst_2731_, lean_object* v_inst_2732_, lean_object* v_inst_2733_, lean_object* v_inst_2734_){
_start:
{
lean_object* v___x_2735_; 
v___x_2735_ = l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg(v_inst_2731_, v_inst_2732_, v_inst_2733_, v_inst_2734_);
return v___x_2735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__0(lean_object* v_addFn_2736_, lean_object* v_s_2737_){
_start:
{
lean_object* v_id_2738_; lean_object* v_type_2739_; lean_object* v_u_2740_; lean_object* v_semiringInst_2741_; lean_object* v_charInst_x3f_2742_; uint8_t v_symbolicChar_2743_; lean_object* v_mulFn_x3f_2744_; lean_object* v_powFn_x3f_2745_; lean_object* v_natCastFn_x3f_2746_; lean_object* v_natSMulFn_x3f_2747_; lean_object* v___x_2749_; uint8_t v_isShared_2750_; uint8_t v_isSharedCheck_2755_; 
v_id_2738_ = lean_ctor_get(v_s_2737_, 0);
v_type_2739_ = lean_ctor_get(v_s_2737_, 1);
v_u_2740_ = lean_ctor_get(v_s_2737_, 2);
v_semiringInst_2741_ = lean_ctor_get(v_s_2737_, 3);
v_charInst_x3f_2742_ = lean_ctor_get(v_s_2737_, 4);
v_symbolicChar_2743_ = lean_ctor_get_uint8(v_s_2737_, sizeof(void*)*10);
v_mulFn_x3f_2744_ = lean_ctor_get(v_s_2737_, 6);
v_powFn_x3f_2745_ = lean_ctor_get(v_s_2737_, 7);
v_natCastFn_x3f_2746_ = lean_ctor_get(v_s_2737_, 8);
v_natSMulFn_x3f_2747_ = lean_ctor_get(v_s_2737_, 9);
v_isSharedCheck_2755_ = !lean_is_exclusive(v_s_2737_);
if (v_isSharedCheck_2755_ == 0)
{
lean_object* v_unused_2756_; 
v_unused_2756_ = lean_ctor_get(v_s_2737_, 5);
lean_dec(v_unused_2756_);
v___x_2749_ = v_s_2737_;
v_isShared_2750_ = v_isSharedCheck_2755_;
goto v_resetjp_2748_;
}
else
{
lean_inc(v_natSMulFn_x3f_2747_);
lean_inc(v_natCastFn_x3f_2746_);
lean_inc(v_powFn_x3f_2745_);
lean_inc(v_mulFn_x3f_2744_);
lean_inc(v_charInst_x3f_2742_);
lean_inc(v_semiringInst_2741_);
lean_inc(v_u_2740_);
lean_inc(v_type_2739_);
lean_inc(v_id_2738_);
lean_dec(v_s_2737_);
v___x_2749_ = lean_box(0);
v_isShared_2750_ = v_isSharedCheck_2755_;
goto v_resetjp_2748_;
}
v_resetjp_2748_:
{
lean_object* v___x_2751_; lean_object* v___x_2753_; 
v___x_2751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2751_, 0, v_addFn_2736_);
if (v_isShared_2750_ == 0)
{
lean_ctor_set(v___x_2749_, 5, v___x_2751_);
v___x_2753_ = v___x_2749_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2754_; 
v_reuseFailAlloc_2754_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2754_, 0, v_id_2738_);
lean_ctor_set(v_reuseFailAlloc_2754_, 1, v_type_2739_);
lean_ctor_set(v_reuseFailAlloc_2754_, 2, v_u_2740_);
lean_ctor_set(v_reuseFailAlloc_2754_, 3, v_semiringInst_2741_);
lean_ctor_set(v_reuseFailAlloc_2754_, 4, v_charInst_x3f_2742_);
lean_ctor_set(v_reuseFailAlloc_2754_, 5, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2754_, 6, v_mulFn_x3f_2744_);
lean_ctor_set(v_reuseFailAlloc_2754_, 7, v_powFn_x3f_2745_);
lean_ctor_set(v_reuseFailAlloc_2754_, 8, v_natCastFn_x3f_2746_);
lean_ctor_set(v_reuseFailAlloc_2754_, 9, v_natSMulFn_x3f_2747_);
lean_ctor_set_uint8(v_reuseFailAlloc_2754_, sizeof(void*)*10, v_symbolicChar_2743_);
v___x_2753_ = v_reuseFailAlloc_2754_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
return v___x_2753_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__2(lean_object* v_toPure_2757_, lean_object* v_modifySemiring_2758_, lean_object* v_toBind_2759_, lean_object* v_addFn_2760_){
_start:
{
lean_object* v___f_2761_; lean_object* v___f_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; 
lean_inc_ref(v_addFn_2760_);
v___f_2761_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2761_, 0, v_addFn_2760_);
v___f_2762_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2762_, 0, v_toPure_2757_);
lean_closure_set(v___f_2762_, 1, v_addFn_2760_);
v___x_2763_ = lean_apply_1(v_modifySemiring_2758_, v___f_2761_);
v___x_2764_ = lean_apply_4(v_toBind_2759_, lean_box(0), lean_box(0), v___x_2763_, v___f_2762_);
return v___x_2764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__1(lean_object* v_toPure_2765_, lean_object* v_inst_2766_, lean_object* v_inst_2767_, lean_object* v_inst_2768_, lean_object* v_inst_2769_, lean_object* v_toBind_2770_, lean_object* v___f_2771_, lean_object* v_sr_2772_){
_start:
{
lean_object* v_addFn_x3f_2773_; 
v_addFn_x3f_2773_ = lean_ctor_get(v_sr_2772_, 5);
if (lean_obj_tag(v_addFn_x3f_2773_) == 1)
{
lean_object* v_val_2774_; lean_object* v___x_2775_; 
lean_inc_ref(v_addFn_x3f_2773_);
lean_dec_ref(v_sr_2772_);
lean_dec(v___f_2771_);
lean_dec(v_toBind_2770_);
lean_dec_ref(v_inst_2769_);
lean_dec_ref(v_inst_2768_);
lean_dec_ref(v_inst_2767_);
lean_dec(v_inst_2766_);
v_val_2774_ = lean_ctor_get(v_addFn_x3f_2773_, 0);
lean_inc(v_val_2774_);
lean_dec_ref_known(v_addFn_x3f_2773_, 1);
v___x_2775_ = lean_apply_2(v_toPure_2765_, lean_box(0), v_val_2774_);
return v___x_2775_;
}
else
{
lean_object* v_type_2776_; lean_object* v_u_2777_; lean_object* v_semiringInst_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v_expectedInst_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; 
lean_dec(v_toPure_2765_);
v_type_2776_ = lean_ctor_get(v_sr_2772_, 1);
lean_inc_ref_n(v_type_2776_, 3);
v_u_2777_ = lean_ctor_get(v_sr_2772_, 2);
lean_inc_n(v_u_2777_, 2);
v_semiringInst_2778_ = lean_ctor_get(v_sr_2772_, 3);
lean_inc_ref(v_semiringInst_2778_);
lean_dec_ref(v_sr_2772_);
v___x_2779_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_2780_ = lean_box(0);
v___x_2781_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2781_, 0, v_u_2777_);
lean_ctor_set(v___x_2781_, 1, v___x_2780_);
lean_inc_ref(v___x_2781_);
v___x_2782_ = l_Lean_mkConst(v___x_2779_, v___x_2781_);
v___x_2783_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0));
v___x_2784_ = l_Lean_mkConst(v___x_2783_, v___x_2781_);
v___x_2785_ = l_Lean_mkAppB(v___x_2784_, v_type_2776_, v_semiringInst_2778_);
v_expectedInst_2786_ = l_Lean_mkAppB(v___x_2782_, v_type_2776_, v___x_2785_);
v___x_2787_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_2788_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_2789_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2766_, v_inst_2767_, v_inst_2768_, v_inst_2769_, v_type_2776_, v_u_2777_, v___x_2787_, v___x_2788_, v_expectedInst_2786_);
v___x_2790_ = lean_apply_4(v_toBind_2770_, lean_box(0), lean_box(0), v___x_2789_, v___f_2771_);
return v___x_2790_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg(lean_object* v_inst_2791_, lean_object* v_inst_2792_, lean_object* v_inst_2793_, lean_object* v_inst_2794_, lean_object* v_inst_2795_){
_start:
{
lean_object* v_toApplicative_2796_; lean_object* v_toBind_2797_; lean_object* v_getSemiring_2798_; lean_object* v_modifySemiring_2799_; lean_object* v_toPure_2800_; lean_object* v___f_2801_; lean_object* v___f_2802_; lean_object* v___x_2803_; 
v_toApplicative_2796_ = lean_ctor_get(v_inst_2793_, 0);
v_toBind_2797_ = lean_ctor_get(v_inst_2793_, 1);
lean_inc_n(v_toBind_2797_, 3);
v_getSemiring_2798_ = lean_ctor_get(v_inst_2795_, 0);
lean_inc(v_getSemiring_2798_);
v_modifySemiring_2799_ = lean_ctor_get(v_inst_2795_, 1);
lean_inc(v_modifySemiring_2799_);
lean_dec_ref(v_inst_2795_);
v_toPure_2800_ = lean_ctor_get(v_toApplicative_2796_, 1);
lean_inc_n(v_toPure_2800_, 2);
v___f_2801_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2801_, 0, v_toPure_2800_);
lean_closure_set(v___f_2801_, 1, v_modifySemiring_2799_);
lean_closure_set(v___f_2801_, 2, v_toBind_2797_);
v___f_2802_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2802_, 0, v_toPure_2800_);
lean_closure_set(v___f_2802_, 1, v_inst_2791_);
lean_closure_set(v___f_2802_, 2, v_inst_2792_);
lean_closure_set(v___f_2802_, 3, v_inst_2793_);
lean_closure_set(v___f_2802_, 4, v_inst_2794_);
lean_closure_set(v___f_2802_, 5, v_toBind_2797_);
lean_closure_set(v___f_2802_, 6, v___f_2801_);
v___x_2803_ = lean_apply_4(v_toBind_2797_, lean_box(0), lean_box(0), v_getSemiring_2798_, v___f_2802_);
return v___x_2803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27(lean_object* v_m_2804_, lean_object* v_inst_2805_, lean_object* v_inst_2806_, lean_object* v_inst_2807_, lean_object* v_inst_2808_, lean_object* v_inst_2809_){
_start:
{
lean_object* v___x_2810_; 
v___x_2810_ = l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg(v_inst_2805_, v_inst_2806_, v_inst_2807_, v_inst_2808_, v_inst_2809_);
return v___x_2810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__0(lean_object* v_mulFn_2811_, lean_object* v_s_2812_){
_start:
{
lean_object* v_id_2813_; lean_object* v_type_2814_; lean_object* v_u_2815_; lean_object* v_semiringInst_2816_; lean_object* v_charInst_x3f_2817_; uint8_t v_symbolicChar_2818_; lean_object* v_addFn_x3f_2819_; lean_object* v_powFn_x3f_2820_; lean_object* v_natCastFn_x3f_2821_; lean_object* v_natSMulFn_x3f_2822_; lean_object* v___x_2824_; uint8_t v_isShared_2825_; uint8_t v_isSharedCheck_2830_; 
v_id_2813_ = lean_ctor_get(v_s_2812_, 0);
v_type_2814_ = lean_ctor_get(v_s_2812_, 1);
v_u_2815_ = lean_ctor_get(v_s_2812_, 2);
v_semiringInst_2816_ = lean_ctor_get(v_s_2812_, 3);
v_charInst_x3f_2817_ = lean_ctor_get(v_s_2812_, 4);
v_symbolicChar_2818_ = lean_ctor_get_uint8(v_s_2812_, sizeof(void*)*10);
v_addFn_x3f_2819_ = lean_ctor_get(v_s_2812_, 5);
v_powFn_x3f_2820_ = lean_ctor_get(v_s_2812_, 7);
v_natCastFn_x3f_2821_ = lean_ctor_get(v_s_2812_, 8);
v_natSMulFn_x3f_2822_ = lean_ctor_get(v_s_2812_, 9);
v_isSharedCheck_2830_ = !lean_is_exclusive(v_s_2812_);
if (v_isSharedCheck_2830_ == 0)
{
lean_object* v_unused_2831_; 
v_unused_2831_ = lean_ctor_get(v_s_2812_, 6);
lean_dec(v_unused_2831_);
v___x_2824_ = v_s_2812_;
v_isShared_2825_ = v_isSharedCheck_2830_;
goto v_resetjp_2823_;
}
else
{
lean_inc(v_natSMulFn_x3f_2822_);
lean_inc(v_natCastFn_x3f_2821_);
lean_inc(v_powFn_x3f_2820_);
lean_inc(v_addFn_x3f_2819_);
lean_inc(v_charInst_x3f_2817_);
lean_inc(v_semiringInst_2816_);
lean_inc(v_u_2815_);
lean_inc(v_type_2814_);
lean_inc(v_id_2813_);
lean_dec(v_s_2812_);
v___x_2824_ = lean_box(0);
v_isShared_2825_ = v_isSharedCheck_2830_;
goto v_resetjp_2823_;
}
v_resetjp_2823_:
{
lean_object* v___x_2826_; lean_object* v___x_2828_; 
v___x_2826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2826_, 0, v_mulFn_2811_);
if (v_isShared_2825_ == 0)
{
lean_ctor_set(v___x_2824_, 6, v___x_2826_);
v___x_2828_ = v___x_2824_;
goto v_reusejp_2827_;
}
else
{
lean_object* v_reuseFailAlloc_2829_; 
v_reuseFailAlloc_2829_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2829_, 0, v_id_2813_);
lean_ctor_set(v_reuseFailAlloc_2829_, 1, v_type_2814_);
lean_ctor_set(v_reuseFailAlloc_2829_, 2, v_u_2815_);
lean_ctor_set(v_reuseFailAlloc_2829_, 3, v_semiringInst_2816_);
lean_ctor_set(v_reuseFailAlloc_2829_, 4, v_charInst_x3f_2817_);
lean_ctor_set(v_reuseFailAlloc_2829_, 5, v_addFn_x3f_2819_);
lean_ctor_set(v_reuseFailAlloc_2829_, 6, v___x_2826_);
lean_ctor_set(v_reuseFailAlloc_2829_, 7, v_powFn_x3f_2820_);
lean_ctor_set(v_reuseFailAlloc_2829_, 8, v_natCastFn_x3f_2821_);
lean_ctor_set(v_reuseFailAlloc_2829_, 9, v_natSMulFn_x3f_2822_);
lean_ctor_set_uint8(v_reuseFailAlloc_2829_, sizeof(void*)*10, v_symbolicChar_2818_);
v___x_2828_ = v_reuseFailAlloc_2829_;
goto v_reusejp_2827_;
}
v_reusejp_2827_:
{
return v___x_2828_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__2(lean_object* v_toPure_2832_, lean_object* v_modifySemiring_2833_, lean_object* v_toBind_2834_, lean_object* v_mulFn_2835_){
_start:
{
lean_object* v___f_2836_; lean_object* v___f_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; 
lean_inc_ref(v_mulFn_2835_);
v___f_2836_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2836_, 0, v_mulFn_2835_);
v___f_2837_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2837_, 0, v_toPure_2832_);
lean_closure_set(v___f_2837_, 1, v_mulFn_2835_);
v___x_2838_ = lean_apply_1(v_modifySemiring_2833_, v___f_2836_);
v___x_2839_ = lean_apply_4(v_toBind_2834_, lean_box(0), lean_box(0), v___x_2838_, v___f_2837_);
return v___x_2839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__1(lean_object* v_toPure_2840_, lean_object* v_inst_2841_, lean_object* v_inst_2842_, lean_object* v_inst_2843_, lean_object* v_inst_2844_, lean_object* v_toBind_2845_, lean_object* v___f_2846_, lean_object* v_sr_2847_){
_start:
{
lean_object* v_mulFn_x3f_2848_; 
v_mulFn_x3f_2848_ = lean_ctor_get(v_sr_2847_, 6);
if (lean_obj_tag(v_mulFn_x3f_2848_) == 1)
{
lean_object* v_val_2849_; lean_object* v___x_2850_; 
lean_inc_ref(v_mulFn_x3f_2848_);
lean_dec_ref(v_sr_2847_);
lean_dec(v___f_2846_);
lean_dec(v_toBind_2845_);
lean_dec_ref(v_inst_2844_);
lean_dec_ref(v_inst_2843_);
lean_dec_ref(v_inst_2842_);
lean_dec(v_inst_2841_);
v_val_2849_ = lean_ctor_get(v_mulFn_x3f_2848_, 0);
lean_inc(v_val_2849_);
lean_dec_ref_known(v_mulFn_x3f_2848_, 1);
v___x_2850_ = lean_apply_2(v_toPure_2840_, lean_box(0), v_val_2849_);
return v___x_2850_;
}
else
{
lean_object* v_type_2851_; lean_object* v_u_2852_; lean_object* v_semiringInst_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v_expectedInst_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; 
lean_dec(v_toPure_2840_);
v_type_2851_ = lean_ctor_get(v_sr_2847_, 1);
lean_inc_ref_n(v_type_2851_, 3);
v_u_2852_ = lean_ctor_get(v_sr_2847_, 2);
lean_inc_n(v_u_2852_, 2);
v_semiringInst_2853_ = lean_ctor_get(v_sr_2847_, 3);
lean_inc_ref(v_semiringInst_2853_);
lean_dec_ref(v_sr_2847_);
v___x_2854_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1));
v___x_2855_ = lean_box(0);
v___x_2856_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2856_, 0, v_u_2852_);
lean_ctor_set(v___x_2856_, 1, v___x_2855_);
lean_inc_ref(v___x_2856_);
v___x_2857_ = l_Lean_mkConst(v___x_2854_, v___x_2856_);
v___x_2858_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3));
v___x_2859_ = l_Lean_mkConst(v___x_2858_, v___x_2856_);
v___x_2860_ = l_Lean_mkAppB(v___x_2859_, v_type_2851_, v_semiringInst_2853_);
v_expectedInst_2861_ = l_Lean_mkAppB(v___x_2857_, v_type_2851_, v___x_2860_);
v___x_2862_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5));
v___x_2863_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7));
v___x_2864_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2841_, v_inst_2842_, v_inst_2843_, v_inst_2844_, v_type_2851_, v_u_2852_, v___x_2862_, v___x_2863_, v_expectedInst_2861_);
v___x_2865_ = lean_apply_4(v_toBind_2845_, lean_box(0), lean_box(0), v___x_2864_, v___f_2846_);
return v___x_2865_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg(lean_object* v_inst_2866_, lean_object* v_inst_2867_, lean_object* v_inst_2868_, lean_object* v_inst_2869_, lean_object* v_inst_2870_){
_start:
{
lean_object* v_toApplicative_2871_; lean_object* v_toBind_2872_; lean_object* v_getSemiring_2873_; lean_object* v_modifySemiring_2874_; lean_object* v_toPure_2875_; lean_object* v___f_2876_; lean_object* v___f_2877_; lean_object* v___x_2878_; 
v_toApplicative_2871_ = lean_ctor_get(v_inst_2868_, 0);
v_toBind_2872_ = lean_ctor_get(v_inst_2868_, 1);
lean_inc_n(v_toBind_2872_, 3);
v_getSemiring_2873_ = lean_ctor_get(v_inst_2870_, 0);
lean_inc(v_getSemiring_2873_);
v_modifySemiring_2874_ = lean_ctor_get(v_inst_2870_, 1);
lean_inc(v_modifySemiring_2874_);
lean_dec_ref(v_inst_2870_);
v_toPure_2875_ = lean_ctor_get(v_toApplicative_2871_, 1);
lean_inc_n(v_toPure_2875_, 2);
v___f_2876_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2876_, 0, v_toPure_2875_);
lean_closure_set(v___f_2876_, 1, v_modifySemiring_2874_);
lean_closure_set(v___f_2876_, 2, v_toBind_2872_);
v___f_2877_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2877_, 0, v_toPure_2875_);
lean_closure_set(v___f_2877_, 1, v_inst_2866_);
lean_closure_set(v___f_2877_, 2, v_inst_2867_);
lean_closure_set(v___f_2877_, 3, v_inst_2868_);
lean_closure_set(v___f_2877_, 4, v_inst_2869_);
lean_closure_set(v___f_2877_, 5, v_toBind_2872_);
lean_closure_set(v___f_2877_, 6, v___f_2876_);
v___x_2878_ = lean_apply_4(v_toBind_2872_, lean_box(0), lean_box(0), v_getSemiring_2873_, v___f_2877_);
return v___x_2878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27(lean_object* v_m_2879_, lean_object* v_inst_2880_, lean_object* v_inst_2881_, lean_object* v_inst_2882_, lean_object* v_inst_2883_, lean_object* v_inst_2884_){
_start:
{
lean_object* v___x_2885_; 
v___x_2885_ = l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg(v_inst_2880_, v_inst_2881_, v_inst_2882_, v_inst_2883_, v_inst_2884_);
return v___x_2885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__0(lean_object* v_powFn_2886_, lean_object* v_s_2887_){
_start:
{
lean_object* v_id_2888_; lean_object* v_type_2889_; lean_object* v_u_2890_; lean_object* v_semiringInst_2891_; lean_object* v_charInst_x3f_2892_; uint8_t v_symbolicChar_2893_; lean_object* v_addFn_x3f_2894_; lean_object* v_mulFn_x3f_2895_; lean_object* v_natCastFn_x3f_2896_; lean_object* v_natSMulFn_x3f_2897_; lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2905_; 
v_id_2888_ = lean_ctor_get(v_s_2887_, 0);
v_type_2889_ = lean_ctor_get(v_s_2887_, 1);
v_u_2890_ = lean_ctor_get(v_s_2887_, 2);
v_semiringInst_2891_ = lean_ctor_get(v_s_2887_, 3);
v_charInst_x3f_2892_ = lean_ctor_get(v_s_2887_, 4);
v_symbolicChar_2893_ = lean_ctor_get_uint8(v_s_2887_, sizeof(void*)*10);
v_addFn_x3f_2894_ = lean_ctor_get(v_s_2887_, 5);
v_mulFn_x3f_2895_ = lean_ctor_get(v_s_2887_, 6);
v_natCastFn_x3f_2896_ = lean_ctor_get(v_s_2887_, 8);
v_natSMulFn_x3f_2897_ = lean_ctor_get(v_s_2887_, 9);
v_isSharedCheck_2905_ = !lean_is_exclusive(v_s_2887_);
if (v_isSharedCheck_2905_ == 0)
{
lean_object* v_unused_2906_; 
v_unused_2906_ = lean_ctor_get(v_s_2887_, 7);
lean_dec(v_unused_2906_);
v___x_2899_ = v_s_2887_;
v_isShared_2900_ = v_isSharedCheck_2905_;
goto v_resetjp_2898_;
}
else
{
lean_inc(v_natSMulFn_x3f_2897_);
lean_inc(v_natCastFn_x3f_2896_);
lean_inc(v_mulFn_x3f_2895_);
lean_inc(v_addFn_x3f_2894_);
lean_inc(v_charInst_x3f_2892_);
lean_inc(v_semiringInst_2891_);
lean_inc(v_u_2890_);
lean_inc(v_type_2889_);
lean_inc(v_id_2888_);
lean_dec(v_s_2887_);
v___x_2899_ = lean_box(0);
v_isShared_2900_ = v_isSharedCheck_2905_;
goto v_resetjp_2898_;
}
v_resetjp_2898_:
{
lean_object* v___x_2901_; lean_object* v___x_2903_; 
v___x_2901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2901_, 0, v_powFn_2886_);
if (v_isShared_2900_ == 0)
{
lean_ctor_set(v___x_2899_, 7, v___x_2901_);
v___x_2903_ = v___x_2899_;
goto v_reusejp_2902_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v_id_2888_);
lean_ctor_set(v_reuseFailAlloc_2904_, 1, v_type_2889_);
lean_ctor_set(v_reuseFailAlloc_2904_, 2, v_u_2890_);
lean_ctor_set(v_reuseFailAlloc_2904_, 3, v_semiringInst_2891_);
lean_ctor_set(v_reuseFailAlloc_2904_, 4, v_charInst_x3f_2892_);
lean_ctor_set(v_reuseFailAlloc_2904_, 5, v_addFn_x3f_2894_);
lean_ctor_set(v_reuseFailAlloc_2904_, 6, v_mulFn_x3f_2895_);
lean_ctor_set(v_reuseFailAlloc_2904_, 7, v___x_2901_);
lean_ctor_set(v_reuseFailAlloc_2904_, 8, v_natCastFn_x3f_2896_);
lean_ctor_set(v_reuseFailAlloc_2904_, 9, v_natSMulFn_x3f_2897_);
lean_ctor_set_uint8(v_reuseFailAlloc_2904_, sizeof(void*)*10, v_symbolicChar_2893_);
v___x_2903_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2902_;
}
v_reusejp_2902_:
{
return v___x_2903_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__2(lean_object* v_toPure_2907_, lean_object* v_modifySemiring_2908_, lean_object* v_toBind_2909_, lean_object* v_powFn_2910_){
_start:
{
lean_object* v___f_2911_; lean_object* v___f_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; 
lean_inc_ref(v_powFn_2910_);
v___f_2911_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2911_, 0, v_powFn_2910_);
v___f_2912_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2912_, 0, v_toPure_2907_);
lean_closure_set(v___f_2912_, 1, v_powFn_2910_);
v___x_2913_ = lean_apply_1(v_modifySemiring_2908_, v___f_2911_);
v___x_2914_ = lean_apply_4(v_toBind_2909_, lean_box(0), lean_box(0), v___x_2913_, v___f_2912_);
return v___x_2914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__1(lean_object* v_toPure_2915_, lean_object* v_inst_2916_, lean_object* v_inst_2917_, lean_object* v_inst_2918_, lean_object* v_inst_2919_, lean_object* v_toBind_2920_, lean_object* v___f_2921_, lean_object* v_sr_2922_){
_start:
{
lean_object* v_powFn_x3f_2923_; 
v_powFn_x3f_2923_ = lean_ctor_get(v_sr_2922_, 7);
if (lean_obj_tag(v_powFn_x3f_2923_) == 1)
{
lean_object* v_val_2924_; lean_object* v___x_2925_; 
lean_inc_ref(v_powFn_x3f_2923_);
lean_dec_ref(v_sr_2922_);
lean_dec(v___f_2921_);
lean_dec(v_toBind_2920_);
lean_dec_ref(v_inst_2919_);
lean_dec_ref(v_inst_2918_);
lean_dec_ref(v_inst_2917_);
lean_dec(v_inst_2916_);
v_val_2924_ = lean_ctor_get(v_powFn_x3f_2923_, 0);
lean_inc(v_val_2924_);
lean_dec_ref_known(v_powFn_x3f_2923_, 1);
v___x_2925_ = lean_apply_2(v_toPure_2915_, lean_box(0), v_val_2924_);
return v___x_2925_;
}
else
{
lean_object* v_type_2926_; lean_object* v_u_2927_; lean_object* v_semiringInst_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; 
lean_dec(v_toPure_2915_);
v_type_2926_ = lean_ctor_get(v_sr_2922_, 1);
lean_inc_ref(v_type_2926_);
v_u_2927_ = lean_ctor_get(v_sr_2922_, 2);
lean_inc(v_u_2927_);
v_semiringInst_2928_ = lean_ctor_get(v_sr_2922_, 3);
lean_inc_ref(v_semiringInst_2928_);
lean_dec_ref(v_sr_2922_);
v___x_2929_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_2916_, v_inst_2917_, v_inst_2918_, v_inst_2919_, v_u_2927_, v_type_2926_, v_semiringInst_2928_);
v___x_2930_ = lean_apply_4(v_toBind_2920_, lean_box(0), lean_box(0), v___x_2929_, v___f_2921_);
return v___x_2930_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg(lean_object* v_inst_2931_, lean_object* v_inst_2932_, lean_object* v_inst_2933_, lean_object* v_inst_2934_, lean_object* v_inst_2935_){
_start:
{
lean_object* v_toApplicative_2936_; lean_object* v_toBind_2937_; lean_object* v_getSemiring_2938_; lean_object* v_modifySemiring_2939_; lean_object* v_toPure_2940_; lean_object* v___f_2941_; lean_object* v___f_2942_; lean_object* v___x_2943_; 
v_toApplicative_2936_ = lean_ctor_get(v_inst_2933_, 0);
v_toBind_2937_ = lean_ctor_get(v_inst_2933_, 1);
lean_inc_n(v_toBind_2937_, 3);
v_getSemiring_2938_ = lean_ctor_get(v_inst_2935_, 0);
lean_inc(v_getSemiring_2938_);
v_modifySemiring_2939_ = lean_ctor_get(v_inst_2935_, 1);
lean_inc(v_modifySemiring_2939_);
lean_dec_ref(v_inst_2935_);
v_toPure_2940_ = lean_ctor_get(v_toApplicative_2936_, 1);
lean_inc_n(v_toPure_2940_, 2);
v___f_2941_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2941_, 0, v_toPure_2940_);
lean_closure_set(v___f_2941_, 1, v_modifySemiring_2939_);
lean_closure_set(v___f_2941_, 2, v_toBind_2937_);
v___f_2942_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2942_, 0, v_toPure_2940_);
lean_closure_set(v___f_2942_, 1, v_inst_2931_);
lean_closure_set(v___f_2942_, 2, v_inst_2932_);
lean_closure_set(v___f_2942_, 3, v_inst_2933_);
lean_closure_set(v___f_2942_, 4, v_inst_2934_);
lean_closure_set(v___f_2942_, 5, v_toBind_2937_);
lean_closure_set(v___f_2942_, 6, v___f_2941_);
v___x_2943_ = lean_apply_4(v_toBind_2937_, lean_box(0), lean_box(0), v_getSemiring_2938_, v___f_2942_);
return v___x_2943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27(lean_object* v_m_2944_, lean_object* v_inst_2945_, lean_object* v_inst_2946_, lean_object* v_inst_2947_, lean_object* v_inst_2948_, lean_object* v_inst_2949_){
_start:
{
lean_object* v___x_2950_; 
v___x_2950_ = l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg(v_inst_2945_, v_inst_2946_, v_inst_2947_, v_inst_2948_, v_inst_2949_);
return v___x_2950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__0(lean_object* v_natCastFn_2951_, lean_object* v_s_2952_){
_start:
{
lean_object* v_id_2953_; lean_object* v_type_2954_; lean_object* v_u_2955_; lean_object* v_semiringInst_2956_; lean_object* v_charInst_x3f_2957_; uint8_t v_symbolicChar_2958_; lean_object* v_addFn_x3f_2959_; lean_object* v_mulFn_x3f_2960_; lean_object* v_powFn_x3f_2961_; lean_object* v_natSMulFn_x3f_2962_; lean_object* v___x_2964_; uint8_t v_isShared_2965_; uint8_t v_isSharedCheck_2970_; 
v_id_2953_ = lean_ctor_get(v_s_2952_, 0);
v_type_2954_ = lean_ctor_get(v_s_2952_, 1);
v_u_2955_ = lean_ctor_get(v_s_2952_, 2);
v_semiringInst_2956_ = lean_ctor_get(v_s_2952_, 3);
v_charInst_x3f_2957_ = lean_ctor_get(v_s_2952_, 4);
v_symbolicChar_2958_ = lean_ctor_get_uint8(v_s_2952_, sizeof(void*)*10);
v_addFn_x3f_2959_ = lean_ctor_get(v_s_2952_, 5);
v_mulFn_x3f_2960_ = lean_ctor_get(v_s_2952_, 6);
v_powFn_x3f_2961_ = lean_ctor_get(v_s_2952_, 7);
v_natSMulFn_x3f_2962_ = lean_ctor_get(v_s_2952_, 9);
v_isSharedCheck_2970_ = !lean_is_exclusive(v_s_2952_);
if (v_isSharedCheck_2970_ == 0)
{
lean_object* v_unused_2971_; 
v_unused_2971_ = lean_ctor_get(v_s_2952_, 8);
lean_dec(v_unused_2971_);
v___x_2964_ = v_s_2952_;
v_isShared_2965_ = v_isSharedCheck_2970_;
goto v_resetjp_2963_;
}
else
{
lean_inc(v_natSMulFn_x3f_2962_);
lean_inc(v_powFn_x3f_2961_);
lean_inc(v_mulFn_x3f_2960_);
lean_inc(v_addFn_x3f_2959_);
lean_inc(v_charInst_x3f_2957_);
lean_inc(v_semiringInst_2956_);
lean_inc(v_u_2955_);
lean_inc(v_type_2954_);
lean_inc(v_id_2953_);
lean_dec(v_s_2952_);
v___x_2964_ = lean_box(0);
v_isShared_2965_ = v_isSharedCheck_2970_;
goto v_resetjp_2963_;
}
v_resetjp_2963_:
{
lean_object* v___x_2966_; lean_object* v___x_2968_; 
v___x_2966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2966_, 0, v_natCastFn_2951_);
if (v_isShared_2965_ == 0)
{
lean_ctor_set(v___x_2964_, 8, v___x_2966_);
v___x_2968_ = v___x_2964_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2969_; 
v_reuseFailAlloc_2969_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2969_, 0, v_id_2953_);
lean_ctor_set(v_reuseFailAlloc_2969_, 1, v_type_2954_);
lean_ctor_set(v_reuseFailAlloc_2969_, 2, v_u_2955_);
lean_ctor_set(v_reuseFailAlloc_2969_, 3, v_semiringInst_2956_);
lean_ctor_set(v_reuseFailAlloc_2969_, 4, v_charInst_x3f_2957_);
lean_ctor_set(v_reuseFailAlloc_2969_, 5, v_addFn_x3f_2959_);
lean_ctor_set(v_reuseFailAlloc_2969_, 6, v_mulFn_x3f_2960_);
lean_ctor_set(v_reuseFailAlloc_2969_, 7, v_powFn_x3f_2961_);
lean_ctor_set(v_reuseFailAlloc_2969_, 8, v___x_2966_);
lean_ctor_set(v_reuseFailAlloc_2969_, 9, v_natSMulFn_x3f_2962_);
lean_ctor_set_uint8(v_reuseFailAlloc_2969_, sizeof(void*)*10, v_symbolicChar_2958_);
v___x_2968_ = v_reuseFailAlloc_2969_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
return v___x_2968_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__2(lean_object* v_toPure_2972_, lean_object* v_modifySemiring_2973_, lean_object* v_toBind_2974_, lean_object* v_natCastFn_2975_){
_start:
{
lean_object* v___f_2976_; lean_object* v___f_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; 
lean_inc_ref(v_natCastFn_2975_);
v___f_2976_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2976_, 0, v_natCastFn_2975_);
v___f_2977_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2977_, 0, v_toPure_2972_);
lean_closure_set(v___f_2977_, 1, v_natCastFn_2975_);
v___x_2978_ = lean_apply_1(v_modifySemiring_2973_, v___f_2976_);
v___x_2979_ = lean_apply_4(v_toBind_2974_, lean_box(0), lean_box(0), v___x_2978_, v___f_2977_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__1(lean_object* v_toPure_2980_, lean_object* v_inst_2981_, lean_object* v_inst_2982_, lean_object* v_inst_2983_, lean_object* v_toBind_2984_, lean_object* v___f_2985_, lean_object* v_sr_2986_){
_start:
{
lean_object* v_natCastFn_x3f_2987_; 
v_natCastFn_x3f_2987_ = lean_ctor_get(v_sr_2986_, 8);
if (lean_obj_tag(v_natCastFn_x3f_2987_) == 1)
{
lean_object* v_val_2988_; lean_object* v___x_2989_; 
lean_inc_ref(v_natCastFn_x3f_2987_);
lean_dec_ref(v_sr_2986_);
lean_dec(v___f_2985_);
lean_dec(v_toBind_2984_);
lean_dec_ref(v_inst_2983_);
lean_dec_ref(v_inst_2982_);
lean_dec(v_inst_2981_);
v_val_2988_ = lean_ctor_get(v_natCastFn_x3f_2987_, 0);
lean_inc(v_val_2988_);
lean_dec_ref_known(v_natCastFn_x3f_2987_, 1);
v___x_2989_ = lean_apply_2(v_toPure_2980_, lean_box(0), v_val_2988_);
return v___x_2989_;
}
else
{
lean_object* v_type_2990_; lean_object* v_u_2991_; lean_object* v_semiringInst_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; 
lean_dec(v_toPure_2980_);
v_type_2990_ = lean_ctor_get(v_sr_2986_, 1);
lean_inc_ref(v_type_2990_);
v_u_2991_ = lean_ctor_get(v_sr_2986_, 2);
lean_inc(v_u_2991_);
v_semiringInst_2992_ = lean_ctor_get(v_sr_2986_, 3);
lean_inc_ref(v_semiringInst_2992_);
lean_dec_ref(v_sr_2986_);
v___x_2993_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_2981_, v_inst_2982_, v_inst_2983_, v_u_2991_, v_type_2990_, v_semiringInst_2992_);
v___x_2994_ = lean_apply_4(v_toBind_2984_, lean_box(0), lean_box(0), v___x_2993_, v___f_2985_);
return v___x_2994_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg(lean_object* v_inst_2995_, lean_object* v_inst_2996_, lean_object* v_inst_2997_, lean_object* v_inst_2998_){
_start:
{
lean_object* v_toApplicative_2999_; lean_object* v_toBind_3000_; lean_object* v_getSemiring_3001_; lean_object* v_modifySemiring_3002_; lean_object* v_toPure_3003_; lean_object* v___f_3004_; lean_object* v___f_3005_; lean_object* v___x_3006_; 
v_toApplicative_2999_ = lean_ctor_get(v_inst_2996_, 0);
v_toBind_3000_ = lean_ctor_get(v_inst_2996_, 1);
lean_inc_n(v_toBind_3000_, 3);
v_getSemiring_3001_ = lean_ctor_get(v_inst_2998_, 0);
lean_inc(v_getSemiring_3001_);
v_modifySemiring_3002_ = lean_ctor_get(v_inst_2998_, 1);
lean_inc(v_modifySemiring_3002_);
lean_dec_ref(v_inst_2998_);
v_toPure_3003_ = lean_ctor_get(v_toApplicative_2999_, 1);
lean_inc_n(v_toPure_3003_, 2);
v___f_3004_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3004_, 0, v_toPure_3003_);
lean_closure_set(v___f_3004_, 1, v_modifySemiring_3002_);
lean_closure_set(v___f_3004_, 2, v_toBind_3000_);
v___f_3005_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3005_, 0, v_toPure_3003_);
lean_closure_set(v___f_3005_, 1, v_inst_2995_);
lean_closure_set(v___f_3005_, 2, v_inst_2996_);
lean_closure_set(v___f_3005_, 3, v_inst_2997_);
lean_closure_set(v___f_3005_, 4, v_toBind_3000_);
lean_closure_set(v___f_3005_, 5, v___f_3004_);
v___x_3006_ = lean_apply_4(v_toBind_3000_, lean_box(0), lean_box(0), v_getSemiring_3001_, v___f_3005_);
return v___x_3006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27(lean_object* v_m_3007_, lean_object* v_inst_3008_, lean_object* v_inst_3009_, lean_object* v_inst_3010_, lean_object* v_inst_3011_){
_start:
{
lean_object* v___x_3012_; 
v___x_3012_ = l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg(v_inst_3008_, v_inst_3009_, v_inst_3010_, v_inst_3011_);
return v___x_3012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__0(lean_object* v_toQFn_3013_, lean_object* v_s_3014_){
_start:
{
lean_object* v_toSemiring_3015_; lean_object* v_ringId_3016_; lean_object* v_commSemiringInst_3017_; lean_object* v_addRightCancelInst_x3f_3018_; lean_object* v___x_3020_; uint8_t v_isShared_3021_; uint8_t v_isSharedCheck_3026_; 
v_toSemiring_3015_ = lean_ctor_get(v_s_3014_, 0);
v_ringId_3016_ = lean_ctor_get(v_s_3014_, 1);
v_commSemiringInst_3017_ = lean_ctor_get(v_s_3014_, 2);
v_addRightCancelInst_x3f_3018_ = lean_ctor_get(v_s_3014_, 3);
v_isSharedCheck_3026_ = !lean_is_exclusive(v_s_3014_);
if (v_isSharedCheck_3026_ == 0)
{
lean_object* v_unused_3027_; 
v_unused_3027_ = lean_ctor_get(v_s_3014_, 4);
lean_dec(v_unused_3027_);
v___x_3020_ = v_s_3014_;
v_isShared_3021_ = v_isSharedCheck_3026_;
goto v_resetjp_3019_;
}
else
{
lean_inc(v_addRightCancelInst_x3f_3018_);
lean_inc(v_commSemiringInst_3017_);
lean_inc(v_ringId_3016_);
lean_inc(v_toSemiring_3015_);
lean_dec(v_s_3014_);
v___x_3020_ = lean_box(0);
v_isShared_3021_ = v_isSharedCheck_3026_;
goto v_resetjp_3019_;
}
v_resetjp_3019_:
{
lean_object* v___x_3022_; lean_object* v___x_3024_; 
v___x_3022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3022_, 0, v_toQFn_3013_);
if (v_isShared_3021_ == 0)
{
lean_ctor_set(v___x_3020_, 4, v___x_3022_);
v___x_3024_ = v___x_3020_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v_toSemiring_3015_);
lean_ctor_set(v_reuseFailAlloc_3025_, 1, v_ringId_3016_);
lean_ctor_set(v_reuseFailAlloc_3025_, 2, v_commSemiringInst_3017_);
lean_ctor_set(v_reuseFailAlloc_3025_, 3, v_addRightCancelInst_x3f_3018_);
lean_ctor_set(v_reuseFailAlloc_3025_, 4, v___x_3022_);
v___x_3024_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
return v___x_3024_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__1(lean_object* v_toPure_3028_, lean_object* v_toQFn_3029_, lean_object* v_____r_3030_){
_start:
{
lean_object* v___x_3031_; 
v___x_3031_ = lean_apply_2(v_toPure_3028_, lean_box(0), v_toQFn_3029_);
return v___x_3031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__2(lean_object* v_toPure_3032_, lean_object* v_modifyCommSemiring_3033_, lean_object* v_toBind_3034_, lean_object* v_toQFn_3035_){
_start:
{
lean_object* v___f_3036_; lean_object* v___f_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; 
lean_inc_ref(v_toQFn_3035_);
v___f_3036_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3036_, 0, v_toQFn_3035_);
v___f_3037_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3037_, 0, v_toPure_3032_);
lean_closure_set(v___f_3037_, 1, v_toQFn_3035_);
v___x_3038_ = lean_apply_1(v_modifyCommSemiring_3033_, v___f_3036_);
v___x_3039_ = lean_apply_4(v_toBind_3034_, lean_box(0), lean_box(0), v___x_3038_, v___f_3037_);
return v___x_3039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3(lean_object* v_toPure_3048_, lean_object* v_inst_3049_, lean_object* v_toBind_3050_, lean_object* v___f_3051_, lean_object* v_s_3052_){
_start:
{
lean_object* v_toQFn_x3f_3053_; 
v_toQFn_x3f_3053_ = lean_ctor_get(v_s_3052_, 4);
if (lean_obj_tag(v_toQFn_x3f_3053_) == 1)
{
lean_object* v_val_3054_; lean_object* v___x_3055_; 
lean_inc_ref(v_toQFn_x3f_3053_);
lean_dec_ref(v_s_3052_);
lean_dec(v___f_3051_);
lean_dec(v_toBind_3050_);
lean_dec_ref(v_inst_3049_);
v_val_3054_ = lean_ctor_get(v_toQFn_x3f_3053_, 0);
lean_inc(v_val_3054_);
lean_dec_ref_known(v_toQFn_x3f_3053_, 1);
v___x_3055_ = lean_apply_2(v_toPure_3048_, lean_box(0), v_val_3054_);
return v___x_3055_;
}
else
{
lean_object* v_toSemiring_3056_; lean_object* v_canonExpr_3057_; lean_object* v___x_3059_; uint8_t v_isShared_3060_; uint8_t v_isSharedCheck_3073_; 
lean_dec(v_toPure_3048_);
v_toSemiring_3056_ = lean_ctor_get(v_s_3052_, 0);
lean_inc_ref(v_toSemiring_3056_);
lean_dec_ref(v_s_3052_);
v_canonExpr_3057_ = lean_ctor_get(v_inst_3049_, 0);
v_isSharedCheck_3073_ = !lean_is_exclusive(v_inst_3049_);
if (v_isSharedCheck_3073_ == 0)
{
lean_object* v_unused_3074_; 
v_unused_3074_ = lean_ctor_get(v_inst_3049_, 1);
lean_dec(v_unused_3074_);
v___x_3059_ = v_inst_3049_;
v_isShared_3060_ = v_isSharedCheck_3073_;
goto v_resetjp_3058_;
}
else
{
lean_inc(v_canonExpr_3057_);
lean_dec(v_inst_3049_);
v___x_3059_ = lean_box(0);
v_isShared_3060_ = v_isSharedCheck_3073_;
goto v_resetjp_3058_;
}
v_resetjp_3058_:
{
lean_object* v_type_3061_; lean_object* v_u_3062_; lean_object* v_semiringInst_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3067_; 
v_type_3061_ = lean_ctor_get(v_toSemiring_3056_, 1);
lean_inc_ref(v_type_3061_);
v_u_3062_ = lean_ctor_get(v_toSemiring_3056_, 2);
lean_inc(v_u_3062_);
v_semiringInst_3063_ = lean_ctor_get(v_toSemiring_3056_, 3);
lean_inc_ref(v_semiringInst_3063_);
lean_dec_ref(v_toSemiring_3056_);
v___x_3064_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2));
v___x_3065_ = lean_box(0);
if (v_isShared_3060_ == 0)
{
lean_ctor_set_tag(v___x_3059_, 1);
lean_ctor_set(v___x_3059_, 1, v___x_3065_);
lean_ctor_set(v___x_3059_, 0, v_u_3062_);
v___x_3067_ = v___x_3059_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v_u_3062_);
lean_ctor_set(v_reuseFailAlloc_3072_, 1, v___x_3065_);
v___x_3067_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; 
v___x_3068_ = l_Lean_mkConst(v___x_3064_, v___x_3067_);
v___x_3069_ = l_Lean_mkAppB(v___x_3068_, v_type_3061_, v_semiringInst_3063_);
v___x_3070_ = lean_apply_1(v_canonExpr_3057_, v___x_3069_);
v___x_3071_ = lean_apply_4(v_toBind_3050_, lean_box(0), lean_box(0), v___x_3070_, v___f_3051_);
return v___x_3071_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg(lean_object* v_inst_3075_, lean_object* v_inst_3076_, lean_object* v_inst_3077_){
_start:
{
lean_object* v_toApplicative_3078_; lean_object* v_toBind_3079_; lean_object* v_getCommSemiring_3080_; lean_object* v_modifyCommSemiring_3081_; lean_object* v_toPure_3082_; lean_object* v___f_3083_; lean_object* v___f_3084_; lean_object* v___x_3085_; 
v_toApplicative_3078_ = lean_ctor_get(v_inst_3075_, 0);
lean_inc_ref(v_toApplicative_3078_);
v_toBind_3079_ = lean_ctor_get(v_inst_3075_, 1);
lean_inc_n(v_toBind_3079_, 3);
lean_dec_ref(v_inst_3075_);
v_getCommSemiring_3080_ = lean_ctor_get(v_inst_3077_, 0);
lean_inc(v_getCommSemiring_3080_);
v_modifyCommSemiring_3081_ = lean_ctor_get(v_inst_3077_, 1);
lean_inc(v_modifyCommSemiring_3081_);
lean_dec_ref(v_inst_3077_);
v_toPure_3082_ = lean_ctor_get(v_toApplicative_3078_, 1);
lean_inc_n(v_toPure_3082_, 2);
lean_dec_ref(v_toApplicative_3078_);
v___f_3083_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3083_, 0, v_toPure_3082_);
lean_closure_set(v___f_3083_, 1, v_modifyCommSemiring_3081_);
lean_closure_set(v___f_3083_, 2, v_toBind_3079_);
v___f_3084_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_3084_, 0, v_toPure_3082_);
lean_closure_set(v___f_3084_, 1, v_inst_3076_);
lean_closure_set(v___f_3084_, 2, v_toBind_3079_);
lean_closure_set(v___f_3084_, 3, v___f_3083_);
v___x_3085_ = lean_apply_4(v_toBind_3079_, lean_box(0), lean_box(0), v_getCommSemiring_3080_, v___f_3084_);
return v___x_3085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn(lean_object* v_m_3086_, lean_object* v_inst_3087_, lean_object* v_inst_3088_, lean_object* v_inst_3089_){
_start:
{
lean_object* v___x_3090_; 
v___x_3090_ = l_Lean_Meta_Sym_Arith_getToQFn___redArg(v_inst_3087_, v_inst_3088_, v_inst_3089_);
return v___x_3090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__0(lean_object* v_addRightCancelInst_x3f_3091_, lean_object* v_s_3092_){
_start:
{
lean_object* v_toSemiring_3093_; lean_object* v_ringId_3094_; lean_object* v_commSemiringInst_3095_; lean_object* v_toQFn_x3f_3096_; lean_object* v___x_3098_; uint8_t v_isShared_3099_; uint8_t v_isSharedCheck_3104_; 
v_toSemiring_3093_ = lean_ctor_get(v_s_3092_, 0);
v_ringId_3094_ = lean_ctor_get(v_s_3092_, 1);
v_commSemiringInst_3095_ = lean_ctor_get(v_s_3092_, 2);
v_toQFn_x3f_3096_ = lean_ctor_get(v_s_3092_, 4);
v_isSharedCheck_3104_ = !lean_is_exclusive(v_s_3092_);
if (v_isSharedCheck_3104_ == 0)
{
lean_object* v_unused_3105_; 
v_unused_3105_ = lean_ctor_get(v_s_3092_, 3);
lean_dec(v_unused_3105_);
v___x_3098_ = v_s_3092_;
v_isShared_3099_ = v_isSharedCheck_3104_;
goto v_resetjp_3097_;
}
else
{
lean_inc(v_toQFn_x3f_3096_);
lean_inc(v_commSemiringInst_3095_);
lean_inc(v_ringId_3094_);
lean_inc(v_toSemiring_3093_);
lean_dec(v_s_3092_);
v___x_3098_ = lean_box(0);
v_isShared_3099_ = v_isSharedCheck_3104_;
goto v_resetjp_3097_;
}
v_resetjp_3097_:
{
lean_object* v___x_3100_; lean_object* v___x_3102_; 
v___x_3100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3100_, 0, v_addRightCancelInst_x3f_3091_);
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 3, v___x_3100_);
v___x_3102_ = v___x_3098_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3103_; 
v_reuseFailAlloc_3103_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3103_, 0, v_toSemiring_3093_);
lean_ctor_set(v_reuseFailAlloc_3103_, 1, v_ringId_3094_);
lean_ctor_set(v_reuseFailAlloc_3103_, 2, v_commSemiringInst_3095_);
lean_ctor_set(v_reuseFailAlloc_3103_, 3, v___x_3100_);
lean_ctor_set(v_reuseFailAlloc_3103_, 4, v_toQFn_x3f_3096_);
v___x_3102_ = v_reuseFailAlloc_3103_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
return v___x_3102_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__1(lean_object* v_toPure_3106_, lean_object* v_addRightCancelInst_x3f_3107_, lean_object* v_____r_3108_){
_start:
{
lean_object* v___x_3109_; 
v___x_3109_ = lean_apply_2(v_toPure_3106_, lean_box(0), v_addRightCancelInst_x3f_3107_);
return v___x_3109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__2(lean_object* v_toPure_3110_, lean_object* v_modifyCommSemiring_3111_, lean_object* v_toBind_3112_, lean_object* v_addRightCancelInst_x3f_3113_){
_start:
{
lean_object* v___f_3114_; lean_object* v___f_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; 
lean_inc(v_addRightCancelInst_x3f_3113_);
v___f_3114_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3114_, 0, v_addRightCancelInst_x3f_3113_);
v___f_3115_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3115_, 0, v_toPure_3110_);
lean_closure_set(v___f_3115_, 1, v_addRightCancelInst_x3f_3113_);
v___x_3116_ = lean_apply_1(v_modifyCommSemiring_3111_, v___f_3114_);
v___x_3117_ = lean_apply_4(v_toBind_3112_, lean_box(0), lean_box(0), v___x_3116_, v___f_3115_);
return v___x_3117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__3(lean_object* v___f_3118_, lean_object* v_addRightCancelInst_x3f_3119_){
_start:
{
lean_object* v___x_3120_; 
v___x_3120_ = lean_apply_1(v___f_3118_, v_addRightCancelInst_x3f_3119_);
return v___x_3120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5(lean_object* v___x_3126_, lean_object* v_type_3127_, lean_object* v_synthInstance_x3f_3128_, lean_object* v_toBind_3129_, lean_object* v___f_3130_, lean_object* v_toPure_3131_, lean_object* v___f_3132_, lean_object* v_____x_3133_){
_start:
{
if (lean_obj_tag(v_____x_3133_) == 1)
{
lean_object* v_val_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; 
lean_dec(v___f_3132_);
lean_dec(v_toPure_3131_);
v_val_3134_ = lean_ctor_get(v_____x_3133_, 0);
lean_inc(v_val_3134_);
lean_dec_ref_known(v_____x_3133_, 1);
v___x_3135_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1));
v___x_3136_ = l_Lean_mkConst(v___x_3135_, v___x_3126_);
v___x_3137_ = l_Lean_mkAppB(v___x_3136_, v_type_3127_, v_val_3134_);
v___x_3138_ = lean_apply_1(v_synthInstance_x3f_3128_, v___x_3137_);
v___x_3139_ = lean_apply_4(v_toBind_3129_, lean_box(0), lean_box(0), v___x_3138_, v___f_3130_);
return v___x_3139_;
}
else
{
lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; 
lean_dec(v_____x_3133_);
lean_dec(v___f_3130_);
lean_dec(v_synthInstance_x3f_3128_);
lean_dec_ref(v_type_3127_);
lean_dec(v___x_3126_);
v___x_3140_ = lean_box(0);
v___x_3141_ = lean_apply_2(v_toPure_3131_, lean_box(0), v___x_3140_);
v___x_3142_ = lean_apply_4(v_toBind_3129_, lean_box(0), lean_box(0), v___x_3141_, v___f_3132_);
return v___x_3142_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4(lean_object* v_toPure_3146_, lean_object* v_inst_3147_, lean_object* v_toBind_3148_, lean_object* v___f_3149_, lean_object* v___f_3150_, lean_object* v_s_3151_){
_start:
{
lean_object* v_addRightCancelInst_x3f_3152_; 
v_addRightCancelInst_x3f_3152_ = lean_ctor_get(v_s_3151_, 3);
if (lean_obj_tag(v_addRightCancelInst_x3f_3152_) == 1)
{
lean_object* v_val_3153_; lean_object* v___x_3154_; 
lean_inc_ref(v_addRightCancelInst_x3f_3152_);
lean_dec_ref(v_s_3151_);
lean_dec(v___f_3150_);
lean_dec(v___f_3149_);
lean_dec(v_toBind_3148_);
lean_dec_ref(v_inst_3147_);
v_val_3153_ = lean_ctor_get(v_addRightCancelInst_x3f_3152_, 0);
lean_inc(v_val_3153_);
lean_dec_ref_known(v_addRightCancelInst_x3f_3152_, 1);
v___x_3154_ = lean_apply_2(v_toPure_3146_, lean_box(0), v_val_3153_);
return v___x_3154_;
}
else
{
lean_object* v_toSemiring_3155_; lean_object* v_synthInstance_x3f_3156_; lean_object* v___x_3158_; uint8_t v_isShared_3159_; uint8_t v_isSharedCheck_3172_; 
v_toSemiring_3155_ = lean_ctor_get(v_s_3151_, 0);
lean_inc_ref(v_toSemiring_3155_);
lean_dec_ref(v_s_3151_);
v_synthInstance_x3f_3156_ = lean_ctor_get(v_inst_3147_, 1);
v_isSharedCheck_3172_ = !lean_is_exclusive(v_inst_3147_);
if (v_isSharedCheck_3172_ == 0)
{
lean_object* v_unused_3173_; 
v_unused_3173_ = lean_ctor_get(v_inst_3147_, 0);
lean_dec(v_unused_3173_);
v___x_3158_ = v_inst_3147_;
v_isShared_3159_ = v_isSharedCheck_3172_;
goto v_resetjp_3157_;
}
else
{
lean_inc(v_synthInstance_x3f_3156_);
lean_dec(v_inst_3147_);
v___x_3158_ = lean_box(0);
v_isShared_3159_ = v_isSharedCheck_3172_;
goto v_resetjp_3157_;
}
v_resetjp_3157_:
{
lean_object* v_type_3160_; lean_object* v_u_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3165_; 
v_type_3160_ = lean_ctor_get(v_toSemiring_3155_, 1);
lean_inc_ref(v_type_3160_);
v_u_3161_ = lean_ctor_get(v_toSemiring_3155_, 2);
lean_inc(v_u_3161_);
lean_dec_ref(v_toSemiring_3155_);
v___x_3162_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__1));
v___x_3163_ = lean_box(0);
if (v_isShared_3159_ == 0)
{
lean_ctor_set_tag(v___x_3158_, 1);
lean_ctor_set(v___x_3158_, 1, v___x_3163_);
lean_ctor_set(v___x_3158_, 0, v_u_3161_);
v___x_3165_ = v___x_3158_;
goto v_reusejp_3164_;
}
else
{
lean_object* v_reuseFailAlloc_3171_; 
v_reuseFailAlloc_3171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3171_, 0, v_u_3161_);
lean_ctor_set(v_reuseFailAlloc_3171_, 1, v___x_3163_);
v___x_3165_ = v_reuseFailAlloc_3171_;
goto v_reusejp_3164_;
}
v_reusejp_3164_:
{
lean_object* v___f_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; 
lean_inc(v_toBind_3148_);
lean_inc(v_synthInstance_x3f_3156_);
lean_inc_ref(v_type_3160_);
lean_inc_ref(v___x_3165_);
v___f_3166_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5), 8, 7);
lean_closure_set(v___f_3166_, 0, v___x_3165_);
lean_closure_set(v___f_3166_, 1, v_type_3160_);
lean_closure_set(v___f_3166_, 2, v_synthInstance_x3f_3156_);
lean_closure_set(v___f_3166_, 3, v_toBind_3148_);
lean_closure_set(v___f_3166_, 4, v___f_3149_);
lean_closure_set(v___f_3166_, 5, v_toPure_3146_);
lean_closure_set(v___f_3166_, 6, v___f_3150_);
v___x_3167_ = l_Lean_mkConst(v___x_3162_, v___x_3165_);
v___x_3168_ = l_Lean_Expr_app___override(v___x_3167_, v_type_3160_);
v___x_3169_ = lean_apply_1(v_synthInstance_x3f_3156_, v___x_3168_);
v___x_3170_ = lean_apply_4(v_toBind_3148_, lean_box(0), lean_box(0), v___x_3169_, v___f_3166_);
return v___x_3170_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg(lean_object* v_inst_3174_, lean_object* v_inst_3175_, lean_object* v_inst_3176_){
_start:
{
lean_object* v_toApplicative_3177_; lean_object* v_toBind_3178_; lean_object* v_getCommSemiring_3179_; lean_object* v_modifyCommSemiring_3180_; lean_object* v_toPure_3181_; lean_object* v___f_3182_; lean_object* v___f_3183_; lean_object* v___f_3184_; lean_object* v___x_3185_; 
v_toApplicative_3177_ = lean_ctor_get(v_inst_3174_, 0);
lean_inc_ref(v_toApplicative_3177_);
v_toBind_3178_ = lean_ctor_get(v_inst_3174_, 1);
lean_inc_n(v_toBind_3178_, 3);
lean_dec_ref(v_inst_3174_);
v_getCommSemiring_3179_ = lean_ctor_get(v_inst_3176_, 0);
lean_inc(v_getCommSemiring_3179_);
v_modifyCommSemiring_3180_ = lean_ctor_get(v_inst_3176_, 1);
lean_inc(v_modifyCommSemiring_3180_);
lean_dec_ref(v_inst_3176_);
v_toPure_3181_ = lean_ctor_get(v_toApplicative_3177_, 1);
lean_inc_n(v_toPure_3181_, 2);
lean_dec_ref(v_toApplicative_3177_);
v___f_3182_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3182_, 0, v_toPure_3181_);
lean_closure_set(v___f_3182_, 1, v_modifyCommSemiring_3180_);
lean_closure_set(v___f_3182_, 2, v_toBind_3178_);
v___f_3183_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3183_, 0, v___f_3182_);
lean_inc_ref(v___f_3183_);
v___f_3184_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4), 6, 5);
lean_closure_set(v___f_3184_, 0, v_toPure_3181_);
lean_closure_set(v___f_3184_, 1, v_inst_3175_);
lean_closure_set(v___f_3184_, 2, v_toBind_3178_);
lean_closure_set(v___f_3184_, 3, v___f_3183_);
lean_closure_set(v___f_3184_, 4, v___f_3183_);
v___x_3185_ = lean_apply_4(v_toBind_3178_, lean_box(0), lean_box(0), v_getCommSemiring_3179_, v___f_3184_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f(lean_object* v_m_3186_, lean_object* v_inst_3187_, lean_object* v_inst_3188_, lean_object* v_inst_3189_){
_start:
{
lean_object* v___x_3190_; 
v___x_3190_ = l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg(v_inst_3187_, v_inst_3188_, v_inst_3189_);
return v___x_3190_;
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
