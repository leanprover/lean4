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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(lean_object* v_keys_67_, lean_object* v_k_68_, uint8_t v_miss_69_, size_t v_i_70_){
_start:
{
size_t v___x_75_; uint8_t v___x_76_; 
v___x_75_ = lean_array_size(v_keys_67_);
v___x_76_ = lean_usize_dec_lt(v_i_70_, v___x_75_);
if (v___x_76_ == 0)
{
return v_miss_69_;
}
else
{
lean_object* v_fst_77_; lean_object* v_snd_78_; lean_object* v_key_79_; lean_object* v_fst_80_; lean_object* v_snd_81_; uint8_t v___x_82_; 
v_fst_77_ = lean_ctor_get(v_k_68_, 0);
v_snd_78_ = lean_ctor_get(v_k_68_, 1);
v_key_79_ = lean_array_uget_borrowed(v_keys_67_, v_i_70_);
v_fst_80_ = lean_ctor_get(v_key_79_, 0);
v_snd_81_ = lean_ctor_get(v_key_79_, 1);
v___x_82_ = lean_expr_eqv(v_fst_77_, v_fst_80_);
if (v___x_82_ == 0)
{
goto v___jp_71_;
}
else
{
uint8_t v___x_83_; 
v___x_83_ = lean_expr_eqv(v_snd_78_, v_snd_81_);
if (v___x_83_ == 0)
{
goto v___jp_71_;
}
else
{
return v___x_83_;
}
}
}
v___jp_71_:
{
size_t v___x_72_; size_t v___x_73_; 
v___x_72_ = ((size_t)1ULL);
v___x_73_ = lean_usize_add(v_i_70_, v___x_72_);
v_i_70_ = v___x_73_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_keys_84_, lean_object* v_k_85_, lean_object* v_miss_86_, lean_object* v_i_87_){
_start:
{
uint8_t v_miss_boxed_88_; size_t v_i_boxed_89_; uint8_t v_res_90_; lean_object* v_r_91_; 
v_miss_boxed_88_ = lean_unbox(v_miss_86_);
v_i_boxed_89_ = lean_unbox_usize(v_i_87_);
lean_dec(v_i_87_);
v_res_90_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(v_keys_84_, v_k_85_, v_miss_boxed_88_, v_i_boxed_89_);
lean_dec_ref(v_k_85_);
lean_dec_ref(v_keys_84_);
v_r_91_ = lean_box(v_res_90_);
return v_r_91_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(lean_object* v_x_92_, size_t v_x_93_, lean_object* v_x_94_){
_start:
{
if (lean_ptr_tag(v_x_92_) == 0)
{
lean_object* v_es_95_; lean_object* v___x_96_; size_t v___x_97_; size_t v___x_98_; lean_object* v_j_99_; lean_object* v___x_100_; 
v_es_95_ = lean_ctor_get(v_x_92_, 0);
v___x_96_ = lean_box(2);
v___x_97_ = ((size_t)31ULL);
v___x_98_ = lean_usize_land(v_x_93_, v___x_97_);
v_j_99_ = lean_usize_to_nat(v___x_98_);
v___x_100_ = lean_array_get_borrowed(v___x_96_, v_es_95_, v_j_99_);
lean_dec(v_j_99_);
switch(lean_obj_tag(v___x_100_))
{
case 0:
{
lean_object* v_key_101_; lean_object* v_fst_102_; lean_object* v_snd_103_; lean_object* v_fst_104_; lean_object* v_snd_105_; uint8_t v___x_106_; 
v_key_101_ = lean_ctor_get(v___x_100_, 0);
v_fst_102_ = lean_ctor_get(v_x_94_, 0);
v_snd_103_ = lean_ctor_get(v_x_94_, 1);
v_fst_104_ = lean_ctor_get(v_key_101_, 0);
v_snd_105_ = lean_ctor_get(v_key_101_, 1);
v___x_106_ = lean_expr_eqv(v_fst_102_, v_fst_104_);
if (v___x_106_ == 0)
{
return v___x_106_;
}
else
{
uint8_t v___x_107_; 
v___x_107_ = lean_expr_eqv(v_snd_103_, v_snd_105_);
return v___x_107_;
}
}
case 1:
{
lean_object* v_node_108_; size_t v___x_109_; size_t v___x_110_; 
v_node_108_ = lean_ctor_get(v___x_100_, 0);
v___x_109_ = ((size_t)5ULL);
v___x_110_ = lean_usize_shift_right(v_x_93_, v___x_109_);
v_x_92_ = v_node_108_;
v_x_93_ = v___x_110_;
goto _start;
}
case 2:
{
uint8_t v___x_112_; 
v___x_112_ = 0;
return v___x_112_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_113_; uint8_t v___x_114_; size_t v_i_115_; uint8_t v___x_116_; 
v_ks_113_ = lean_ctor_get(v_x_92_, 0);
v___x_114_ = 0;
v_i_115_ = ((size_t)0ULL);
v___x_116_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(v_ks_113_, v_x_94_, v___x_114_, v_i_115_);
return v___x_116_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg___boxed(lean_object* v_x_117_, lean_object* v_x_118_, lean_object* v_x_119_){
_start:
{
size_t v_x_3086__boxed_120_; uint8_t v_res_121_; lean_object* v_r_122_; 
v_x_3086__boxed_120_ = lean_unbox_usize(v_x_118_);
lean_dec(v_x_118_);
v_res_121_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_117_, v_x_3086__boxed_120_, v_x_119_);
lean_dec_ref(v_x_119_);
lean_dec_ref(v_x_117_);
v_r_122_ = lean_box(v_res_121_);
return v_r_122_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(lean_object* v_x_123_, lean_object* v_x_124_){
_start:
{
lean_object* v_fst_125_; lean_object* v_snd_126_; uint64_t v___x_127_; uint64_t v___x_128_; uint64_t v___x_129_; size_t v___x_130_; uint8_t v___x_131_; 
v_fst_125_ = lean_ctor_get(v_x_124_, 0);
v_snd_126_ = lean_ctor_get(v_x_124_, 1);
v___x_127_ = l_Lean_Expr_hash(v_fst_125_);
v___x_128_ = l_Lean_Expr_hash(v_snd_126_);
v___x_129_ = lean_uint64_mix_hash(v___x_127_, v___x_128_);
v___x_130_ = lean_uint64_to_usize(v___x_129_);
v___x_131_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_123_, v___x_130_, v_x_124_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg___boxed(lean_object* v_x_132_, lean_object* v_x_133_){
_start:
{
uint8_t v_res_134_; lean_object* v_r_135_; 
v_res_134_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v_x_132_, v_x_133_);
lean_dec_ref(v_x_133_);
lean_dec_ref(v_x_132_);
v_r_135_ = lean_box(v_res_134_);
return v_r_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(lean_object* v_msgData_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
lean_object* v___x_142_; lean_object* v_env_143_; uint8_t v___x_144_; lean_object* v_env_145_; lean_object* v___x_146_; lean_object* v_toCold_147_; lean_object* v_mctx_148_; lean_object* v_lctx_149_; lean_object* v_options_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_142_ = lean_st_ref_get(v___y_140_);
v_env_143_ = lean_ctor_get(v___x_142_, 0);
lean_inc_ref(v_env_143_);
lean_dec(v___x_142_);
v___x_144_ = 0;
v_env_145_ = l_Lean_Environment_setRecordingDeps(v_env_143_, v___x_144_);
v___x_146_ = lean_st_ref_get(v___y_138_);
v_toCold_147_ = lean_ctor_get(v___y_139_, 0);
v_mctx_148_ = lean_ctor_get(v___x_146_, 0);
lean_inc_ref(v_mctx_148_);
lean_dec(v___x_146_);
v_lctx_149_ = lean_ctor_get(v___y_137_, 2);
v_options_150_ = lean_ctor_get(v_toCold_147_, 2);
lean_inc_ref(v_options_150_);
lean_inc_ref(v_lctx_149_);
v___x_151_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_151_, 0, v_env_145_);
lean_ctor_set(v___x_151_, 1, v_mctx_148_);
lean_ctor_set(v___x_151_, 2, v_lctx_149_);
lean_ctor_set(v___x_151_, 3, v_options_150_);
v___x_152_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_152_, 0, v___x_151_);
lean_ctor_set(v___x_152_, 1, v_msgData_136_);
v___x_153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_153_, 0, v___x_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2___boxed(lean_object* v_msgData_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(v_msgData_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_);
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(lean_object* v_msg_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_){
_start:
{
lean_object* v_ref_167_; lean_object* v___x_168_; lean_object* v_a_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_177_; 
v_ref_167_ = lean_ctor_get(v___y_164_, 2);
v___x_168_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(v_msg_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_);
v_a_169_ = lean_ctor_get(v___x_168_, 0);
v_isSharedCheck_177_ = !lean_is_exclusive(v___x_168_);
if (v_isSharedCheck_177_ == 0)
{
v___x_171_ = v___x_168_;
v_isShared_172_ = v_isSharedCheck_177_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_a_169_);
lean_dec(v___x_168_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_177_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v___x_173_; lean_object* v___x_175_; 
lean_inc(v_ref_167_);
v___x_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_173_, 0, v_ref_167_);
lean_ctor_set(v___x_173_, 1, v_a_169_);
if (v_isShared_172_ == 0)
{
lean_ctor_set_tag(v___x_171_, 1);
lean_ctor_set(v___x_171_, 0, v___x_173_);
v___x_175_ = v___x_171_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v___x_173_);
v___x_175_ = v_reuseFailAlloc_176_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
return v___x_175_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg___boxed(lean_object* v_msg_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v_msg_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
lean_dec(v___y_180_);
lean_dec_ref(v___y_179_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_x_185_, lean_object* v_x_186_, lean_object* v_x_187_, lean_object* v_x_188_){
_start:
{
lean_object* v_ks_189_; lean_object* v_vs_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_222_; 
v_ks_189_ = lean_ctor_get(v_x_185_, 0);
v_vs_190_ = lean_ctor_get(v_x_185_, 1);
v_isSharedCheck_222_ = !lean_is_exclusive(v_x_185_);
if (v_isSharedCheck_222_ == 0)
{
v___x_192_ = v_x_185_;
v_isShared_193_ = v_isSharedCheck_222_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_vs_190_);
lean_inc(v_ks_189_);
lean_dec(v_x_185_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_222_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_201_ = lean_array_get_size(v_ks_189_);
v___x_202_ = lean_nat_dec_lt(v_x_186_, v___x_201_);
if (v___x_202_ == 0)
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; 
lean_del_object(v___x_192_);
lean_dec(v_x_186_);
v___x_203_ = lean_array_push(v_ks_189_, v_x_187_);
v___x_204_ = lean_array_push(v_vs_190_, v_x_188_);
v___x_205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_203_);
lean_ctor_set(v___x_205_, 1, v___x_204_);
return v___x_205_;
}
else
{
lean_object* v_fst_206_; lean_object* v_snd_207_; lean_object* v_k_x27_208_; lean_object* v_fst_209_; lean_object* v_snd_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_221_; 
v_fst_206_ = lean_ctor_get(v_x_187_, 0);
v_snd_207_ = lean_ctor_get(v_x_187_, 1);
v_k_x27_208_ = lean_array_fget(v_ks_189_, v_x_186_);
v_fst_209_ = lean_ctor_get(v_k_x27_208_, 0);
v_snd_210_ = lean_ctor_get(v_k_x27_208_, 1);
v_isSharedCheck_221_ = !lean_is_exclusive(v_k_x27_208_);
if (v_isSharedCheck_221_ == 0)
{
v___x_212_ = v_k_x27_208_;
v_isShared_213_ = v_isSharedCheck_221_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_snd_210_);
lean_inc(v_fst_209_);
lean_dec(v_k_x27_208_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_221_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
uint8_t v___x_214_; 
v___x_214_ = lean_expr_eqv(v_fst_206_, v_fst_209_);
lean_dec(v_fst_209_);
if (v___x_214_ == 0)
{
lean_del_object(v___x_212_);
lean_dec(v_snd_210_);
goto v___jp_194_;
}
else
{
uint8_t v___x_215_; 
v___x_215_ = lean_expr_eqv(v_snd_207_, v_snd_210_);
lean_dec(v_snd_210_);
if (v___x_215_ == 0)
{
lean_del_object(v___x_212_);
goto v___jp_194_;
}
else
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_219_; 
lean_del_object(v___x_192_);
v___x_216_ = lean_array_fset(v_ks_189_, v_x_186_, v_x_187_);
v___x_217_ = lean_array_fset(v_vs_190_, v_x_186_, v_x_188_);
lean_dec(v_x_186_);
if (v_isShared_213_ == 0)
{
lean_ctor_set_tag(v___x_212_, 1);
lean_ctor_set(v___x_212_, 1, v___x_217_);
lean_ctor_set(v___x_212_, 0, v___x_216_);
v___x_219_ = v___x_212_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_216_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v___x_217_);
v___x_219_ = v_reuseFailAlloc_220_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
return v___x_219_;
}
}
}
}
}
v___jp_194_:
{
lean_object* v___x_196_; 
if (v_isShared_193_ == 0)
{
v___x_196_ = v___x_192_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v_ks_189_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v_vs_190_);
v___x_196_ = v_reuseFailAlloc_200_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
lean_object* v___x_197_; lean_object* v___x_198_; 
v___x_197_ = lean_unsigned_to_nat(1u);
v___x_198_ = lean_nat_add(v_x_186_, v___x_197_);
lean_dec(v_x_186_);
v_x_185_ = v___x_196_;
v_x_186_ = v___x_198_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1___redArg(lean_object* v_n_223_, lean_object* v_k_224_, lean_object* v_v_225_){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5___redArg(v_n_223_, v___x_226_, v_k_224_, v_v_225_);
return v___x_227_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_228_; 
v___x_228_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(lean_object* v_x_229_, size_t v_x_230_, size_t v_x_231_, lean_object* v_x_232_, lean_object* v_x_233_){
_start:
{
if (lean_ptr_tag(v_x_229_) == 0)
{
lean_object* v_es_234_; size_t v___x_235_; size_t v___x_236_; lean_object* v_j_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
v_es_234_ = lean_ctor_get(v_x_229_, 0);
v___x_235_ = ((size_t)31ULL);
v___x_236_ = lean_usize_land(v_x_230_, v___x_235_);
v_j_237_ = lean_usize_to_nat(v___x_236_);
v___x_238_ = lean_array_get_size(v_es_234_);
v___x_239_ = lean_nat_dec_lt(v_j_237_, v___x_238_);
if (v___x_239_ == 0)
{
lean_dec(v_j_237_);
lean_dec(v_x_233_);
lean_dec_ref(v_x_232_);
return v_x_229_;
}
else
{
lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_285_; 
lean_inc_ref(v_es_234_);
v_isSharedCheck_285_ = !lean_is_exclusive(v_x_229_);
if (v_isSharedCheck_285_ == 0)
{
lean_object* v_unused_286_; 
v_unused_286_ = lean_ctor_get(v_x_229_, 0);
lean_dec(v_unused_286_);
v___x_241_ = v_x_229_;
v_isShared_242_ = v_isSharedCheck_285_;
goto v_resetjp_240_;
}
else
{
lean_dec(v_x_229_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_285_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v_xs_243_; lean_object* v_v_244_; lean_object* v___x_245_; lean_object* v_xs_x27_246_; lean_object* v___y_248_; 
v_xs_243_ = lean_ensure_exclusive_array(v_es_234_);
v_v_244_ = lean_array_fget_borrowed(v_xs_243_, v_j_237_);
v___x_245_ = lean_box(0);
v_xs_x27_246_ = lean_array_fset_exclusive_no_dec(v_xs_243_, v_j_237_, v___x_245_);
switch(lean_obj_tag(v_v_244_))
{
case 0:
{
lean_object* v_key_253_; lean_object* v_val_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_270_; 
v_key_253_ = lean_ctor_get(v_v_244_, 0);
v_val_254_ = lean_ctor_get(v_v_244_, 1);
v_isSharedCheck_270_ = !lean_is_exclusive(v_v_244_);
if (v_isSharedCheck_270_ == 0)
{
v___x_256_ = v_v_244_;
v_isShared_257_ = v_isSharedCheck_270_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_val_254_);
lean_inc(v_key_253_);
lean_dec(v_v_244_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_270_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v_fst_261_; lean_object* v_snd_262_; lean_object* v_fst_263_; lean_object* v_snd_264_; uint8_t v___x_265_; 
v_fst_261_ = lean_ctor_get(v_x_232_, 0);
v_snd_262_ = lean_ctor_get(v_x_232_, 1);
v_fst_263_ = lean_ctor_get(v_key_253_, 0);
v_snd_264_ = lean_ctor_get(v_key_253_, 1);
v___x_265_ = lean_expr_eqv(v_fst_261_, v_fst_263_);
if (v___x_265_ == 0)
{
lean_del_object(v___x_256_);
goto v___jp_258_;
}
else
{
uint8_t v___x_266_; 
v___x_266_ = lean_expr_eqv(v_snd_262_, v_snd_264_);
if (v___x_266_ == 0)
{
lean_del_object(v___x_256_);
goto v___jp_258_;
}
else
{
lean_object* v___x_268_; 
lean_dec(v_val_254_);
lean_dec(v_key_253_);
if (v_isShared_257_ == 0)
{
lean_ctor_set(v___x_256_, 1, v_x_233_);
lean_ctor_set(v___x_256_, 0, v_x_232_);
v___x_268_ = v___x_256_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v_x_232_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_x_233_);
v___x_268_ = v_reuseFailAlloc_269_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
v___y_248_ = v___x_268_;
goto v___jp_247_;
}
}
}
v___jp_258_:
{
lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_259_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_253_, v_val_254_, v_x_232_, v_x_233_);
v___x_260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
v___y_248_ = v___x_260_;
goto v___jp_247_;
}
}
}
case 1:
{
lean_object* v_node_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_283_; 
v_node_271_ = lean_ctor_get(v_v_244_, 0);
v_isSharedCheck_283_ = !lean_is_exclusive(v_v_244_);
if (v_isSharedCheck_283_ == 0)
{
v___x_273_ = v_v_244_;
v_isShared_274_ = v_isSharedCheck_283_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_node_271_);
lean_dec(v_v_244_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_283_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
size_t v___x_275_; size_t v___x_276_; size_t v___x_277_; size_t v___x_278_; lean_object* v___x_279_; lean_object* v___x_281_; 
v___x_275_ = ((size_t)5ULL);
v___x_276_ = lean_usize_shift_right(v_x_230_, v___x_275_);
v___x_277_ = ((size_t)1ULL);
v___x_278_ = lean_usize_add(v_x_231_, v___x_277_);
v___x_279_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_node_271_, v___x_276_, v___x_278_, v_x_232_, v_x_233_);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 0, v___x_279_);
v___x_281_ = v___x_273_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v___x_279_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
v___y_248_ = v___x_281_;
goto v___jp_247_;
}
}
}
case 2:
{
lean_object* v___x_284_; 
v___x_284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_284_, 0, v_x_232_);
lean_ctor_set(v___x_284_, 1, v_x_233_);
v___y_248_ = v___x_284_;
goto v___jp_247_;
}
default: LEAN_UNREACHABLE();
}
v___jp_247_:
{
lean_object* v___x_249_; lean_object* v___x_251_; 
v___x_249_ = lean_array_fset(v_xs_x27_246_, v_j_237_, v___y_248_);
lean_dec(v_j_237_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 0, v___x_249_);
v___x_251_ = v___x_241_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v___x_249_);
v___x_251_ = v_reuseFailAlloc_252_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
return v___x_251_;
}
}
}
}
}
else
{
lean_object* v_ks_287_; lean_object* v_vs_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_306_; 
v_ks_287_ = lean_ctor_get(v_x_229_, 0);
v_vs_288_ = lean_ctor_get(v_x_229_, 1);
v_isSharedCheck_306_ = !lean_is_exclusive(v_x_229_);
if (v_isSharedCheck_306_ == 0)
{
v___x_290_ = v_x_229_;
v_isShared_291_ = v_isSharedCheck_306_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_vs_288_);
lean_inc(v_ks_287_);
lean_dec(v_x_229_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_306_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v___x_293_; 
if (v_isShared_291_ == 0)
{
v___x_293_ = v___x_290_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v_ks_287_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v_vs_288_);
v___x_293_ = v_reuseFailAlloc_305_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
lean_object* v_newNode_294_; size_t v___x_295_; uint8_t v___x_296_; 
v_newNode_294_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1___redArg(v___x_293_, v_x_232_, v_x_233_);
v___x_295_ = ((size_t)7ULL);
v___x_296_ = lean_usize_dec_le(v___x_295_, v_x_231_);
if (v___x_296_ == 0)
{
lean_object* v___x_297_; lean_object* v___x_298_; uint8_t v___x_299_; 
v___x_297_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_294_);
v___x_298_ = lean_unsigned_to_nat(4u);
v___x_299_ = lean_nat_dec_lt(v___x_297_, v___x_298_);
lean_dec(v___x_297_);
if (v___x_299_ == 0)
{
lean_object* v_ks_300_; lean_object* v_vs_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v_ks_300_ = lean_ctor_get(v_newNode_294_, 0);
lean_inc_ref(v_ks_300_);
v_vs_301_ = lean_ctor_get(v_newNode_294_, 1);
lean_inc_ref(v_vs_301_);
lean_dec_ref(v_newNode_294_);
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___closed__0);
v___x_304_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(v_x_231_, v_ks_300_, v_vs_301_, v___x_302_, v___x_303_);
lean_dec_ref(v_vs_301_);
lean_dec_ref(v_ks_300_);
return v___x_304_;
}
else
{
return v_newNode_294_;
}
}
else
{
return v_newNode_294_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(size_t v_depth_307_, lean_object* v_keys_308_, lean_object* v_vals_309_, lean_object* v_i_310_, lean_object* v_entries_311_){
_start:
{
lean_object* v___x_312_; uint8_t v___x_313_; 
v___x_312_ = lean_array_get_size(v_keys_308_);
v___x_313_ = lean_nat_dec_lt(v_i_310_, v___x_312_);
if (v___x_313_ == 0)
{
lean_dec(v_i_310_);
return v_entries_311_;
}
else
{
lean_object* v_k_314_; lean_object* v_fst_315_; lean_object* v_snd_316_; lean_object* v_v_317_; uint64_t v___x_318_; uint64_t v___x_319_; uint64_t v___x_320_; size_t v_h_321_; size_t v___x_322_; lean_object* v___x_323_; size_t v___x_324_; size_t v___x_325_; size_t v___x_326_; size_t v_h_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v_k_314_ = lean_array_fget_borrowed(v_keys_308_, v_i_310_);
v_fst_315_ = lean_ctor_get(v_k_314_, 0);
v_snd_316_ = lean_ctor_get(v_k_314_, 1);
v_v_317_ = lean_array_fget_borrowed(v_vals_309_, v_i_310_);
v___x_318_ = l_Lean_Expr_hash(v_fst_315_);
v___x_319_ = l_Lean_Expr_hash(v_snd_316_);
v___x_320_ = lean_uint64_mix_hash(v___x_318_, v___x_319_);
v_h_321_ = lean_uint64_to_usize(v___x_320_);
v___x_322_ = ((size_t)5ULL);
v___x_323_ = lean_unsigned_to_nat(1u);
v___x_324_ = ((size_t)1ULL);
v___x_325_ = lean_usize_sub(v_depth_307_, v___x_324_);
v___x_326_ = lean_usize_mul(v___x_322_, v___x_325_);
v_h_327_ = lean_usize_shift_right(v_h_321_, v___x_326_);
v___x_328_ = lean_nat_add(v_i_310_, v___x_323_);
lean_dec(v_i_310_);
lean_inc(v_v_317_);
lean_inc(v_k_314_);
v___x_329_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_entries_311_, v_h_327_, v_depth_307_, v_k_314_, v_v_317_);
v_i_310_ = v___x_328_;
v_entries_311_ = v___x_329_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_331_, lean_object* v_keys_332_, lean_object* v_vals_333_, lean_object* v_i_334_, lean_object* v_entries_335_){
_start:
{
size_t v_depth_boxed_336_; lean_object* v_res_337_; 
v_depth_boxed_336_ = lean_unbox_usize(v_depth_331_);
lean_dec(v_depth_331_);
v_res_337_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(v_depth_boxed_336_, v_keys_332_, v_vals_333_, v_i_334_, v_entries_335_);
lean_dec_ref(v_vals_333_);
lean_dec_ref(v_keys_332_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg___boxed(lean_object* v_x_338_, lean_object* v_x_339_, lean_object* v_x_340_, lean_object* v_x_341_, lean_object* v_x_342_){
_start:
{
size_t v_x_3315__boxed_343_; size_t v_x_3316__boxed_344_; lean_object* v_res_345_; 
v_x_3315__boxed_343_ = lean_unbox_usize(v_x_339_);
lean_dec(v_x_339_);
v_x_3316__boxed_344_ = lean_unbox_usize(v_x_340_);
lean_dec(v_x_340_);
v_res_345_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_338_, v_x_3315__boxed_343_, v_x_3316__boxed_344_, v_x_341_, v_x_342_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(lean_object* v_x_346_, lean_object* v_x_347_, lean_object* v_x_348_){
_start:
{
lean_object* v_fst_349_; lean_object* v_snd_350_; uint64_t v___x_351_; uint64_t v___x_352_; uint64_t v___x_353_; size_t v___x_354_; size_t v___x_355_; lean_object* v___x_356_; 
v_fst_349_ = lean_ctor_get(v_x_347_, 0);
v_snd_350_ = lean_ctor_get(v_x_347_, 1);
v___x_351_ = l_Lean_Expr_hash(v_fst_349_);
v___x_352_ = l_Lean_Expr_hash(v_snd_350_);
v___x_353_ = lean_uint64_mix_hash(v___x_351_, v___x_352_);
v___x_354_ = lean_uint64_to_usize(v___x_353_);
v___x_355_ = ((size_t)1ULL);
v___x_356_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_346_, v___x_354_, v___x_355_, v_x_347_, v_x_348_);
return v___x_356_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1(void){
_start:
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__0));
v___x_359_ = l_Lean_stringToMessageData(v___x_358_);
return v___x_359_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3(void){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__2));
v___x_362_ = l_Lean_stringToMessageData(v___x_361_);
return v___x_362_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5(void){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__4));
v___x_365_ = l_Lean_stringToMessageData(v___x_364_);
return v___x_365_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7(void){
_start:
{
lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_367_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__6));
v___x_368_ = l_Lean_stringToMessageData(v___x_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object* v_declName_369_, lean_object* v_inst_370_, lean_object* v_inst_x27_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_){
_start:
{
lean_object* v___y_381_; uint8_t v___y_382_; lean_object* v___y_397_; lean_object* v___y_398_; uint8_t v___y_399_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_429_; uint8_t v___y_430_; lean_object* v___y_431_; lean_object* v___y_432_; lean_object* v___y_433_; lean_object* v___y_434_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v_env_456_; uint8_t v___y_458_; uint8_t v___x_477_; 
v___x_454_ = lean_box(0);
v___x_455_ = lean_st_ref_get(v_a_375_);
v_env_456_ = lean_ctor_get(v___x_455_, 0);
lean_inc_ref_n(v_env_456_, 2);
lean_dec(v___x_455_);
v___x_477_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(v_env_456_, v_inst_370_);
if (v___x_477_ == 0)
{
v___y_458_ = v___x_477_;
goto v___jp_457_;
}
else
{
uint8_t v___x_478_; 
lean_inc_ref(v_env_456_);
v___x_478_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(v_env_456_, v_inst_x27_371_);
v___y_458_ = v___x_478_;
goto v___jp_457_;
}
v___jp_377_:
{
lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_378_ = lean_box(0);
v___x_379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
return v___x_379_;
}
v___jp_380_:
{
if (v___y_382_ == 1)
{
if (lean_obj_tag(v___y_381_) == 1)
{
lean_object* v_val_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_395_; 
v_val_383_ = lean_ctor_get(v___y_381_, 0);
v_isSharedCheck_395_ = !lean_is_exclusive(v___y_381_);
if (v_isSharedCheck_395_ == 0)
{
v___x_385_ = v___y_381_;
v_isShared_386_ = v_isSharedCheck_395_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_val_383_);
lean_dec(v___y_381_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_395_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_393_; 
v___x_387_ = lean_st_ref_take(v_val_383_);
v___x_388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_388_, 0, v_inst_370_);
lean_ctor_set(v___x_388_, 1, v_inst_x27_371_);
v___x_389_ = lean_box(0);
v___x_390_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(v___x_387_, v___x_388_, v___x_389_);
v___x_391_ = lean_st_ref_put(v_val_383_, v___x_390_);
lean_dec(v_val_383_);
if (v_isShared_386_ == 0)
{
lean_ctor_set_tag(v___x_385_, 0);
lean_ctor_set(v___x_385_, 0, v___x_391_);
v___x_393_ = v___x_385_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_391_);
v___x_393_ = v_reuseFailAlloc_394_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
return v___x_393_;
}
}
}
else
{
lean_dec(v___y_381_);
lean_dec_ref(v_inst_x27_371_);
lean_dec_ref(v_inst_370_);
goto v___jp_377_;
}
}
else
{
lean_dec(v___y_381_);
lean_dec_ref(v_inst_x27_371_);
lean_dec_ref(v_inst_370_);
goto v___jp_377_;
}
}
v___jp_396_:
{
if (lean_ptr_tag(v___y_403_) == 0)
{
lean_object* v_a_404_; uint8_t v___x_405_; 
v_a_404_ = lean_ctor_get(v___y_403_, 0);
lean_inc(v_a_404_);
lean_dec_ref_known(v___y_403_, 1);
v___x_405_ = lean_unbox(v_a_404_);
lean_dec(v_a_404_);
if (v___x_405_ == 0)
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
lean_dec(v___y_397_);
v___x_406_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1);
v___x_407_ = l_Lean_MessageData_ofName(v_declName_369_);
v___x_408_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_408_, 0, v___x_406_);
lean_ctor_set(v___x_408_, 1, v___x_407_);
v___x_409_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3);
v___x_410_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_410_, 0, v___x_408_);
lean_ctor_set(v___x_410_, 1, v___x_409_);
v___x_411_ = l_Lean_indentExpr(v_inst_370_);
v___x_412_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_412_, 0, v___x_410_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
v___x_413_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5);
v___x_414_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_414_, 0, v___x_412_);
lean_ctor_set(v___x_414_, 1, v___x_413_);
v___x_415_ = l_Lean_indentExpr(v_inst_x27_371_);
v___x_416_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_414_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
v___x_417_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7);
v___x_418_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_418_, 0, v___x_416_);
lean_ctor_set(v___x_418_, 1, v___x_417_);
v___x_419_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v___x_418_, v___y_398_, v___y_400_, v___y_402_, v___y_401_);
return v___x_419_;
}
else
{
lean_dec(v_declName_369_);
v___y_381_ = v___y_397_;
v___y_382_ = v___y_399_;
goto v___jp_380_;
}
}
else
{
lean_object* v_a_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_427_; 
lean_dec(v___y_397_);
lean_dec_ref(v_inst_x27_371_);
lean_dec_ref(v_inst_370_);
lean_dec(v_declName_369_);
v_a_420_ = lean_ctor_get(v___y_403_, 0);
v_isSharedCheck_427_ = !lean_is_exclusive(v___y_403_);
if (v_isSharedCheck_427_ == 0)
{
v___x_422_ = v___y_403_;
v_isShared_423_ = v_isSharedCheck_427_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_a_420_);
lean_dec(v___y_403_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_427_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___x_425_; 
if (v_isShared_423_ == 0)
{
v___x_425_ = v___x_422_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_a_420_);
v___x_425_ = v_reuseFailAlloc_426_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
return v___x_425_;
}
}
}
}
v___jp_428_:
{
lean_object* v___x_435_; uint8_t v_transparency_436_; uint8_t v___x_437_; uint8_t v___x_438_; 
v___x_435_ = l_Lean_Meta_Context_config(v___y_431_);
v_transparency_436_ = lean_ctor_get_uint8(v___x_435_, 9);
lean_dec_ref(v___x_435_);
v___x_437_ = 3;
v___x_438_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_436_, v___x_437_);
if (v___x_438_ == 0)
{
lean_object* v_keyedConfig_439_; uint8_t v_trackZetaDelta_440_; lean_object* v_zetaDeltaSet_441_; lean_object* v_lctx_442_; lean_object* v_localInstances_443_; lean_object* v_defEqCtx_x3f_444_; lean_object* v_synthPendingDepth_445_; lean_object* v_customCanUnfoldPredicate_x3f_446_; uint8_t v_univApprox_447_; uint8_t v_inTypeClassResolution_448_; uint8_t v_cacheInferType_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v_keyedConfig_439_ = lean_ctor_get(v___y_431_, 0);
v_trackZetaDelta_440_ = lean_ctor_get_uint8(v___y_431_, sizeof(void*)*7);
v_zetaDeltaSet_441_ = lean_ctor_get(v___y_431_, 1);
v_lctx_442_ = lean_ctor_get(v___y_431_, 2);
v_localInstances_443_ = lean_ctor_get(v___y_431_, 3);
v_defEqCtx_x3f_444_ = lean_ctor_get(v___y_431_, 4);
v_synthPendingDepth_445_ = lean_ctor_get(v___y_431_, 5);
v_customCanUnfoldPredicate_x3f_446_ = lean_ctor_get(v___y_431_, 6);
v_univApprox_447_ = lean_ctor_get_uint8(v___y_431_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_448_ = lean_ctor_get_uint8(v___y_431_, sizeof(void*)*7 + 2);
v_cacheInferType_449_ = lean_ctor_get_uint8(v___y_431_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_439_);
v___x_450_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_437_, v_keyedConfig_439_);
lean_inc(v_customCanUnfoldPredicate_x3f_446_);
lean_inc(v_synthPendingDepth_445_);
lean_inc(v_defEqCtx_x3f_444_);
lean_inc_ref(v_localInstances_443_);
lean_inc_ref(v_lctx_442_);
lean_inc(v_zetaDeltaSet_441_);
v___x_451_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_451_, 0, v___x_450_);
lean_ctor_set(v___x_451_, 1, v_zetaDeltaSet_441_);
lean_ctor_set(v___x_451_, 2, v_lctx_442_);
lean_ctor_set(v___x_451_, 3, v_localInstances_443_);
lean_ctor_set(v___x_451_, 4, v_defEqCtx_x3f_444_);
lean_ctor_set(v___x_451_, 5, v_synthPendingDepth_445_);
lean_ctor_set(v___x_451_, 6, v_customCanUnfoldPredicate_x3f_446_);
lean_ctor_set_uint8(v___x_451_, sizeof(void*)*7, v_trackZetaDelta_440_);
lean_ctor_set_uint8(v___x_451_, sizeof(void*)*7 + 1, v_univApprox_447_);
lean_ctor_set_uint8(v___x_451_, sizeof(void*)*7 + 2, v_inTypeClassResolution_448_);
lean_ctor_set_uint8(v___x_451_, sizeof(void*)*7 + 3, v_cacheInferType_449_);
lean_inc_ref(v_inst_x27_371_);
lean_inc_ref(v_inst_370_);
v___x_452_ = l_Lean_Meta_isExprDefEq(v_inst_370_, v_inst_x27_371_, v___x_451_, v___y_432_, v___y_433_, v___y_434_);
lean_dec_ref_known(v___x_451_, 7);
v___y_397_ = v___y_429_;
v___y_398_ = v___y_431_;
v___y_399_ = v___y_430_;
v___y_400_ = v___y_432_;
v___y_401_ = v___y_434_;
v___y_402_ = v___y_433_;
v___y_403_ = v___x_452_;
goto v___jp_396_;
}
else
{
lean_object* v___x_453_; 
lean_inc_ref(v_inst_x27_371_);
lean_inc_ref(v_inst_370_);
v___x_453_ = l_Lean_Meta_isExprDefEq(v_inst_370_, v_inst_x27_371_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
v___y_397_ = v___y_429_;
v___y_398_ = v___y_431_;
v___y_399_ = v___y_430_;
v___y_400_ = v___y_432_;
v___y_401_ = v___y_434_;
v___y_402_ = v___y_433_;
v___y_403_ = v___x_453_;
goto v___jp_396_;
}
}
v___jp_457_:
{
lean_object* v___x_459_; lean_object* v_asyncMode_460_; lean_object* v___x_461_; uint8_t v___x_462_; lean_object* v___x_463_; 
v___x_459_ = l_Lean_Meta_Sym_Arith_checkedInstsExt;
v_asyncMode_460_ = lean_ctor_get(v___x_459_, 2);
v___x_461_ = lean_box(0);
v___x_462_ = 0;
v___x_463_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_454_, v___x_459_, v_env_456_, v_asyncMode_460_, v___x_461_, v___x_462_);
lean_dec_ref(v_env_456_);
if (v___y_458_ == 1)
{
if (lean_obj_tag(v___x_463_) == 1)
{
lean_object* v_val_464_; lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v___x_467_; 
v_val_464_ = lean_ctor_get(v___x_463_, 0);
v___x_465_ = lean_st_ref_get(v_val_464_);
lean_inc_ref(v_inst_x27_371_);
lean_inc_ref(v_inst_370_);
v___x_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_466_, 0, v_inst_370_);
lean_ctor_set(v___x_466_, 1, v_inst_x27_371_);
v___x_467_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v___x_465_, v___x_466_);
lean_dec_ref_known(v___x_466_, 2);
lean_dec(v___x_465_);
if (v___x_467_ == 0)
{
v___y_429_ = v___x_463_;
v___y_430_ = v___y_458_;
v___y_431_ = v_a_372_;
v___y_432_ = v_a_373_;
v___y_433_ = v_a_374_;
v___y_434_ = v_a_375_;
goto v___jp_428_;
}
else
{
lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_475_; 
lean_dec_ref(v_inst_x27_371_);
lean_dec_ref(v_inst_370_);
lean_dec(v_declName_369_);
v_isSharedCheck_475_ = !lean_is_exclusive(v___x_463_);
if (v_isSharedCheck_475_ == 0)
{
lean_object* v_unused_476_; 
v_unused_476_ = lean_ctor_get(v___x_463_, 0);
lean_dec(v_unused_476_);
v___x_469_ = v___x_463_;
v_isShared_470_ = v_isSharedCheck_475_;
goto v_resetjp_468_;
}
else
{
lean_dec(v___x_463_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_475_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v___x_471_; lean_object* v___x_473_; 
v___x_471_ = lean_box(0);
if (v_isShared_470_ == 0)
{
lean_ctor_set_tag(v___x_469_, 0);
lean_ctor_set(v___x_469_, 0, v___x_471_);
v___x_473_ = v___x_469_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v___x_471_);
v___x_473_ = v_reuseFailAlloc_474_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
return v___x_473_;
}
}
}
}
else
{
v___y_429_ = v___x_463_;
v___y_430_ = v___y_458_;
v___y_431_ = v_a_372_;
v___y_432_ = v_a_373_;
v___y_433_ = v_a_374_;
v___y_434_ = v_a_375_;
goto v___jp_428_;
}
}
else
{
v___y_429_ = v___x_463_;
v___y_430_ = v___y_458_;
v___y_431_ = v_a_372_;
v___y_432_ = v_a_373_;
v___y_433_ = v_a_374_;
v___y_434_ = v_a_375_;
goto v___jp_428_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed(lean_object* v_declName_479_, lean_object* v_inst_480_, lean_object* v_inst_x27_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_479_, v_inst_480_, v_inst_x27_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_);
lean_dec(v_a_485_);
lean_dec_ref(v_a_484_);
lean_dec(v_a_483_);
lean_dec_ref(v_a_482_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0(lean_object* v_00_u03b2_488_, lean_object* v_x_489_, lean_object* v_x_490_, lean_object* v_x_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(v_x_489_, v_x_490_, v_x_491_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1(lean_object* v_00_u03b1_493_, lean_object* v_msg_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v_msg_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___boxed(lean_object* v_00_u03b1_501_, lean_object* v_msg_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_){
_start:
{
lean_object* v_res_508_; 
v_res_508_ = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1(v_00_u03b1_501_, v_msg_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_);
lean_dec(v___y_506_);
lean_dec_ref(v___y_505_);
lean_dec(v___y_504_);
lean_dec_ref(v___y_503_);
return v_res_508_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2(lean_object* v_00_u03b2_509_, lean_object* v_x_510_, lean_object* v_x_511_){
_start:
{
uint8_t v___x_512_; 
v___x_512_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v_x_510_, v_x_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___boxed(lean_object* v_00_u03b2_513_, lean_object* v_x_514_, lean_object* v_x_515_){
_start:
{
uint8_t v_res_516_; lean_object* v_r_517_; 
v_res_516_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2(v_00_u03b2_513_, v_x_514_, v_x_515_);
lean_dec_ref(v_x_515_);
lean_dec_ref(v_x_514_);
v_r_517_ = lean_box(v_res_516_);
return v_r_517_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0(lean_object* v_00_u03b2_518_, lean_object* v_x_519_, size_t v_x_520_, size_t v_x_521_, lean_object* v_x_522_, lean_object* v_x_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_519_, v_x_520_, v_x_521_, v_x_522_, v_x_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___boxed(lean_object* v_00_u03b2_525_, lean_object* v_x_526_, lean_object* v_x_527_, lean_object* v_x_528_, lean_object* v_x_529_, lean_object* v_x_530_){
_start:
{
size_t v_x_3757__boxed_531_; size_t v_x_3758__boxed_532_; lean_object* v_res_533_; 
v_x_3757__boxed_531_ = lean_unbox_usize(v_x_527_);
lean_dec(v_x_527_);
v_x_3758__boxed_532_ = lean_unbox_usize(v_x_528_);
lean_dec(v_x_528_);
v_res_533_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0(v_00_u03b2_525_, v_x_526_, v_x_3757__boxed_531_, v_x_3758__boxed_532_, v_x_529_, v_x_530_);
return v_res_533_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4(lean_object* v_00_u03b2_534_, lean_object* v_x_535_, size_t v_x_536_, lean_object* v_x_537_){
_start:
{
uint8_t v___x_538_; 
v___x_538_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_535_, v_x_536_, v_x_537_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___boxed(lean_object* v_00_u03b2_539_, lean_object* v_x_540_, lean_object* v_x_541_, lean_object* v_x_542_){
_start:
{
size_t v_x_3774__boxed_543_; uint8_t v_res_544_; lean_object* v_r_545_; 
v_x_3774__boxed_543_ = lean_unbox_usize(v_x_541_);
lean_dec(v_x_541_);
v_res_544_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4(v_00_u03b2_539_, v_x_540_, v_x_3774__boxed_543_, v_x_542_);
lean_dec_ref(v_x_542_);
lean_dec_ref(v_x_540_);
v_r_545_ = lean_box(v_res_544_);
return v_r_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_546_, lean_object* v_n_547_, lean_object* v_k_548_, lean_object* v_v_549_){
_start:
{
lean_object* v___x_550_; 
v___x_550_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1___redArg(v_n_547_, v_k_548_, v_v_549_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_551_, size_t v_depth_552_, lean_object* v_keys_553_, lean_object* v_vals_554_, lean_object* v_heq_555_, lean_object* v_i_556_, lean_object* v_entries_557_){
_start:
{
lean_object* v___x_558_; 
v___x_558_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(v_depth_552_, v_keys_553_, v_vals_554_, v_i_556_, v_entries_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_559_, lean_object* v_depth_560_, lean_object* v_keys_561_, lean_object* v_vals_562_, lean_object* v_heq_563_, lean_object* v_i_564_, lean_object* v_entries_565_){
_start:
{
size_t v_depth_boxed_566_; lean_object* v_res_567_; 
v_depth_boxed_566_ = lean_unbox_usize(v_depth_560_);
lean_dec(v_depth_560_);
v_res_567_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2(v_00_u03b2_559_, v_depth_boxed_566_, v_keys_561_, v_vals_562_, v_heq_563_, v_i_564_, v_entries_565_);
lean_dec_ref(v_vals_562_);
lean_dec_ref(v_keys_561_);
return v_res_567_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_568_, lean_object* v_keys_569_, lean_object* v_vals_570_, lean_object* v_heq_571_, lean_object* v_k_572_, uint8_t v_miss_573_, size_t v_i_574_){
_start:
{
uint8_t v___x_575_; 
v___x_575_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(v_keys_569_, v_k_572_, v_miss_573_, v_i_574_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b2_576_, lean_object* v_keys_577_, lean_object* v_vals_578_, lean_object* v_heq_579_, lean_object* v_k_580_, lean_object* v_miss_581_, lean_object* v_i_582_){
_start:
{
uint8_t v_miss_boxed_583_; size_t v_i_boxed_584_; uint8_t v_res_585_; lean_object* v_r_586_; 
v_miss_boxed_583_ = lean_unbox(v_miss_581_);
v_i_boxed_584_ = lean_unbox_usize(v_i_582_);
lean_dec(v_i_582_);
v_res_585_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7(v_00_u03b2_576_, v_keys_577_, v_vals_578_, v_heq_579_, v_k_580_, v_miss_boxed_583_, v_i_boxed_584_);
lean_dec_ref(v_k_580_);
lean_dec_ref(v_vals_578_);
lean_dec_ref(v_keys_577_);
v_r_586_ = lean_box(v_res_585_);
return v_r_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_587_, lean_object* v_x_588_, lean_object* v_x_589_, lean_object* v_x_590_, lean_object* v_x_591_){
_start:
{
lean_object* v___x_592_; 
v___x_592_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5___redArg(v_x_588_, v_x_589_, v_x_590_, v_x_591_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__0(lean_object* v_inst_593_, lean_object* v_declName_594_, lean_object* v___x_595_, lean_object* v_type_596_, lean_object* v_inst_597_, lean_object* v_____r_598_){
_start:
{
lean_object* v_canonExpr_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; 
v_canonExpr_599_ = lean_ctor_get(v_inst_593_, 0);
lean_inc(v_canonExpr_599_);
lean_dec_ref(v_inst_593_);
v___x_600_ = l_Lean_mkConst(v_declName_594_, v___x_595_);
v___x_601_ = l_Lean_mkAppB(v___x_600_, v_type_596_, v_inst_597_);
v___x_602_ = lean_apply_1(v_canonExpr_599_, v___x_601_);
return v___x_602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__1(lean_object* v_inst_603_, lean_object* v_declName_604_, lean_object* v___x_605_, lean_object* v_type_606_, lean_object* v_expectedInst_607_, lean_object* v_inst_608_, lean_object* v_toBind_609_, lean_object* v_inst_610_){
_start:
{
lean_object* v___f_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
lean_inc_ref(v_inst_610_);
lean_inc(v_declName_604_);
v___f_611_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_611_, 0, v_inst_603_);
lean_closure_set(v___f_611_, 1, v_declName_604_);
lean_closure_set(v___f_611_, 2, v___x_605_);
lean_closure_set(v___f_611_, 3, v_type_606_);
lean_closure_set(v___f_611_, 4, v_inst_610_);
v___x_612_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_612_, 0, v_declName_604_);
lean_closure_set(v___x_612_, 1, v_inst_610_);
lean_closure_set(v___x_612_, 2, v_expectedInst_607_);
v___x_613_ = lean_apply_2(v_inst_608_, lean_box(0), v___x_612_);
v___x_614_ = lean_apply_4(v_toBind_609_, lean_box(0), lean_box(0), v___x_613_, v___f_611_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(lean_object* v_inst_615_, lean_object* v_inst_616_, lean_object* v_inst_617_, lean_object* v_inst_618_, lean_object* v_type_619_, lean_object* v_u_620_, lean_object* v_instDeclName_621_, lean_object* v_declName_622_, lean_object* v_expectedInst_623_){
_start:
{
lean_object* v_toBind_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___f_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v_toBind_624_ = lean_ctor_get(v_inst_617_, 1);
lean_inc_n(v_toBind_624_, 2);
v___x_625_ = lean_box(0);
v___x_626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_626_, 0, v_u_620_);
lean_ctor_set(v___x_626_, 1, v___x_625_);
lean_inc_ref(v_type_619_);
lean_inc_ref(v___x_626_);
lean_inc_ref(v_inst_618_);
v___f_627_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__1), 8, 7);
lean_closure_set(v___f_627_, 0, v_inst_618_);
lean_closure_set(v___f_627_, 1, v_declName_622_);
lean_closure_set(v___f_627_, 2, v___x_626_);
lean_closure_set(v___f_627_, 3, v_type_619_);
lean_closure_set(v___f_627_, 4, v_expectedInst_623_);
lean_closure_set(v___f_627_, 5, v_inst_615_);
lean_closure_set(v___f_627_, 6, v_toBind_624_);
v___x_628_ = l_Lean_mkConst(v_instDeclName_621_, v___x_626_);
v___x_629_ = l_Lean_Expr_app___override(v___x_628_, v_type_619_);
v___x_630_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_617_, v_inst_616_, v_inst_618_, v___x_629_);
v___x_631_ = lean_apply_4(v_toBind_624_, lean_box(0), lean_box(0), v___x_630_, v___f_627_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn(lean_object* v_m_632_, lean_object* v_inst_633_, lean_object* v_inst_634_, lean_object* v_inst_635_, lean_object* v_inst_636_, lean_object* v_type_637_, lean_object* v_u_638_, lean_object* v_instDeclName_639_, lean_object* v_declName_640_, lean_object* v_expectedInst_641_){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_633_, v_inst_634_, v_inst_635_, v_inst_636_, v_type_637_, v_u_638_, v_instDeclName_639_, v_declName_640_, v_expectedInst_641_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__0(lean_object* v_inst_643_, lean_object* v_declName_644_, lean_object* v___x_645_, lean_object* v_type_646_, lean_object* v_inst_647_, lean_object* v_____r_648_){
_start:
{
lean_object* v_canonExpr_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
v_canonExpr_649_ = lean_ctor_get(v_inst_643_, 0);
lean_inc(v_canonExpr_649_);
lean_dec_ref(v_inst_643_);
v___x_650_ = l_Lean_mkConst(v_declName_644_, v___x_645_);
lean_inc_ref_n(v_type_646_, 2);
v___x_651_ = l_Lean_mkApp4(v___x_650_, v_type_646_, v_type_646_, v_type_646_, v_inst_647_);
v___x_652_ = lean_apply_1(v_canonExpr_649_, v___x_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__1(lean_object* v_inst_653_, lean_object* v_declName_654_, lean_object* v___x_655_, lean_object* v_type_656_, lean_object* v_expectedInst_657_, lean_object* v_inst_658_, lean_object* v_toBind_659_, lean_object* v_inst_660_){
_start:
{
lean_object* v___f_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
lean_inc_ref(v_inst_660_);
lean_inc(v_declName_654_);
v___f_661_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_661_, 0, v_inst_653_);
lean_closure_set(v___f_661_, 1, v_declName_654_);
lean_closure_set(v___f_661_, 2, v___x_655_);
lean_closure_set(v___f_661_, 3, v_type_656_);
lean_closure_set(v___f_661_, 4, v_inst_660_);
v___x_662_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_662_, 0, v_declName_654_);
lean_closure_set(v___x_662_, 1, v_inst_660_);
lean_closure_set(v___x_662_, 2, v_expectedInst_657_);
v___x_663_ = lean_apply_2(v_inst_658_, lean_box(0), v___x_662_);
v___x_664_ = lean_apply_4(v_toBind_659_, lean_box(0), lean_box(0), v___x_663_, v___f_661_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(lean_object* v_inst_665_, lean_object* v_inst_666_, lean_object* v_inst_667_, lean_object* v_inst_668_, lean_object* v_type_669_, lean_object* v_u_670_, lean_object* v_instDeclName_671_, lean_object* v_declName_672_, lean_object* v_expectedInst_673_){
_start:
{
lean_object* v_toBind_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___f_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v_toBind_674_ = lean_ctor_get(v_inst_667_, 1);
lean_inc_n(v_toBind_674_, 2);
v___x_675_ = lean_box(0);
lean_inc_n(v_u_670_, 2);
v___x_676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_676_, 0, v_u_670_);
lean_ctor_set(v___x_676_, 1, v___x_675_);
v___x_677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_677_, 0, v_u_670_);
lean_ctor_set(v___x_677_, 1, v___x_676_);
v___x_678_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_678_, 0, v_u_670_);
lean_ctor_set(v___x_678_, 1, v___x_677_);
lean_inc_ref_n(v_type_669_, 3);
lean_inc_ref(v___x_678_);
lean_inc_ref(v_inst_668_);
v___f_679_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__1), 8, 7);
lean_closure_set(v___f_679_, 0, v_inst_668_);
lean_closure_set(v___f_679_, 1, v_declName_672_);
lean_closure_set(v___f_679_, 2, v___x_678_);
lean_closure_set(v___f_679_, 3, v_type_669_);
lean_closure_set(v___f_679_, 4, v_expectedInst_673_);
lean_closure_set(v___f_679_, 5, v_inst_665_);
lean_closure_set(v___f_679_, 6, v_toBind_674_);
v___x_680_ = l_Lean_mkConst(v_instDeclName_671_, v___x_678_);
v___x_681_ = l_Lean_mkApp3(v___x_680_, v_type_669_, v_type_669_, v_type_669_);
v___x_682_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_667_, v_inst_666_, v_inst_668_, v___x_681_);
v___x_683_ = lean_apply_4(v_toBind_674_, lean_box(0), lean_box(0), v___x_682_, v___f_679_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn(lean_object* v_m_684_, lean_object* v_inst_685_, lean_object* v_inst_686_, lean_object* v_inst_687_, lean_object* v_inst_688_, lean_object* v_type_689_, lean_object* v_u_690_, lean_object* v_instDeclName_691_, lean_object* v_declName_692_, lean_object* v_expectedInst_693_){
_start:
{
lean_object* v___x_694_; 
v___x_694_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_685_, v_inst_686_, v_inst_687_, v_inst_688_, v_type_689_, v_u_690_, v_instDeclName_691_, v_declName_692_, v_expectedInst_693_);
return v___x_694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__0(lean_object* v_inst_695_, lean_object* v___x_696_, lean_object* v___x_697_, lean_object* v_type_698_, lean_object* v___x_699_, lean_object* v_inst_700_, lean_object* v_____r_701_){
_start:
{
lean_object* v_canonExpr_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; 
v_canonExpr_702_ = lean_ctor_get(v_inst_695_, 0);
lean_inc(v_canonExpr_702_);
lean_dec_ref(v_inst_695_);
v___x_703_ = l_Lean_mkConst(v___x_696_, v___x_697_);
lean_inc_ref(v_type_698_);
v___x_704_ = l_Lean_mkApp4(v___x_703_, v_type_698_, v___x_699_, v_type_698_, v_inst_700_);
v___x_705_ = lean_apply_1(v_canonExpr_702_, v___x_704_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1(lean_object* v___x_715_, lean_object* v_type_716_, lean_object* v_semiringInst_717_, lean_object* v___x_718_, lean_object* v_inst_719_, lean_object* v___x_720_, lean_object* v___x_721_, lean_object* v_inst_722_, lean_object* v_toBind_723_, lean_object* v_inst_724_){
_start:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v_inst_x27_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___f_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_725_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3));
v___x_726_ = l_Lean_mkConst(v___x_725_, v___x_715_);
lean_inc_ref(v_type_716_);
v_inst_x27_727_ = l_Lean_mkAppB(v___x_726_, v_type_716_, v_semiringInst_717_);
v___x_728_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4));
v___x_729_ = l_Lean_Name_mkStr2(v___x_718_, v___x_728_);
lean_inc_ref(v_inst_724_);
lean_inc(v___x_729_);
v___f_730_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__0), 7, 6);
lean_closure_set(v___f_730_, 0, v_inst_719_);
lean_closure_set(v___f_730_, 1, v___x_729_);
lean_closure_set(v___f_730_, 2, v___x_720_);
lean_closure_set(v___f_730_, 3, v_type_716_);
lean_closure_set(v___f_730_, 4, v___x_721_);
lean_closure_set(v___f_730_, 5, v_inst_724_);
v___x_731_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_731_, 0, v___x_729_);
lean_closure_set(v___x_731_, 1, v_inst_724_);
lean_closure_set(v___x_731_, 2, v_inst_x27_727_);
v___x_732_ = lean_apply_2(v_inst_722_, lean_box(0), v___x_731_);
v___x_733_ = lean_apply_4(v_toBind_723_, lean_box(0), lean_box(0), v___x_732_, v___f_730_);
return v___x_733_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2(void){
_start:
{
lean_object* v___x_737_; lean_object* v___x_738_; 
v___x_737_ = lean_unsigned_to_nat(0u);
v___x_738_ = l_Lean_Level_ofNat(v___x_737_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(lean_object* v_inst_739_, lean_object* v_inst_740_, lean_object* v_inst_741_, lean_object* v_inst_742_, lean_object* v_u_743_, lean_object* v_type_744_, lean_object* v_semiringInst_745_){
_start:
{
lean_object* v_toBind_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___f_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v_toBind_746_ = lean_ctor_get(v_inst_741_, 1);
lean_inc_n(v_toBind_746_, 2);
v___x_747_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0));
v___x_748_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1));
v___x_749_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_750_ = lean_box(0);
lean_inc(v_u_743_);
v___x_751_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_751_, 0, v_u_743_);
lean_ctor_set(v___x_751_, 1, v___x_750_);
lean_inc_ref(v___x_751_);
v___x_752_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_752_, 0, v___x_749_);
lean_ctor_set(v___x_752_, 1, v___x_751_);
v___x_753_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_753_, 0, v_u_743_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
lean_inc_ref(v___x_753_);
v___x_754_ = l_Lean_mkConst(v___x_748_, v___x_753_);
v___x_755_ = l_Lean_Nat_mkType;
lean_inc_ref(v_inst_742_);
lean_inc_ref_n(v_type_744_, 2);
v___f_756_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1), 10, 9);
lean_closure_set(v___f_756_, 0, v___x_751_);
lean_closure_set(v___f_756_, 1, v_type_744_);
lean_closure_set(v___f_756_, 2, v_semiringInst_745_);
lean_closure_set(v___f_756_, 3, v___x_747_);
lean_closure_set(v___f_756_, 4, v_inst_742_);
lean_closure_set(v___f_756_, 5, v___x_753_);
lean_closure_set(v___f_756_, 6, v___x_755_);
lean_closure_set(v___f_756_, 7, v_inst_739_);
lean_closure_set(v___f_756_, 8, v_toBind_746_);
v___x_757_ = l_Lean_mkApp3(v___x_754_, v_type_744_, v___x_755_, v_type_744_);
v___x_758_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_741_, v_inst_740_, v_inst_742_, v___x_757_);
v___x_759_ = lean_apply_4(v_toBind_746_, lean_box(0), lean_box(0), v___x_758_, v___f_756_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn(lean_object* v_m_760_, lean_object* v_inst_761_, lean_object* v_inst_762_, lean_object* v_inst_763_, lean_object* v_inst_764_, lean_object* v_u_765_, lean_object* v_type_766_, lean_object* v_semiringInst_767_){
_start:
{
lean_object* v___x_768_; 
v___x_768_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_761_, v_inst_762_, v_inst_763_, v_inst_764_, v_u_765_, v_type_766_, v_semiringInst_767_);
return v___x_768_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__0(lean_object* v___x_769_, lean_object* v___x_770_, lean_object* v___x_771_, lean_object* v_type_772_, lean_object* v_canonExpr_773_, lean_object* v_inst_774_){
_start:
{
lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_775_ = l_Lean_Name_mkStr2(v___x_769_, v___x_770_);
v___x_776_ = l_Lean_mkConst(v___x_775_, v___x_771_);
v___x_777_ = l_Lean_mkAppB(v___x_776_, v_type_772_, v_inst_774_);
v___x_778_ = lean_apply_1(v_canonExpr_773_, v___x_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1(lean_object* v___f_779_, lean_object* v_inst_780_){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = lean_apply_1(v___f_779_, v_inst_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3(lean_object* v_toPure_782_, lean_object* v_val_783_, lean_object* v_toBind_784_, lean_object* v___f_785_, lean_object* v_____r_786_){
_start:
{
lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_787_ = lean_apply_2(v_toPure_782_, lean_box(0), v_val_783_);
v___x_788_ = lean_apply_4(v_toBind_784_, lean_box(0), lean_box(0), v___x_787_, v___f_785_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__2(lean_object* v_toPure_789_, lean_object* v_inst_x27_790_, lean_object* v_toBind_791_, lean_object* v___f_792_, lean_object* v___f_793_, lean_object* v___x_794_, lean_object* v___x_795_, lean_object* v_inst_796_, lean_object* v_____do__lift_797_){
_start:
{
if (!lean_is_scalar(v_____do__lift_797_))
{
lean_object* v_val_800_; lean_object* v___f_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; 
lean_dec(v___f_792_);
v_val_800_ = lean_ctor_get(v_____do__lift_797_, 0);
lean_inc_n(v_val_800_, 2);
lean_dec_ref_known(v_____do__lift_797_, 1);
lean_inc(v_toBind_791_);
v___f_801_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_801_, 0, v_toPure_789_);
lean_closure_set(v___f_801_, 1, v_val_800_);
lean_closure_set(v___f_801_, 2, v_toBind_791_);
lean_closure_set(v___f_801_, 3, v___f_793_);
v___x_802_ = l_Lean_Name_mkStr2(v___x_794_, v___x_795_);
v___x_803_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_803_, 0, v___x_802_);
lean_closure_set(v___x_803_, 1, v_val_800_);
lean_closure_set(v___x_803_, 2, v_inst_x27_790_);
v___x_804_ = lean_apply_2(v_inst_796_, lean_box(0), v___x_803_);
v___x_805_ = lean_apply_4(v_toBind_791_, lean_box(0), lean_box(0), v___x_804_, v___f_801_);
return v___x_805_;
}
else
{
lean_object* v___x_798_; lean_object* v___x_799_; 
lean_dec(v_inst_796_);
lean_dec_ref(v___x_795_);
lean_dec_ref(v___x_794_);
lean_dec(v___f_793_);
v___x_798_ = lean_apply_2(v_toPure_789_, lean_box(0), v_inst_x27_790_);
v___x_799_ = lean_apply_4(v_toBind_791_, lean_box(0), lean_box(0), v___x_798_, v___f_792_);
return v___x_799_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(lean_object* v_inst_815_, lean_object* v_inst_816_, lean_object* v_inst_817_, lean_object* v_u_818_, lean_object* v_type_819_, lean_object* v_semiringInst_820_){
_start:
{
lean_object* v_toApplicative_821_; lean_object* v_toBind_822_; lean_object* v_canonExpr_823_; lean_object* v_synthInstance_x3f_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_846_; 
v_toApplicative_821_ = lean_ctor_get(v_inst_816_, 0);
lean_inc_ref(v_toApplicative_821_);
v_toBind_822_ = lean_ctor_get(v_inst_816_, 1);
lean_inc(v_toBind_822_);
lean_dec_ref(v_inst_816_);
v_canonExpr_823_ = lean_ctor_get(v_inst_817_, 0);
v_synthInstance_x3f_824_ = lean_ctor_get(v_inst_817_, 1);
v_isSharedCheck_846_ = !lean_is_exclusive(v_inst_817_);
if (v_isSharedCheck_846_ == 0)
{
v___x_826_ = v_inst_817_;
v_isShared_827_ = v_isSharedCheck_846_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_synthInstance_x3f_824_);
lean_inc(v_canonExpr_823_);
lean_dec(v_inst_817_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_846_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v_toPure_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_833_; 
v_toPure_828_ = lean_ctor_get(v_toApplicative_821_, 1);
lean_inc(v_toPure_828_);
lean_dec_ref(v_toApplicative_821_);
v___x_829_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__0));
v___x_830_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1));
v___x_831_ = lean_box(0);
if (v_isShared_827_ == 0)
{
lean_ctor_set_tag(v___x_826_, 1);
lean_ctor_set(v___x_826_, 1, v___x_831_);
lean_ctor_set(v___x_826_, 0, v_u_818_);
v___x_833_ = v___x_826_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_u_818_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v___x_831_);
v___x_833_ = v_reuseFailAlloc_845_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_object* v___x_834_; lean_object* v_inst_x27_835_; lean_object* v___x_836_; lean_object* v___f_837_; lean_object* v___f_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v_instType_841_; lean_object* v___x_842_; lean_object* v___f_843_; lean_object* v___x_844_; 
lean_inc_ref_n(v___x_833_, 2);
v___x_834_ = l_Lean_mkConst(v___x_830_, v___x_833_);
lean_inc_ref_n(v_type_819_, 2);
v_inst_x27_835_ = l_Lean_mkAppB(v___x_834_, v_type_819_, v_semiringInst_820_);
v___x_836_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__2));
v___f_837_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_837_, 0, v___x_836_);
lean_closure_set(v___f_837_, 1, v___x_829_);
lean_closure_set(v___f_837_, 2, v___x_833_);
lean_closure_set(v___f_837_, 3, v_type_819_);
lean_closure_set(v___f_837_, 4, v_canonExpr_823_);
v___f_838_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_838_, 0, v___f_837_);
v___x_839_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__3));
v___x_840_ = l_Lean_mkConst(v___x_839_, v___x_833_);
v_instType_841_ = l_Lean_Expr_app___override(v___x_840_, v_type_819_);
v___x_842_ = lean_apply_1(v_synthInstance_x3f_824_, v_instType_841_);
lean_inc_ref(v___f_838_);
lean_inc(v_toBind_822_);
v___f_843_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__2), 9, 8);
lean_closure_set(v___f_843_, 0, v_toPure_828_);
lean_closure_set(v___f_843_, 1, v_inst_x27_835_);
lean_closure_set(v___f_843_, 2, v_toBind_822_);
lean_closure_set(v___f_843_, 3, v___f_838_);
lean_closure_set(v___f_843_, 4, v___f_838_);
lean_closure_set(v___f_843_, 5, v___x_836_);
lean_closure_set(v___f_843_, 6, v___x_829_);
lean_closure_set(v___f_843_, 7, v_inst_815_);
v___x_844_ = lean_apply_4(v_toBind_822_, lean_box(0), lean_box(0), v___x_842_, v___f_843_);
return v___x_844_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn(lean_object* v_m_847_, lean_object* v_inst_848_, lean_object* v_inst_849_, lean_object* v_inst_850_, lean_object* v_u_851_, lean_object* v_type_852_, lean_object* v_semiringInst_853_){
_start:
{
lean_object* v___x_854_; 
v___x_854_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_848_, v_inst_849_, v_inst_850_, v_u_851_, v_type_852_, v_semiringInst_853_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0(lean_object* v___x_856_, lean_object* v___x_857_, lean_object* v_scalar_858_, lean_object* v_type_859_, lean_object* v_canonExpr_860_, lean_object* v_inst_861_){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v___x_862_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0));
v___x_863_ = l_Lean_Name_mkStr2(v___x_856_, v___x_862_);
v___x_864_ = l_Lean_mkConst(v___x_863_, v___x_857_);
lean_inc_ref(v_type_859_);
v___x_865_ = l_Lean_mkApp4(v___x_864_, v_scalar_858_, v_type_859_, v_type_859_, v_inst_861_);
v___x_866_ = lean_apply_1(v_canonExpr_860_, v___x_865_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__4(lean_object* v_toPure_867_, lean_object* v_inst_x27_868_, lean_object* v_toBind_869_, lean_object* v___f_870_, lean_object* v___f_871_, lean_object* v___x_872_, lean_object* v_inst_873_, lean_object* v_____do__lift_874_){
_start:
{
if (!lean_is_scalar(v_____do__lift_874_))
{
lean_object* v_val_877_; lean_object* v___f_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; 
lean_dec(v___f_870_);
v_val_877_ = lean_ctor_get(v_____do__lift_874_, 0);
lean_inc_n(v_val_877_, 2);
lean_dec_ref_known(v_____do__lift_874_, 1);
lean_inc(v_toBind_869_);
v___f_878_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_878_, 0, v_toPure_867_);
lean_closure_set(v___f_878_, 1, v_val_877_);
lean_closure_set(v___f_878_, 2, v_toBind_869_);
lean_closure_set(v___f_878_, 3, v___f_871_);
v___x_879_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0));
v___x_880_ = l_Lean_Name_mkStr2(v___x_872_, v___x_879_);
v___x_881_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_881_, 0, v___x_880_);
lean_closure_set(v___x_881_, 1, v_val_877_);
lean_closure_set(v___x_881_, 2, v_inst_x27_868_);
v___x_882_ = lean_apply_2(v_inst_873_, lean_box(0), v___x_881_);
v___x_883_ = lean_apply_4(v_toBind_869_, lean_box(0), lean_box(0), v___x_882_, v___f_878_);
return v___x_883_;
}
else
{
lean_object* v___x_875_; lean_object* v___x_876_; 
lean_dec(v_inst_873_);
lean_dec_ref(v___x_872_);
lean_dec(v___f_871_);
v___x_875_ = lean_apply_2(v_toPure_867_, lean_box(0), v_inst_x27_868_);
v___x_876_ = lean_apply_4(v_toBind_869_, lean_box(0), lean_box(0), v___x_875_, v___f_870_);
return v___x_876_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(lean_object* v_inst_890_, lean_object* v_inst_891_, lean_object* v_inst_892_, lean_object* v_u_893_, lean_object* v_type_894_, lean_object* v_scalar_895_, lean_object* v_expectedSMulInst_896_){
_start:
{
lean_object* v_toApplicative_897_; lean_object* v_toBind_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_931_; 
v_toApplicative_897_ = lean_ctor_get(v_inst_891_, 0);
v_toBind_898_ = lean_ctor_get(v_inst_891_, 1);
v_isSharedCheck_931_ = !lean_is_exclusive(v_inst_891_);
if (v_isSharedCheck_931_ == 0)
{
v___x_900_ = v_inst_891_;
v_isShared_901_ = v_isSharedCheck_931_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_toBind_898_);
lean_inc(v_toApplicative_897_);
lean_dec(v_inst_891_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_931_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v_canonExpr_902_; lean_object* v_synthInstance_x3f_903_; lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_930_; 
v_canonExpr_902_ = lean_ctor_get(v_inst_892_, 0);
v_synthInstance_x3f_903_ = lean_ctor_get(v_inst_892_, 1);
v_isSharedCheck_930_ = !lean_is_exclusive(v_inst_892_);
if (v_isSharedCheck_930_ == 0)
{
v___x_905_ = v_inst_892_;
v_isShared_906_ = v_isSharedCheck_930_;
goto v_resetjp_904_;
}
else
{
lean_inc(v_synthInstance_x3f_903_);
lean_inc(v_canonExpr_902_);
lean_dec(v_inst_892_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_930_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_911_; 
v___x_907_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__1));
v___x_908_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_909_ = lean_box(0);
lean_inc(v_u_893_);
if (v_isShared_906_ == 0)
{
lean_ctor_set_tag(v___x_905_, 1);
lean_ctor_set(v___x_905_, 1, v___x_909_);
lean_ctor_set(v___x_905_, 0, v_u_893_);
v___x_911_ = v___x_905_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v_u_893_);
lean_ctor_set(v_reuseFailAlloc_929_, 1, v___x_909_);
v___x_911_ = v_reuseFailAlloc_929_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
lean_object* v___x_913_; 
lean_inc_ref(v___x_911_);
if (v_isShared_901_ == 0)
{
lean_ctor_set_tag(v___x_900_, 1);
lean_ctor_set(v___x_900_, 1, v___x_911_);
lean_ctor_set(v___x_900_, 0, v___x_908_);
v___x_913_ = v___x_900_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v___x_908_);
lean_ctor_set(v_reuseFailAlloc_928_, 1, v___x_911_);
v___x_913_ = v_reuseFailAlloc_928_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
lean_object* v___x_914_; lean_object* v_inst_x27_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v_toPure_922_; lean_object* v___f_923_; lean_object* v___f_924_; lean_object* v___x_925_; lean_object* v___f_926_; lean_object* v___x_927_; 
v___x_914_ = l_Lean_mkConst(v___x_907_, v___x_913_);
lean_inc_ref_n(v_type_894_, 3);
lean_inc_ref_n(v_scalar_895_, 2);
v_inst_x27_915_ = l_Lean_mkApp3(v___x_914_, v_scalar_895_, v_type_894_, v_expectedSMulInst_896_);
v___x_916_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__2));
v___x_917_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__3));
v___x_918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_918_, 0, v_u_893_);
lean_ctor_set(v___x_918_, 1, v___x_911_);
v___x_919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_919_, 0, v___x_908_);
lean_ctor_set(v___x_919_, 1, v___x_918_);
lean_inc_ref(v___x_919_);
v___x_920_ = l_Lean_mkConst(v___x_917_, v___x_919_);
v___x_921_ = l_Lean_mkApp3(v___x_920_, v_scalar_895_, v_type_894_, v_type_894_);
v_toPure_922_ = lean_ctor_get(v_toApplicative_897_, 1);
lean_inc(v_toPure_922_);
lean_dec_ref(v_toApplicative_897_);
v___f_923_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_923_, 0, v___x_916_);
lean_closure_set(v___f_923_, 1, v___x_919_);
lean_closure_set(v___f_923_, 2, v_scalar_895_);
lean_closure_set(v___f_923_, 3, v_type_894_);
lean_closure_set(v___f_923_, 4, v_canonExpr_902_);
v___f_924_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_924_, 0, v___f_923_);
v___x_925_ = lean_apply_1(v_synthInstance_x3f_903_, v___x_921_);
lean_inc_ref(v___f_924_);
lean_inc(v_toBind_898_);
v___f_926_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__4), 8, 7);
lean_closure_set(v___f_926_, 0, v_toPure_922_);
lean_closure_set(v___f_926_, 1, v_inst_x27_915_);
lean_closure_set(v___f_926_, 2, v_toBind_898_);
lean_closure_set(v___f_926_, 3, v___f_924_);
lean_closure_set(v___f_926_, 4, v___f_924_);
lean_closure_set(v___f_926_, 5, v___x_916_);
lean_closure_set(v___f_926_, 6, v_inst_890_);
v___x_927_ = lean_apply_4(v_toBind_898_, lean_box(0), lean_box(0), v___x_925_, v___f_926_);
return v___x_927_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn(lean_object* v_m_932_, lean_object* v_inst_933_, lean_object* v_inst_934_, lean_object* v_inst_935_, lean_object* v_u_936_, lean_object* v_type_937_, lean_object* v_scalar_938_, lean_object* v_expectedSMulInst_939_){
_start:
{
lean_object* v___x_940_; 
v___x_940_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_933_, v_inst_934_, v_inst_935_, v_u_936_, v_type_937_, v_scalar_938_, v_expectedSMulInst_939_);
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0(lean_object* v_subFn_941_, lean_object* v_negFn_942_, lean_object* v___x_943_, lean_object* v_type_944_, lean_object* v_u_945_, uint8_t v_integers_946_, lean_object* v_inst_947_, lean_object* v_addFn_948_, lean_object* v_natSMulFn_949_, lean_object* v_zeroNum_950_, lean_object* v_zeroFn_951_, lean_object* v_toPure_952_, lean_object* v_intSMulFn_953_){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_954_, 0, v_subFn_941_);
v___x_955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_955_, 0, v_negFn_942_);
v___x_956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_956_, 0, v_intSMulFn_953_);
v___x_957_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v___x_957_, 0, v___x_943_);
lean_ctor_set(v___x_957_, 1, v_type_944_);
lean_ctor_set(v___x_957_, 2, v_u_945_);
lean_ctor_set(v___x_957_, 3, v_inst_947_);
lean_ctor_set(v___x_957_, 4, v_addFn_948_);
lean_ctor_set(v___x_957_, 5, v_natSMulFn_949_);
lean_ctor_set(v___x_957_, 6, v_zeroNum_950_);
lean_ctor_set(v___x_957_, 7, v_zeroFn_951_);
lean_ctor_set(v___x_957_, 8, v___x_954_);
lean_ctor_set(v___x_957_, 9, v___x_955_);
lean_ctor_set(v___x_957_, 10, v___x_956_);
lean_ctor_set_uint8(v___x_957_, sizeof(void*)*11, v_integers_946_);
v___x_958_ = lean_apply_2(v_toPure_952_, lean_box(0), v___x_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0___boxed(lean_object* v_subFn_959_, lean_object* v_negFn_960_, lean_object* v___x_961_, lean_object* v_type_962_, lean_object* v_u_963_, lean_object* v_integers_964_, lean_object* v_inst_965_, lean_object* v_addFn_966_, lean_object* v_natSMulFn_967_, lean_object* v_zeroNum_968_, lean_object* v_zeroFn_969_, lean_object* v_toPure_970_, lean_object* v_intSMulFn_971_){
_start:
{
uint8_t v_integers_boxed_972_; lean_object* v_res_973_; 
v_integers_boxed_972_ = lean_unbox(v_integers_964_);
v_res_973_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0(v_subFn_959_, v_negFn_960_, v___x_961_, v_type_962_, v_u_963_, v_integers_boxed_972_, v_inst_965_, v_addFn_966_, v_natSMulFn_967_, v_zeroNum_968_, v_zeroFn_969_, v_toPure_970_, v_intSMulFn_971_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1(lean_object* v_subFn_975_, lean_object* v___x_976_, lean_object* v_type_977_, lean_object* v_u_978_, uint8_t v_integers_979_, lean_object* v_inst_980_, lean_object* v_addFn_981_, lean_object* v_natSMulFn_982_, lean_object* v_zeroNum_983_, lean_object* v_zeroFn_984_, lean_object* v_toPure_985_, lean_object* v___x_986_, lean_object* v___x_987_, lean_object* v___x_988_, lean_object* v___x_989_, lean_object* v_inst_990_, lean_object* v_inst_991_, lean_object* v_inst_992_, lean_object* v_toBind_993_, lean_object* v_negFn_994_){
_start:
{
lean_object* v___x_995_; lean_object* v___f_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_995_ = lean_box(v_integers_979_);
lean_inc_ref(v_inst_980_);
lean_inc(v_u_978_);
lean_inc_ref_n(v_type_977_, 2);
v___f_996_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0___boxed), 13, 12);
lean_closure_set(v___f_996_, 0, v_subFn_975_);
lean_closure_set(v___f_996_, 1, v_negFn_994_);
lean_closure_set(v___f_996_, 2, v___x_976_);
lean_closure_set(v___f_996_, 3, v_type_977_);
lean_closure_set(v___f_996_, 4, v_u_978_);
lean_closure_set(v___f_996_, 5, v___x_995_);
lean_closure_set(v___f_996_, 6, v_inst_980_);
lean_closure_set(v___f_996_, 7, v_addFn_981_);
lean_closure_set(v___f_996_, 8, v_natSMulFn_982_);
lean_closure_set(v___f_996_, 9, v_zeroNum_983_);
lean_closure_set(v___f_996_, 10, v_zeroFn_984_);
lean_closure_set(v___f_996_, 11, v_toPure_985_);
v___x_997_ = l_Lean_Int_mkType;
v___x_998_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___closed__0));
v___x_999_ = l_Lean_Name_mkStr4(v___x_986_, v___x_987_, v___x_988_, v___x_998_);
v___x_1000_ = l_Lean_mkConst(v___x_999_, v___x_989_);
v___x_1001_ = l_Lean_mkAppB(v___x_1000_, v_type_977_, v_inst_980_);
v___x_1002_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_990_, v_inst_991_, v_inst_992_, v_u_978_, v_type_977_, v___x_997_, v___x_1001_);
v___x_1003_ = lean_apply_4(v_toBind_993_, lean_box(0), lean_box(0), v___x_1002_, v___f_996_);
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___boxed(lean_object** _args){
lean_object* v_subFn_1004_ = _args[0];
lean_object* v___x_1005_ = _args[1];
lean_object* v_type_1006_ = _args[2];
lean_object* v_u_1007_ = _args[3];
lean_object* v_integers_1008_ = _args[4];
lean_object* v_inst_1009_ = _args[5];
lean_object* v_addFn_1010_ = _args[6];
lean_object* v_natSMulFn_1011_ = _args[7];
lean_object* v_zeroNum_1012_ = _args[8];
lean_object* v_zeroFn_1013_ = _args[9];
lean_object* v_toPure_1014_ = _args[10];
lean_object* v___x_1015_ = _args[11];
lean_object* v___x_1016_ = _args[12];
lean_object* v___x_1017_ = _args[13];
lean_object* v___x_1018_ = _args[14];
lean_object* v_inst_1019_ = _args[15];
lean_object* v_inst_1020_ = _args[16];
lean_object* v_inst_1021_ = _args[17];
lean_object* v_toBind_1022_ = _args[18];
lean_object* v_negFn_1023_ = _args[19];
_start:
{
uint8_t v_integers_boxed_1024_; lean_object* v_res_1025_; 
v_integers_boxed_1024_ = lean_unbox(v_integers_1008_);
v_res_1025_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1(v_subFn_1004_, v___x_1005_, v_type_1006_, v_u_1007_, v_integers_boxed_1024_, v_inst_1009_, v_addFn_1010_, v_natSMulFn_1011_, v_zeroNum_1012_, v_zeroFn_1013_, v_toPure_1014_, v___x_1015_, v___x_1016_, v___x_1017_, v___x_1018_, v_inst_1019_, v_inst_1020_, v_inst_1021_, v_toBind_1022_, v_negFn_1023_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2(lean_object* v___x_1034_, lean_object* v_type_1035_, lean_object* v_u_1036_, uint8_t v_integers_1037_, lean_object* v_inst_1038_, lean_object* v_addFn_1039_, lean_object* v_natSMulFn_1040_, lean_object* v_zeroNum_1041_, lean_object* v_zeroFn_1042_, lean_object* v_toPure_1043_, lean_object* v___x_1044_, lean_object* v___x_1045_, lean_object* v___x_1046_, lean_object* v___x_1047_, lean_object* v_inst_1048_, lean_object* v_inst_1049_, lean_object* v_inst_1050_, lean_object* v_toBind_1051_, lean_object* v___x_1052_, lean_object* v_group_1053_, lean_object* v_inst_1054_, lean_object* v_subFn_1055_){
_start:
{
lean_object* v___x_1056_; lean_object* v___f_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1056_ = lean_box(v_integers_1037_);
lean_inc(v_toBind_1051_);
lean_inc_ref(v_inst_1050_);
lean_inc_ref(v_inst_1049_);
lean_inc(v_inst_1048_);
lean_inc(v___x_1047_);
lean_inc_ref(v___x_1045_);
lean_inc_ref(v___x_1044_);
lean_inc(v_u_1036_);
lean_inc_ref_n(v_type_1035_, 2);
v___f_1057_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___boxed), 20, 19);
lean_closure_set(v___f_1057_, 0, v_subFn_1055_);
lean_closure_set(v___f_1057_, 1, v___x_1034_);
lean_closure_set(v___f_1057_, 2, v_type_1035_);
lean_closure_set(v___f_1057_, 3, v_u_1036_);
lean_closure_set(v___f_1057_, 4, v___x_1056_);
lean_closure_set(v___f_1057_, 5, v_inst_1038_);
lean_closure_set(v___f_1057_, 6, v_addFn_1039_);
lean_closure_set(v___f_1057_, 7, v_natSMulFn_1040_);
lean_closure_set(v___f_1057_, 8, v_zeroNum_1041_);
lean_closure_set(v___f_1057_, 9, v_zeroFn_1042_);
lean_closure_set(v___f_1057_, 10, v_toPure_1043_);
lean_closure_set(v___f_1057_, 11, v___x_1044_);
lean_closure_set(v___f_1057_, 12, v___x_1045_);
lean_closure_set(v___f_1057_, 13, v___x_1046_);
lean_closure_set(v___f_1057_, 14, v___x_1047_);
lean_closure_set(v___f_1057_, 15, v_inst_1048_);
lean_closure_set(v___f_1057_, 16, v_inst_1049_);
lean_closure_set(v___f_1057_, 17, v_inst_1050_);
lean_closure_set(v___f_1057_, 18, v_toBind_1051_);
v___x_1058_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1));
v___x_1059_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3));
v___x_1060_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__4));
v___x_1061_ = l_Lean_Name_mkStr4(v___x_1044_, v___x_1045_, v___x_1052_, v___x_1060_);
v___x_1062_ = l_Lean_mkConst(v___x_1061_, v___x_1047_);
v___x_1063_ = l_Lean_mkAppB(v___x_1062_, v_type_1035_, v_group_1053_);
v___x_1064_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_1048_, v_inst_1054_, v_inst_1049_, v_inst_1050_, v_type_1035_, v_u_1036_, v___x_1058_, v___x_1059_, v___x_1063_);
v___x_1065_ = lean_apply_4(v_toBind_1051_, lean_box(0), lean_box(0), v___x_1064_, v___f_1057_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_1066_ = _args[0];
lean_object* v_type_1067_ = _args[1];
lean_object* v_u_1068_ = _args[2];
lean_object* v_integers_1069_ = _args[3];
lean_object* v_inst_1070_ = _args[4];
lean_object* v_addFn_1071_ = _args[5];
lean_object* v_natSMulFn_1072_ = _args[6];
lean_object* v_zeroNum_1073_ = _args[7];
lean_object* v_zeroFn_1074_ = _args[8];
lean_object* v_toPure_1075_ = _args[9];
lean_object* v___x_1076_ = _args[10];
lean_object* v___x_1077_ = _args[11];
lean_object* v___x_1078_ = _args[12];
lean_object* v___x_1079_ = _args[13];
lean_object* v_inst_1080_ = _args[14];
lean_object* v_inst_1081_ = _args[15];
lean_object* v_inst_1082_ = _args[16];
lean_object* v_toBind_1083_ = _args[17];
lean_object* v___x_1084_ = _args[18];
lean_object* v_group_1085_ = _args[19];
lean_object* v_inst_1086_ = _args[20];
lean_object* v_subFn_1087_ = _args[21];
_start:
{
uint8_t v_integers_boxed_1088_; lean_object* v_res_1089_; 
v_integers_boxed_1088_ = lean_unbox(v_integers_1069_);
v_res_1089_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2(v___x_1066_, v_type_1067_, v_u_1068_, v_integers_boxed_1088_, v_inst_1070_, v_addFn_1071_, v_natSMulFn_1072_, v_zeroNum_1073_, v_zeroFn_1074_, v_toPure_1075_, v___x_1076_, v___x_1077_, v___x_1078_, v___x_1079_, v_inst_1080_, v_inst_1081_, v_inst_1082_, v_toBind_1083_, v___x_1084_, v_group_1085_, v_inst_1086_, v_subFn_1087_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3(lean_object* v___x_1104_, lean_object* v_type_1105_, lean_object* v_u_1106_, uint8_t v_integers_1107_, lean_object* v_inst_1108_, lean_object* v_addFn_1109_, lean_object* v_natSMulFn_1110_, lean_object* v_zeroFn_1111_, lean_object* v_toPure_1112_, lean_object* v___x_1113_, lean_object* v___x_1114_, lean_object* v___x_1115_, lean_object* v_inst_1116_, lean_object* v_inst_1117_, lean_object* v_inst_1118_, lean_object* v_toBind_1119_, lean_object* v_inst_1120_, lean_object* v_zeroNum_1121_){
_start:
{
lean_object* v___x_1122_; lean_object* v_mod_1123_; 
v___x_1122_ = lean_box(0);
lean_inc_ref(v_zeroFn_1111_);
lean_inc_ref(v_zeroNum_1121_);
lean_inc_ref(v_natSMulFn_1110_);
lean_inc_ref(v_addFn_1109_);
lean_inc_ref(v_inst_1108_);
lean_inc(v_u_1106_);
lean_inc_ref(v_type_1105_);
lean_inc(v___x_1104_);
v_mod_1123_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v_mod_1123_, 0, v___x_1104_);
lean_ctor_set(v_mod_1123_, 1, v_type_1105_);
lean_ctor_set(v_mod_1123_, 2, v_u_1106_);
lean_ctor_set(v_mod_1123_, 3, v_inst_1108_);
lean_ctor_set(v_mod_1123_, 4, v_addFn_1109_);
lean_ctor_set(v_mod_1123_, 5, v_natSMulFn_1110_);
lean_ctor_set(v_mod_1123_, 6, v_zeroNum_1121_);
lean_ctor_set(v_mod_1123_, 7, v_zeroFn_1111_);
lean_ctor_set(v_mod_1123_, 8, v___x_1122_);
lean_ctor_set(v_mod_1123_, 9, v___x_1122_);
lean_ctor_set(v_mod_1123_, 10, v___x_1122_);
lean_ctor_set_uint8(v_mod_1123_, sizeof(void*)*11, v_integers_1107_);
if (v_integers_1107_ == 0)
{
lean_object* v___x_1124_; 
lean_dec_ref(v_zeroNum_1121_);
lean_dec_ref(v_inst_1120_);
lean_dec(v_toBind_1119_);
lean_dec_ref(v_inst_1118_);
lean_dec_ref(v_inst_1117_);
lean_dec(v_inst_1116_);
lean_dec(v___x_1115_);
lean_dec_ref(v___x_1114_);
lean_dec_ref(v___x_1113_);
lean_dec_ref(v_zeroFn_1111_);
lean_dec_ref(v_natSMulFn_1110_);
lean_dec_ref(v_addFn_1109_);
lean_dec_ref(v_inst_1108_);
lean_dec(v_u_1106_);
lean_dec_ref(v_type_1105_);
lean_dec(v___x_1104_);
v___x_1124_ = lean_apply_2(v_toPure_1112_, lean_box(0), v_mod_1123_);
return v___x_1124_;
}
else
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v_group_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___f_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; 
lean_dec_ref_known(v_mod_1123_, 11);
v___x_1125_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__0));
v___x_1126_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__1));
lean_inc_ref_n(v___x_1114_, 2);
lean_inc_ref_n(v___x_1113_, 2);
v___x_1127_ = l_Lean_Name_mkStr4(v___x_1113_, v___x_1114_, v___x_1125_, v___x_1126_);
lean_inc_n(v___x_1115_, 3);
v___x_1128_ = l_Lean_mkConst(v___x_1127_, v___x_1115_);
lean_inc_ref(v_inst_1108_);
lean_inc_ref_n(v_type_1105_, 4);
v_group_1129_ = l_Lean_mkAppB(v___x_1128_, v_type_1105_, v_inst_1108_);
v___x_1130_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3));
v___x_1131_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5));
v___x_1132_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7));
v___x_1133_ = l_Lean_mkConst(v___x_1132_, v___x_1115_);
v___x_1134_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__8));
v___x_1135_ = lean_box(v_integers_1107_);
lean_inc_ref(v_inst_1120_);
lean_inc_ref(v_group_1129_);
lean_inc(v_toBind_1119_);
lean_inc_ref(v_inst_1118_);
lean_inc_ref(v_inst_1117_);
lean_inc(v_inst_1116_);
lean_inc(v_u_1106_);
v___f_1136_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___boxed), 22, 21);
lean_closure_set(v___f_1136_, 0, v___x_1104_);
lean_closure_set(v___f_1136_, 1, v_type_1105_);
lean_closure_set(v___f_1136_, 2, v_u_1106_);
lean_closure_set(v___f_1136_, 3, v___x_1135_);
lean_closure_set(v___f_1136_, 4, v_inst_1108_);
lean_closure_set(v___f_1136_, 5, v_addFn_1109_);
lean_closure_set(v___f_1136_, 6, v_natSMulFn_1110_);
lean_closure_set(v___f_1136_, 7, v_zeroNum_1121_);
lean_closure_set(v___f_1136_, 8, v_zeroFn_1111_);
lean_closure_set(v___f_1136_, 9, v_toPure_1112_);
lean_closure_set(v___f_1136_, 10, v___x_1113_);
lean_closure_set(v___f_1136_, 11, v___x_1114_);
lean_closure_set(v___f_1136_, 12, v___x_1125_);
lean_closure_set(v___f_1136_, 13, v___x_1115_);
lean_closure_set(v___f_1136_, 14, v_inst_1116_);
lean_closure_set(v___f_1136_, 15, v_inst_1117_);
lean_closure_set(v___f_1136_, 16, v_inst_1118_);
lean_closure_set(v___f_1136_, 17, v_toBind_1119_);
lean_closure_set(v___f_1136_, 18, v___x_1134_);
lean_closure_set(v___f_1136_, 19, v_group_1129_);
lean_closure_set(v___f_1136_, 20, v_inst_1120_);
v___x_1137_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__9));
v___x_1138_ = l_Lean_Name_mkStr4(v___x_1113_, v___x_1114_, v___x_1134_, v___x_1137_);
v___x_1139_ = l_Lean_mkConst(v___x_1138_, v___x_1115_);
v___x_1140_ = l_Lean_mkAppB(v___x_1139_, v_type_1105_, v_group_1129_);
v___x_1141_ = l_Lean_mkAppB(v___x_1133_, v_type_1105_, v___x_1140_);
v___x_1142_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1116_, v_inst_1120_, v_inst_1117_, v_inst_1118_, v_type_1105_, v_u_1106_, v___x_1130_, v___x_1131_, v___x_1141_);
v___x_1143_ = lean_apply_4(v_toBind_1119_, lean_box(0), lean_box(0), v___x_1142_, v___f_1136_);
return v___x_1143_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_1144_ = _args[0];
lean_object* v_type_1145_ = _args[1];
lean_object* v_u_1146_ = _args[2];
lean_object* v_integers_1147_ = _args[3];
lean_object* v_inst_1148_ = _args[4];
lean_object* v_addFn_1149_ = _args[5];
lean_object* v_natSMulFn_1150_ = _args[6];
lean_object* v_zeroFn_1151_ = _args[7];
lean_object* v_toPure_1152_ = _args[8];
lean_object* v___x_1153_ = _args[9];
lean_object* v___x_1154_ = _args[10];
lean_object* v___x_1155_ = _args[11];
lean_object* v_inst_1156_ = _args[12];
lean_object* v_inst_1157_ = _args[13];
lean_object* v_inst_1158_ = _args[14];
lean_object* v_toBind_1159_ = _args[15];
lean_object* v_inst_1160_ = _args[16];
lean_object* v_zeroNum_1161_ = _args[17];
_start:
{
uint8_t v_integers_boxed_1162_; lean_object* v_res_1163_; 
v_integers_boxed_1162_ = lean_unbox(v_integers_1147_);
v_res_1163_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3(v___x_1144_, v_type_1145_, v_u_1146_, v_integers_boxed_1162_, v_inst_1148_, v_addFn_1149_, v_natSMulFn_1150_, v_zeroFn_1151_, v_toPure_1152_, v___x_1153_, v___x_1154_, v___x_1155_, v_inst_1156_, v_inst_1157_, v_inst_1158_, v_toBind_1159_, v_inst_1160_, v_zeroNum_1161_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4(lean_object* v___x_1165_, lean_object* v___x_1166_, lean_object* v_type_1167_, lean_object* v___x_1168_, lean_object* v_canonExpr_1169_, lean_object* v_toBind_1170_, lean_object* v___f_1171_, lean_object* v_ofNatInst_1172_){
_start:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1173_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0));
v___x_1174_ = l_Lean_Name_mkStr2(v___x_1165_, v___x_1173_);
v___x_1175_ = l_Lean_mkConst(v___x_1174_, v___x_1166_);
v___x_1176_ = l_Lean_mkApp3(v___x_1175_, v_type_1167_, v___x_1168_, v_ofNatInst_1172_);
v___x_1177_ = lean_apply_1(v_canonExpr_1169_, v___x_1176_);
v___x_1178_ = lean_apply_4(v_toBind_1170_, lean_box(0), lean_box(0), v___x_1177_, v___f_1171_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__5(lean_object* v___f_1179_, lean_object* v_ofNatInst_1180_){
_start:
{
lean_object* v___x_1181_; 
v___x_1181_ = lean_apply_1(v___f_1179_, v_ofNatInst_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__8(lean_object* v_toPure_1182_, lean_object* v_ofNatInst_x27_1183_, lean_object* v_toBind_1184_, lean_object* v___f_1185_, lean_object* v___f_1186_, lean_object* v___x_1187_, lean_object* v_inst_1188_, lean_object* v_____do__lift_1189_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1189_))
{
lean_object* v_val_1192_; lean_object* v___f_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; 
lean_dec(v___f_1185_);
v_val_1192_ = lean_ctor_get(v_____do__lift_1189_, 0);
lean_inc_n(v_val_1192_, 2);
lean_dec_ref_known(v_____do__lift_1189_, 1);
lean_inc(v_toBind_1184_);
v___f_1193_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1193_, 0, v_toPure_1182_);
lean_closure_set(v___f_1193_, 1, v_val_1192_);
lean_closure_set(v___f_1193_, 2, v_toBind_1184_);
lean_closure_set(v___f_1193_, 3, v___f_1186_);
v___x_1194_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0));
v___x_1195_ = l_Lean_Name_mkStr2(v___x_1187_, v___x_1194_);
v___x_1196_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_1196_, 0, v___x_1195_);
lean_closure_set(v___x_1196_, 1, v_val_1192_);
lean_closure_set(v___x_1196_, 2, v_ofNatInst_x27_1183_);
v___x_1197_ = lean_apply_2(v_inst_1188_, lean_box(0), v___x_1196_);
v___x_1198_ = lean_apply_4(v_toBind_1184_, lean_box(0), lean_box(0), v___x_1197_, v___f_1193_);
return v___x_1198_;
}
else
{
lean_object* v___x_1190_; lean_object* v___x_1191_; 
lean_dec(v_inst_1188_);
lean_dec_ref(v___x_1187_);
lean_dec(v___f_1186_);
v___x_1190_ = lean_apply_2(v_toPure_1182_, lean_box(0), v_ofNatInst_x27_1183_);
v___x_1191_ = lean_apply_4(v_toBind_1184_, lean_box(0), lean_box(0), v___x_1190_, v___f_1185_);
return v___x_1191_;
}
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3(void){
_start:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; 
v___x_1203_ = lean_unsigned_to_nat(0u);
v___x_1204_ = l_Lean_mkRawNatLit(v___x_1203_);
return v___x_1204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6(lean_object* v___x_1205_, lean_object* v___x_1206_, lean_object* v_type_1207_, lean_object* v_zeroInst_1208_, lean_object* v_u_1209_, uint8_t v_integers_1210_, lean_object* v_inst_1211_, lean_object* v_addFn_1212_, lean_object* v_natSMulFn_1213_, lean_object* v_toPure_1214_, lean_object* v___x_1215_, lean_object* v___x_1216_, lean_object* v_inst_1217_, lean_object* v_inst_1218_, lean_object* v_inst_1219_, lean_object* v_toBind_1220_, lean_object* v_inst_1221_, lean_object* v_canonExpr_1222_, lean_object* v_synthInstance_x3f_1223_, lean_object* v_zeroFn_1224_){
_start:
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v_ofNatInst_x27_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___f_1234_; lean_object* v___x_1235_; lean_object* v___f_1236_; lean_object* v___f_1237_; lean_object* v___f_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1225_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__0));
v___x_1226_ = l_Lean_Name_mkStr2(v___x_1205_, v___x_1225_);
lean_inc_n(v___x_1206_, 3);
v___x_1227_ = l_Lean_mkConst(v___x_1226_, v___x_1206_);
lean_inc_ref_n(v_type_1207_, 3);
v_ofNatInst_x27_1228_ = l_Lean_mkAppB(v___x_1227_, v_type_1207_, v_zeroInst_1208_);
v___x_1229_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__1));
v___x_1230_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__2));
v___x_1231_ = l_Lean_mkConst(v___x_1230_, v___x_1206_);
v___x_1232_ = lean_unsigned_to_nat(0u);
v___x_1233_ = lean_box(v_integers_1210_);
lean_inc_n(v_toBind_1220_, 3);
lean_inc(v_inst_1217_);
lean_inc(v_toPure_1214_);
v___f_1234_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_1234_, 0, v___x_1232_);
lean_closure_set(v___f_1234_, 1, v_type_1207_);
lean_closure_set(v___f_1234_, 2, v_u_1209_);
lean_closure_set(v___f_1234_, 3, v___x_1233_);
lean_closure_set(v___f_1234_, 4, v_inst_1211_);
lean_closure_set(v___f_1234_, 5, v_addFn_1212_);
lean_closure_set(v___f_1234_, 6, v_natSMulFn_1213_);
lean_closure_set(v___f_1234_, 7, v_zeroFn_1224_);
lean_closure_set(v___f_1234_, 8, v_toPure_1214_);
lean_closure_set(v___f_1234_, 9, v___x_1215_);
lean_closure_set(v___f_1234_, 10, v___x_1216_);
lean_closure_set(v___f_1234_, 11, v___x_1206_);
lean_closure_set(v___f_1234_, 12, v_inst_1217_);
lean_closure_set(v___f_1234_, 13, v_inst_1218_);
lean_closure_set(v___f_1234_, 14, v_inst_1219_);
lean_closure_set(v___f_1234_, 15, v_toBind_1220_);
lean_closure_set(v___f_1234_, 16, v_inst_1221_);
v___x_1235_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3, &l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3_once, _init_l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3);
v___f_1236_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4), 8, 7);
lean_closure_set(v___f_1236_, 0, v___x_1229_);
lean_closure_set(v___f_1236_, 1, v___x_1206_);
lean_closure_set(v___f_1236_, 2, v_type_1207_);
lean_closure_set(v___f_1236_, 3, v___x_1235_);
lean_closure_set(v___f_1236_, 4, v_canonExpr_1222_);
lean_closure_set(v___f_1236_, 5, v_toBind_1220_);
lean_closure_set(v___f_1236_, 6, v___f_1234_);
v___f_1237_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1237_, 0, v___f_1236_);
lean_inc_ref(v___f_1237_);
v___f_1238_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__8), 8, 7);
lean_closure_set(v___f_1238_, 0, v_toPure_1214_);
lean_closure_set(v___f_1238_, 1, v_ofNatInst_x27_1228_);
lean_closure_set(v___f_1238_, 2, v_toBind_1220_);
lean_closure_set(v___f_1238_, 3, v___f_1237_);
lean_closure_set(v___f_1238_, 4, v___f_1237_);
lean_closure_set(v___f_1238_, 5, v___x_1229_);
lean_closure_set(v___f_1238_, 6, v_inst_1217_);
v___x_1239_ = l_Lean_mkAppB(v___x_1231_, v_type_1207_, v___x_1235_);
v___x_1240_ = lean_apply_1(v_synthInstance_x3f_1223_, v___x_1239_);
v___x_1241_ = lean_apply_4(v_toBind_1220_, lean_box(0), lean_box(0), v___x_1240_, v___f_1238_);
return v___x_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___boxed(lean_object** _args){
lean_object* v___x_1242_ = _args[0];
lean_object* v___x_1243_ = _args[1];
lean_object* v_type_1244_ = _args[2];
lean_object* v_zeroInst_1245_ = _args[3];
lean_object* v_u_1246_ = _args[4];
lean_object* v_integers_1247_ = _args[5];
lean_object* v_inst_1248_ = _args[6];
lean_object* v_addFn_1249_ = _args[7];
lean_object* v_natSMulFn_1250_ = _args[8];
lean_object* v_toPure_1251_ = _args[9];
lean_object* v___x_1252_ = _args[10];
lean_object* v___x_1253_ = _args[11];
lean_object* v_inst_1254_ = _args[12];
lean_object* v_inst_1255_ = _args[13];
lean_object* v_inst_1256_ = _args[14];
lean_object* v_toBind_1257_ = _args[15];
lean_object* v_inst_1258_ = _args[16];
lean_object* v_canonExpr_1259_ = _args[17];
lean_object* v_synthInstance_x3f_1260_ = _args[18];
lean_object* v_zeroFn_1261_ = _args[19];
_start:
{
uint8_t v_integers_boxed_1262_; lean_object* v_res_1263_; 
v_integers_boxed_1262_ = lean_unbox(v_integers_1247_);
v_res_1263_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6(v___x_1242_, v___x_1243_, v_type_1244_, v_zeroInst_1245_, v_u_1246_, v_integers_boxed_1262_, v_inst_1248_, v_addFn_1249_, v_natSMulFn_1250_, v_toPure_1251_, v___x_1252_, v___x_1253_, v_inst_1254_, v_inst_1255_, v_inst_1256_, v_toBind_1257_, v_inst_1258_, v_canonExpr_1259_, v_synthInstance_x3f_1260_, v_zeroFn_1261_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7(lean_object* v___x_1265_, lean_object* v___x_1266_, lean_object* v_type_1267_, lean_object* v_u_1268_, uint8_t v_integers_1269_, lean_object* v_inst_1270_, lean_object* v_addFn_1271_, lean_object* v_natSMulFn_1272_, lean_object* v_toPure_1273_, lean_object* v___x_1274_, lean_object* v___x_1275_, lean_object* v_inst_1276_, lean_object* v_inst_1277_, lean_object* v_inst_1278_, lean_object* v_toBind_1279_, lean_object* v_inst_1280_, lean_object* v_canonExpr_1281_, lean_object* v_synthInstance_x3f_1282_, lean_object* v_zeroInst_1283_){
_start:
{
lean_object* v___x_1284_; lean_object* v___f_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1284_ = lean_box(v_integers_1269_);
lean_inc(v_canonExpr_1281_);
lean_inc(v_toBind_1279_);
lean_inc_ref(v_zeroInst_1283_);
lean_inc_ref(v_type_1267_);
lean_inc(v___x_1266_);
lean_inc_ref(v___x_1265_);
v___f_1285_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___boxed), 20, 19);
lean_closure_set(v___f_1285_, 0, v___x_1265_);
lean_closure_set(v___f_1285_, 1, v___x_1266_);
lean_closure_set(v___f_1285_, 2, v_type_1267_);
lean_closure_set(v___f_1285_, 3, v_zeroInst_1283_);
lean_closure_set(v___f_1285_, 4, v_u_1268_);
lean_closure_set(v___f_1285_, 5, v___x_1284_);
lean_closure_set(v___f_1285_, 6, v_inst_1270_);
lean_closure_set(v___f_1285_, 7, v_addFn_1271_);
lean_closure_set(v___f_1285_, 8, v_natSMulFn_1272_);
lean_closure_set(v___f_1285_, 9, v_toPure_1273_);
lean_closure_set(v___f_1285_, 10, v___x_1274_);
lean_closure_set(v___f_1285_, 11, v___x_1275_);
lean_closure_set(v___f_1285_, 12, v_inst_1276_);
lean_closure_set(v___f_1285_, 13, v_inst_1277_);
lean_closure_set(v___f_1285_, 14, v_inst_1278_);
lean_closure_set(v___f_1285_, 15, v_toBind_1279_);
lean_closure_set(v___f_1285_, 16, v_inst_1280_);
lean_closure_set(v___f_1285_, 17, v_canonExpr_1281_);
lean_closure_set(v___f_1285_, 18, v_synthInstance_x3f_1282_);
v___x_1286_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0));
v___x_1287_ = l_Lean_Name_mkStr2(v___x_1265_, v___x_1286_);
v___x_1288_ = l_Lean_mkConst(v___x_1287_, v___x_1266_);
v___x_1289_ = l_Lean_mkAppB(v___x_1288_, v_type_1267_, v_zeroInst_1283_);
v___x_1290_ = lean_apply_1(v_canonExpr_1281_, v___x_1289_);
v___x_1291_ = lean_apply_4(v_toBind_1279_, lean_box(0), lean_box(0), v___x_1290_, v___f_1285_);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___boxed(lean_object** _args){
lean_object* v___x_1292_ = _args[0];
lean_object* v___x_1293_ = _args[1];
lean_object* v_type_1294_ = _args[2];
lean_object* v_u_1295_ = _args[3];
lean_object* v_integers_1296_ = _args[4];
lean_object* v_inst_1297_ = _args[5];
lean_object* v_addFn_1298_ = _args[6];
lean_object* v_natSMulFn_1299_ = _args[7];
lean_object* v_toPure_1300_ = _args[8];
lean_object* v___x_1301_ = _args[9];
lean_object* v___x_1302_ = _args[10];
lean_object* v_inst_1303_ = _args[11];
lean_object* v_inst_1304_ = _args[12];
lean_object* v_inst_1305_ = _args[13];
lean_object* v_toBind_1306_ = _args[14];
lean_object* v_inst_1307_ = _args[15];
lean_object* v_canonExpr_1308_ = _args[16];
lean_object* v_synthInstance_x3f_1309_ = _args[17];
lean_object* v_zeroInst_1310_ = _args[18];
_start:
{
uint8_t v_integers_boxed_1311_; lean_object* v_res_1312_; 
v_integers_boxed_1311_ = lean_unbox(v_integers_1296_);
v_res_1312_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7(v___x_1292_, v___x_1293_, v_type_1294_, v_u_1295_, v_integers_boxed_1311_, v_inst_1297_, v_addFn_1298_, v_natSMulFn_1299_, v_toPure_1300_, v___x_1301_, v___x_1302_, v_inst_1303_, v_inst_1304_, v_inst_1305_, v_toBind_1306_, v_inst_1307_, v_canonExpr_1308_, v_synthInstance_x3f_1309_, v_zeroInst_1310_);
return v_res_1312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__9(lean_object* v___f_1313_, lean_object* v_zeroInst_1314_){
_start:
{
lean_object* v___x_1315_; 
v___x_1315_ = lean_apply_1(v___f_1313_, v_zeroInst_1314_);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__12(lean_object* v_toPure_1316_, lean_object* v_zeroInst_x27_1317_, lean_object* v_toBind_1318_, lean_object* v___f_1319_, lean_object* v___f_1320_, lean_object* v___x_1321_, lean_object* v_inst_1322_, lean_object* v_____do__lift_1323_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1323_))
{
lean_object* v_val_1326_; lean_object* v___f_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
lean_dec(v___f_1319_);
v_val_1326_ = lean_ctor_get(v_____do__lift_1323_, 0);
lean_inc_n(v_val_1326_, 2);
lean_dec_ref_known(v_____do__lift_1323_, 1);
lean_inc(v_toBind_1318_);
v___f_1327_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1327_, 0, v_toPure_1316_);
lean_closure_set(v___f_1327_, 1, v_val_1326_);
lean_closure_set(v___f_1327_, 2, v_toBind_1318_);
lean_closure_set(v___f_1327_, 3, v___f_1320_);
v___x_1328_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0));
v___x_1329_ = l_Lean_Name_mkStr2(v___x_1321_, v___x_1328_);
v___x_1330_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_1330_, 0, v___x_1329_);
lean_closure_set(v___x_1330_, 1, v_val_1326_);
lean_closure_set(v___x_1330_, 2, v_zeroInst_x27_1317_);
v___x_1331_ = lean_apply_2(v_inst_1322_, lean_box(0), v___x_1330_);
v___x_1332_ = lean_apply_4(v_toBind_1318_, lean_box(0), lean_box(0), v___x_1331_, v___f_1327_);
return v___x_1332_;
}
else
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
lean_dec(v_inst_1322_);
lean_dec_ref(v___x_1321_);
lean_dec(v___f_1320_);
v___x_1324_ = lean_apply_2(v_toPure_1316_, lean_box(0), v_zeroInst_x27_1317_);
v___x_1325_ = lean_apply_4(v_toBind_1318_, lean_box(0), lean_box(0), v___x_1324_, v___f_1319_);
return v___x_1325_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10(lean_object* v_inst_1337_, lean_object* v___x_1338_, lean_object* v___x_1339_, lean_object* v___x_1340_, lean_object* v___x_1341_, lean_object* v_type_1342_, lean_object* v_monoid_1343_, lean_object* v_u_1344_, uint8_t v_integers_1345_, lean_object* v_inst_1346_, lean_object* v_addFn_1347_, lean_object* v_toPure_1348_, lean_object* v_inst_1349_, lean_object* v_inst_1350_, lean_object* v_toBind_1351_, lean_object* v_inst_1352_, lean_object* v_natSMulFn_1353_){
_start:
{
lean_object* v_canonExpr_1354_; lean_object* v_synthInstance_x3f_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v_zeroInst_x27_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___f_1362_; lean_object* v___f_1363_; lean_object* v___f_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; 
v_canonExpr_1354_ = lean_ctor_get(v_inst_1337_, 0);
lean_inc(v_canonExpr_1354_);
v_synthInstance_x3f_1355_ = lean_ctor_get(v_inst_1337_, 1);
lean_inc_n(v_synthInstance_x3f_1355_, 2);
v___x_1356_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__0));
lean_inc_ref(v___x_1339_);
lean_inc_ref(v___x_1338_);
v___x_1357_ = l_Lean_Name_mkStr4(v___x_1338_, v___x_1339_, v___x_1340_, v___x_1356_);
lean_inc_n(v___x_1341_, 2);
v___x_1358_ = l_Lean_mkConst(v___x_1357_, v___x_1341_);
lean_inc_ref_n(v_type_1342_, 2);
v_zeroInst_x27_1359_ = l_Lean_mkAppB(v___x_1358_, v_type_1342_, v_monoid_1343_);
v___x_1360_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__1));
v___x_1361_ = lean_box(v_integers_1345_);
lean_inc_n(v_toBind_1351_, 2);
lean_inc(v_inst_1349_);
lean_inc(v_toPure_1348_);
v___f_1362_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___boxed), 19, 18);
lean_closure_set(v___f_1362_, 0, v___x_1360_);
lean_closure_set(v___f_1362_, 1, v___x_1341_);
lean_closure_set(v___f_1362_, 2, v_type_1342_);
lean_closure_set(v___f_1362_, 3, v_u_1344_);
lean_closure_set(v___f_1362_, 4, v___x_1361_);
lean_closure_set(v___f_1362_, 5, v_inst_1346_);
lean_closure_set(v___f_1362_, 6, v_addFn_1347_);
lean_closure_set(v___f_1362_, 7, v_natSMulFn_1353_);
lean_closure_set(v___f_1362_, 8, v_toPure_1348_);
lean_closure_set(v___f_1362_, 9, v___x_1338_);
lean_closure_set(v___f_1362_, 10, v___x_1339_);
lean_closure_set(v___f_1362_, 11, v_inst_1349_);
lean_closure_set(v___f_1362_, 12, v_inst_1350_);
lean_closure_set(v___f_1362_, 13, v_inst_1337_);
lean_closure_set(v___f_1362_, 14, v_toBind_1351_);
lean_closure_set(v___f_1362_, 15, v_inst_1352_);
lean_closure_set(v___f_1362_, 16, v_canonExpr_1354_);
lean_closure_set(v___f_1362_, 17, v_synthInstance_x3f_1355_);
v___f_1363_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__9), 2, 1);
lean_closure_set(v___f_1363_, 0, v___f_1362_);
lean_inc_ref(v___f_1363_);
v___f_1364_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__12), 8, 7);
lean_closure_set(v___f_1364_, 0, v_toPure_1348_);
lean_closure_set(v___f_1364_, 1, v_zeroInst_x27_1359_);
lean_closure_set(v___f_1364_, 2, v_toBind_1351_);
lean_closure_set(v___f_1364_, 3, v___f_1363_);
lean_closure_set(v___f_1364_, 4, v___f_1363_);
lean_closure_set(v___f_1364_, 5, v___x_1360_);
lean_closure_set(v___f_1364_, 6, v_inst_1349_);
v___x_1365_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__2));
v___x_1366_ = l_Lean_mkConst(v___x_1365_, v___x_1341_);
v___x_1367_ = l_Lean_Expr_app___override(v___x_1366_, v_type_1342_);
v___x_1368_ = lean_apply_1(v_synthInstance_x3f_1355_, v___x_1367_);
v___x_1369_ = lean_apply_4(v_toBind_1351_, lean_box(0), lean_box(0), v___x_1368_, v___f_1364_);
return v___x_1369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_inst_1370_ = _args[0];
lean_object* v___x_1371_ = _args[1];
lean_object* v___x_1372_ = _args[2];
lean_object* v___x_1373_ = _args[3];
lean_object* v___x_1374_ = _args[4];
lean_object* v_type_1375_ = _args[5];
lean_object* v_monoid_1376_ = _args[6];
lean_object* v_u_1377_ = _args[7];
lean_object* v_integers_1378_ = _args[8];
lean_object* v_inst_1379_ = _args[9];
lean_object* v_addFn_1380_ = _args[10];
lean_object* v_toPure_1381_ = _args[11];
lean_object* v_inst_1382_ = _args[12];
lean_object* v_inst_1383_ = _args[13];
lean_object* v_toBind_1384_ = _args[14];
lean_object* v_inst_1385_ = _args[15];
lean_object* v_natSMulFn_1386_ = _args[16];
_start:
{
uint8_t v_integers_boxed_1387_; lean_object* v_res_1388_; 
v_integers_boxed_1387_ = lean_unbox(v_integers_1378_);
v_res_1388_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10(v_inst_1370_, v___x_1371_, v___x_1372_, v___x_1373_, v___x_1374_, v_type_1375_, v_monoid_1376_, v_u_1377_, v_integers_boxed_1387_, v_inst_1379_, v_addFn_1380_, v_toPure_1381_, v_inst_1382_, v_inst_1383_, v_toBind_1384_, v_inst_1385_, v_natSMulFn_1386_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11(lean_object* v_inst_1390_, lean_object* v___x_1391_, lean_object* v___x_1392_, lean_object* v___x_1393_, lean_object* v___x_1394_, lean_object* v_type_1395_, lean_object* v_monoid_1396_, lean_object* v_u_1397_, uint8_t v_integers_1398_, lean_object* v_inst_1399_, lean_object* v_toPure_1400_, lean_object* v_inst_1401_, lean_object* v_inst_1402_, lean_object* v_toBind_1403_, lean_object* v_inst_1404_, lean_object* v___x_1405_, lean_object* v___y_1406_, lean_object* v_addFn_1407_){
_start:
{
lean_object* v___x_1408_; lean_object* v___f_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1408_ = lean_box(v_integers_1398_);
lean_inc(v_toBind_1403_);
lean_inc_ref(v_inst_1402_);
lean_inc(v_inst_1401_);
lean_inc(v_u_1397_);
lean_inc_ref_n(v_type_1395_, 2);
lean_inc(v___x_1394_);
lean_inc_ref(v___x_1392_);
lean_inc_ref(v___x_1391_);
lean_inc_ref(v_inst_1390_);
v___f_1409_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_1409_, 0, v_inst_1390_);
lean_closure_set(v___f_1409_, 1, v___x_1391_);
lean_closure_set(v___f_1409_, 2, v___x_1392_);
lean_closure_set(v___f_1409_, 3, v___x_1393_);
lean_closure_set(v___f_1409_, 4, v___x_1394_);
lean_closure_set(v___f_1409_, 5, v_type_1395_);
lean_closure_set(v___f_1409_, 6, v_monoid_1396_);
lean_closure_set(v___f_1409_, 7, v_u_1397_);
lean_closure_set(v___f_1409_, 8, v___x_1408_);
lean_closure_set(v___f_1409_, 9, v_inst_1399_);
lean_closure_set(v___f_1409_, 10, v_addFn_1407_);
lean_closure_set(v___f_1409_, 11, v_toPure_1400_);
lean_closure_set(v___f_1409_, 12, v_inst_1401_);
lean_closure_set(v___f_1409_, 13, v_inst_1402_);
lean_closure_set(v___f_1409_, 14, v_toBind_1403_);
lean_closure_set(v___f_1409_, 15, v_inst_1404_);
v___x_1410_ = l_Lean_Nat_mkType;
v___x_1411_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___closed__0));
v___x_1412_ = l_Lean_Name_mkStr4(v___x_1391_, v___x_1392_, v___x_1405_, v___x_1411_);
v___x_1413_ = l_Lean_mkConst(v___x_1412_, v___x_1394_);
v___x_1414_ = l_Lean_mkAppB(v___x_1413_, v_type_1395_, v___y_1406_);
v___x_1415_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1401_, v_inst_1402_, v_inst_1390_, v_u_1397_, v_type_1395_, v___x_1410_, v___x_1414_);
v___x_1416_ = lean_apply_4(v_toBind_1403_, lean_box(0), lean_box(0), v___x_1415_, v___f_1409_);
return v___x_1416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_inst_1417_ = _args[0];
lean_object* v___x_1418_ = _args[1];
lean_object* v___x_1419_ = _args[2];
lean_object* v___x_1420_ = _args[3];
lean_object* v___x_1421_ = _args[4];
lean_object* v_type_1422_ = _args[5];
lean_object* v_monoid_1423_ = _args[6];
lean_object* v_u_1424_ = _args[7];
lean_object* v_integers_1425_ = _args[8];
lean_object* v_inst_1426_ = _args[9];
lean_object* v_toPure_1427_ = _args[10];
lean_object* v_inst_1428_ = _args[11];
lean_object* v_inst_1429_ = _args[12];
lean_object* v_toBind_1430_ = _args[13];
lean_object* v_inst_1431_ = _args[14];
lean_object* v___x_1432_ = _args[15];
lean_object* v___y_1433_ = _args[16];
lean_object* v_addFn_1434_ = _args[17];
_start:
{
uint8_t v_integers_boxed_1435_; lean_object* v_res_1436_; 
v_integers_boxed_1435_ = lean_unbox(v_integers_1425_);
v_res_1436_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11(v_inst_1417_, v___x_1418_, v___x_1419_, v___x_1420_, v___x_1421_, v_type_1422_, v_monoid_1423_, v_u_1424_, v_integers_boxed_1435_, v_inst_1426_, v_toPure_1427_, v_inst_1428_, v_inst_1429_, v_toBind_1430_, v_inst_1431_, v___x_1432_, v___y_1433_, v_addFn_1434_);
return v_res_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg(lean_object* v_inst_1467_, lean_object* v_inst_1468_, lean_object* v_inst_1469_, lean_object* v_inst_1470_, lean_object* v_type_1471_, lean_object* v_u_1472_, lean_object* v_inst_1473_, uint8_t v_integers_1474_){
_start:
{
lean_object* v_toApplicative_1475_; lean_object* v_toBind_1476_; lean_object* v_toPure_1477_; lean_object* v___y_1479_; 
v_toApplicative_1475_ = lean_ctor_get(v_inst_1469_, 0);
v_toBind_1476_ = lean_ctor_get(v_inst_1469_, 1);
lean_inc(v_toBind_1476_);
v_toPure_1477_ = lean_ctor_get(v_toApplicative_1475_, 1);
if (v_integers_1474_ == 0)
{
lean_inc_ref(v_inst_1473_);
v___y_1479_ = v_inst_1473_;
goto v___jp_1478_;
}
else
{
lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1501_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13));
v___x_1502_ = lean_box(0);
lean_inc(v_u_1472_);
v___x_1503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1503_, 0, v_u_1472_);
lean_ctor_set(v___x_1503_, 1, v___x_1502_);
v___x_1504_ = l_Lean_mkConst(v___x_1501_, v___x_1503_);
lean_inc_ref(v_inst_1473_);
lean_inc_ref(v_type_1471_);
v___x_1505_ = l_Lean_mkAppB(v___x_1504_, v_type_1471_, v_inst_1473_);
v___y_1479_ = v___x_1505_;
goto v___jp_1478_;
}
v___jp_1478_:
{
lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v_monoid_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___f_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1480_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_));
v___x_1481_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0));
v___x_1482_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__0));
v___x_1483_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2));
v___x_1484_ = lean_box(0);
lean_inc_n(v_u_1472_, 2);
v___x_1485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1485_, 0, v_u_1472_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
lean_inc_ref_n(v___x_1485_, 3);
v___x_1486_ = l_Lean_mkConst(v___x_1483_, v___x_1485_);
lean_inc_ref(v___y_1479_);
lean_inc_ref_n(v_type_1471_, 4);
v_monoid_1487_ = l_Lean_mkAppB(v___x_1486_, v_type_1471_, v___y_1479_);
v___x_1488_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_1489_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_1490_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_1491_ = l_Lean_mkConst(v___x_1490_, v___x_1485_);
v___x_1492_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__9));
v___x_1493_ = lean_box(v_integers_1474_);
lean_inc_ref(v_inst_1468_);
lean_inc(v_toBind_1476_);
lean_inc_ref(v_inst_1469_);
lean_inc(v_inst_1467_);
lean_inc(v_toPure_1477_);
lean_inc_ref(v_monoid_1487_);
lean_inc_ref(v_inst_1470_);
v___f_1494_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___boxed), 18, 17);
lean_closure_set(v___f_1494_, 0, v_inst_1470_);
lean_closure_set(v___f_1494_, 1, v___x_1480_);
lean_closure_set(v___f_1494_, 2, v___x_1481_);
lean_closure_set(v___f_1494_, 3, v___x_1492_);
lean_closure_set(v___f_1494_, 4, v___x_1485_);
lean_closure_set(v___f_1494_, 5, v_type_1471_);
lean_closure_set(v___f_1494_, 6, v_monoid_1487_);
lean_closure_set(v___f_1494_, 7, v_u_1472_);
lean_closure_set(v___f_1494_, 8, v___x_1493_);
lean_closure_set(v___f_1494_, 9, v_inst_1473_);
lean_closure_set(v___f_1494_, 10, v_toPure_1477_);
lean_closure_set(v___f_1494_, 11, v_inst_1467_);
lean_closure_set(v___f_1494_, 12, v_inst_1469_);
lean_closure_set(v___f_1494_, 13, v_toBind_1476_);
lean_closure_set(v___f_1494_, 14, v_inst_1468_);
lean_closure_set(v___f_1494_, 15, v___x_1482_);
lean_closure_set(v___f_1494_, 16, v___y_1479_);
v___x_1495_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11));
v___x_1496_ = l_Lean_mkConst(v___x_1495_, v___x_1485_);
v___x_1497_ = l_Lean_mkAppB(v___x_1496_, v_type_1471_, v_monoid_1487_);
v___x_1498_ = l_Lean_mkAppB(v___x_1491_, v_type_1471_, v___x_1497_);
v___x_1499_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1467_, v_inst_1468_, v_inst_1469_, v_inst_1470_, v_type_1471_, v_u_1472_, v___x_1488_, v___x_1489_, v___x_1498_);
v___x_1500_ = lean_apply_4(v_toBind_1476_, lean_box(0), lean_box(0), v___x_1499_, v___f_1494_);
return v___x_1500_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___boxed(lean_object* v_inst_1506_, lean_object* v_inst_1507_, lean_object* v_inst_1508_, lean_object* v_inst_1509_, lean_object* v_type_1510_, lean_object* v_u_1511_, lean_object* v_inst_1512_, lean_object* v_integers_1513_){
_start:
{
uint8_t v_integers_boxed_1514_; lean_object* v_res_1515_; 
v_integers_boxed_1514_ = lean_unbox(v_integers_1513_);
v_res_1515_ = l_Lean_Meta_Sym_Arith_mkModule___redArg(v_inst_1506_, v_inst_1507_, v_inst_1508_, v_inst_1509_, v_type_1510_, v_u_1511_, v_inst_1512_, v_integers_boxed_1514_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule(lean_object* v_m_1516_, lean_object* v_inst_1517_, lean_object* v_inst_1518_, lean_object* v_inst_1519_, lean_object* v_inst_1520_, lean_object* v_type_1521_, lean_object* v_u_1522_, lean_object* v_inst_1523_, uint8_t v_integers_1524_){
_start:
{
lean_object* v___x_1525_; 
v___x_1525_ = l_Lean_Meta_Sym_Arith_mkModule___redArg(v_inst_1517_, v_inst_1518_, v_inst_1519_, v_inst_1520_, v_type_1521_, v_u_1522_, v_inst_1523_, v_integers_1524_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___boxed(lean_object* v_m_1526_, lean_object* v_inst_1527_, lean_object* v_inst_1528_, lean_object* v_inst_1529_, lean_object* v_inst_1530_, lean_object* v_type_1531_, lean_object* v_u_1532_, lean_object* v_inst_1533_, lean_object* v_integers_1534_){
_start:
{
uint8_t v_integers_boxed_1535_; lean_object* v_res_1536_; 
v_integers_boxed_1535_ = lean_unbox(v_integers_1534_);
v_res_1536_ = l_Lean_Meta_Sym_Arith_mkModule(v_m_1526_, v_inst_1527_, v_inst_1528_, v_inst_1529_, v_inst_1530_, v_type_1531_, v_u_1532_, v_inst_1533_, v_integers_boxed_1535_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__0(lean_object* v_fn_1537_, lean_object* v_s_1538_){
_start:
{
lean_object* v_id_1539_; lean_object* v_type_1540_; lean_object* v_u_1541_; lean_object* v_ringInst_1542_; lean_object* v_semiringInst_1543_; lean_object* v_charInst_x3f_1544_; uint8_t v_symbolicChar_1545_; lean_object* v_addFn_x3f_1546_; lean_object* v_mulFn_x3f_1547_; lean_object* v_subFn_x3f_1548_; lean_object* v_negFn_x3f_1549_; lean_object* v_powFn_x3f_1550_; lean_object* v_intCastFn_x3f_1551_; lean_object* v_natCastFn_x3f_1552_; lean_object* v_intSMulFn_x3f_1553_; lean_object* v_one_x3f_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1562_; 
v_id_1539_ = lean_ctor_get(v_s_1538_, 0);
v_type_1540_ = lean_ctor_get(v_s_1538_, 1);
v_u_1541_ = lean_ctor_get(v_s_1538_, 2);
v_ringInst_1542_ = lean_ctor_get(v_s_1538_, 3);
v_semiringInst_1543_ = lean_ctor_get(v_s_1538_, 4);
v_charInst_x3f_1544_ = lean_ctor_get(v_s_1538_, 5);
v_symbolicChar_1545_ = lean_ctor_get_uint8(v_s_1538_, sizeof(void*)*16);
v_addFn_x3f_1546_ = lean_ctor_get(v_s_1538_, 6);
v_mulFn_x3f_1547_ = lean_ctor_get(v_s_1538_, 7);
v_subFn_x3f_1548_ = lean_ctor_get(v_s_1538_, 8);
v_negFn_x3f_1549_ = lean_ctor_get(v_s_1538_, 9);
v_powFn_x3f_1550_ = lean_ctor_get(v_s_1538_, 10);
v_intCastFn_x3f_1551_ = lean_ctor_get(v_s_1538_, 11);
v_natCastFn_x3f_1552_ = lean_ctor_get(v_s_1538_, 12);
v_intSMulFn_x3f_1553_ = lean_ctor_get(v_s_1538_, 14);
v_one_x3f_1554_ = lean_ctor_get(v_s_1538_, 15);
v_isSharedCheck_1562_ = !lean_is_exclusive(v_s_1538_);
if (v_isSharedCheck_1562_ == 0)
{
lean_object* v_unused_1563_; 
v_unused_1563_ = lean_ctor_get(v_s_1538_, 13);
lean_dec(v_unused_1563_);
v___x_1556_ = v_s_1538_;
v_isShared_1557_ = v_isSharedCheck_1562_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_one_x3f_1554_);
lean_inc(v_intSMulFn_x3f_1553_);
lean_inc(v_natCastFn_x3f_1552_);
lean_inc(v_intCastFn_x3f_1551_);
lean_inc(v_powFn_x3f_1550_);
lean_inc(v_negFn_x3f_1549_);
lean_inc(v_subFn_x3f_1548_);
lean_inc(v_mulFn_x3f_1547_);
lean_inc(v_addFn_x3f_1546_);
lean_inc(v_charInst_x3f_1544_);
lean_inc(v_semiringInst_1543_);
lean_inc(v_ringInst_1542_);
lean_inc(v_u_1541_);
lean_inc(v_type_1540_);
lean_inc(v_id_1539_);
lean_dec(v_s_1538_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1562_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v___x_1558_; lean_object* v___x_1560_; 
v___x_1558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1558_, 0, v_fn_1537_);
if (v_isShared_1557_ == 0)
{
lean_ctor_set(v___x_1556_, 13, v___x_1558_);
v___x_1560_ = v___x_1556_;
goto v_reusejp_1559_;
}
else
{
lean_object* v_reuseFailAlloc_1561_; 
v_reuseFailAlloc_1561_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1561_, 0, v_id_1539_);
lean_ctor_set(v_reuseFailAlloc_1561_, 1, v_type_1540_);
lean_ctor_set(v_reuseFailAlloc_1561_, 2, v_u_1541_);
lean_ctor_set(v_reuseFailAlloc_1561_, 3, v_ringInst_1542_);
lean_ctor_set(v_reuseFailAlloc_1561_, 4, v_semiringInst_1543_);
lean_ctor_set(v_reuseFailAlloc_1561_, 5, v_charInst_x3f_1544_);
lean_ctor_set(v_reuseFailAlloc_1561_, 6, v_addFn_x3f_1546_);
lean_ctor_set(v_reuseFailAlloc_1561_, 7, v_mulFn_x3f_1547_);
lean_ctor_set(v_reuseFailAlloc_1561_, 8, v_subFn_x3f_1548_);
lean_ctor_set(v_reuseFailAlloc_1561_, 9, v_negFn_x3f_1549_);
lean_ctor_set(v_reuseFailAlloc_1561_, 10, v_powFn_x3f_1550_);
lean_ctor_set(v_reuseFailAlloc_1561_, 11, v_intCastFn_x3f_1551_);
lean_ctor_set(v_reuseFailAlloc_1561_, 12, v_natCastFn_x3f_1552_);
lean_ctor_set(v_reuseFailAlloc_1561_, 13, v___x_1558_);
lean_ctor_set(v_reuseFailAlloc_1561_, 14, v_intSMulFn_x3f_1553_);
lean_ctor_set(v_reuseFailAlloc_1561_, 15, v_one_x3f_1554_);
lean_ctor_set_uint8(v_reuseFailAlloc_1561_, sizeof(void*)*16, v_symbolicChar_1545_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1(lean_object* v_toPure_1564_, lean_object* v_fn_1565_, lean_object* v_____r_1566_){
_start:
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_apply_2(v_toPure_1564_, lean_box(0), v_fn_1565_);
return v___x_1567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__2(lean_object* v_toPure_1568_, lean_object* v_modifyRing_1569_, lean_object* v_toBind_1570_, lean_object* v_fn_1571_){
_start:
{
lean_object* v___f_1572_; lean_object* v___f_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
lean_inc_ref(v_fn_1571_);
v___f_1572_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1572_, 0, v_fn_1571_);
v___f_1573_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1573_, 0, v_toPure_1568_);
lean_closure_set(v___f_1573_, 1, v_fn_1571_);
v___x_1574_ = lean_apply_1(v_modifyRing_1569_, v___f_1572_);
v___x_1575_ = lean_apply_4(v_toBind_1570_, lean_box(0), lean_box(0), v___x_1574_, v___f_1573_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3(lean_object* v_toPure_1581_, lean_object* v_inst_1582_, lean_object* v_inst_1583_, lean_object* v_inst_1584_, lean_object* v_toBind_1585_, lean_object* v___f_1586_, lean_object* v_ring_1587_){
_start:
{
lean_object* v_natSMulFn_x3f_1588_; 
v_natSMulFn_x3f_1588_ = lean_ctor_get(v_ring_1587_, 13);
if (lean_obj_tag(v_natSMulFn_x3f_1588_) == 1)
{
lean_object* v_val_1589_; lean_object* v___x_1590_; 
lean_inc_ref(v_natSMulFn_x3f_1588_);
lean_dec_ref(v_ring_1587_);
lean_dec(v___f_1586_);
lean_dec(v_toBind_1585_);
lean_dec_ref(v_inst_1584_);
lean_dec_ref(v_inst_1583_);
lean_dec(v_inst_1582_);
v_val_1589_ = lean_ctor_get(v_natSMulFn_x3f_1588_, 0);
lean_inc(v_val_1589_);
lean_dec_ref_known(v_natSMulFn_x3f_1588_, 1);
v___x_1590_ = lean_apply_2(v_toPure_1581_, lean_box(0), v_val_1589_);
return v___x_1590_;
}
else
{
lean_object* v_type_1591_; lean_object* v_u_1592_; lean_object* v_semiringInst_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; 
lean_dec(v_toPure_1581_);
v_type_1591_ = lean_ctor_get(v_ring_1587_, 1);
lean_inc_ref_n(v_type_1591_, 2);
v_u_1592_ = lean_ctor_get(v_ring_1587_, 2);
lean_inc_n(v_u_1592_, 2);
v_semiringInst_1593_ = lean_ctor_get(v_ring_1587_, 4);
lean_inc_ref(v_semiringInst_1593_);
lean_dec_ref(v_ring_1587_);
v___x_1594_ = l_Lean_Nat_mkType;
v___x_1595_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0));
v___x_1596_ = lean_box(0);
v___x_1597_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1597_, 0, v_u_1592_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
v___x_1598_ = l_Lean_mkConst(v___x_1595_, v___x_1597_);
v___x_1599_ = l_Lean_mkAppB(v___x_1598_, v_type_1591_, v_semiringInst_1593_);
v___x_1600_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1582_, v_inst_1583_, v_inst_1584_, v_u_1592_, v_type_1591_, v___x_1594_, v___x_1599_);
v___x_1601_ = lean_apply_4(v_toBind_1585_, lean_box(0), lean_box(0), v___x_1600_, v___f_1586_);
return v___x_1601_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg(lean_object* v_inst_1602_, lean_object* v_inst_1603_, lean_object* v_inst_1604_, lean_object* v_inst_1605_){
_start:
{
lean_object* v_toApplicative_1606_; lean_object* v_toBind_1607_; lean_object* v_getRing_1608_; lean_object* v_modifyRing_1609_; lean_object* v_toPure_1610_; lean_object* v___f_1611_; lean_object* v___f_1612_; lean_object* v___x_1613_; 
v_toApplicative_1606_ = lean_ctor_get(v_inst_1603_, 0);
v_toBind_1607_ = lean_ctor_get(v_inst_1603_, 1);
lean_inc_n(v_toBind_1607_, 3);
v_getRing_1608_ = lean_ctor_get(v_inst_1605_, 0);
lean_inc(v_getRing_1608_);
v_modifyRing_1609_ = lean_ctor_get(v_inst_1605_, 1);
lean_inc(v_modifyRing_1609_);
lean_dec_ref(v_inst_1605_);
v_toPure_1610_ = lean_ctor_get(v_toApplicative_1606_, 1);
lean_inc_n(v_toPure_1610_, 2);
v___f_1611_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1611_, 0, v_toPure_1610_);
lean_closure_set(v___f_1611_, 1, v_modifyRing_1609_);
lean_closure_set(v___f_1611_, 2, v_toBind_1607_);
v___f_1612_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3), 7, 6);
lean_closure_set(v___f_1612_, 0, v_toPure_1610_);
lean_closure_set(v___f_1612_, 1, v_inst_1602_);
lean_closure_set(v___f_1612_, 2, v_inst_1603_);
lean_closure_set(v___f_1612_, 3, v_inst_1604_);
lean_closure_set(v___f_1612_, 4, v_toBind_1607_);
lean_closure_set(v___f_1612_, 5, v___f_1611_);
v___x_1613_ = lean_apply_4(v_toBind_1607_, lean_box(0), lean_box(0), v_getRing_1608_, v___f_1612_);
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn(lean_object* v_m_1614_, lean_object* v_inst_1615_, lean_object* v_inst_1616_, lean_object* v_inst_1617_, lean_object* v_inst_1618_){
_start:
{
lean_object* v___x_1619_; 
v___x_1619_ = l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg(v_inst_1615_, v_inst_1616_, v_inst_1617_, v_inst_1618_);
return v___x_1619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__0(lean_object* v_fn_1620_, lean_object* v_s_1621_){
_start:
{
lean_object* v_id_1622_; lean_object* v_type_1623_; lean_object* v_u_1624_; lean_object* v_ringInst_1625_; lean_object* v_semiringInst_1626_; lean_object* v_charInst_x3f_1627_; uint8_t v_symbolicChar_1628_; lean_object* v_addFn_x3f_1629_; lean_object* v_mulFn_x3f_1630_; lean_object* v_subFn_x3f_1631_; lean_object* v_negFn_x3f_1632_; lean_object* v_powFn_x3f_1633_; lean_object* v_intCastFn_x3f_1634_; lean_object* v_natCastFn_x3f_1635_; lean_object* v_natSMulFn_x3f_1636_; lean_object* v_one_x3f_1637_; lean_object* v___x_1639_; uint8_t v_isShared_1640_; uint8_t v_isSharedCheck_1645_; 
v_id_1622_ = lean_ctor_get(v_s_1621_, 0);
v_type_1623_ = lean_ctor_get(v_s_1621_, 1);
v_u_1624_ = lean_ctor_get(v_s_1621_, 2);
v_ringInst_1625_ = lean_ctor_get(v_s_1621_, 3);
v_semiringInst_1626_ = lean_ctor_get(v_s_1621_, 4);
v_charInst_x3f_1627_ = lean_ctor_get(v_s_1621_, 5);
v_symbolicChar_1628_ = lean_ctor_get_uint8(v_s_1621_, sizeof(void*)*16);
v_addFn_x3f_1629_ = lean_ctor_get(v_s_1621_, 6);
v_mulFn_x3f_1630_ = lean_ctor_get(v_s_1621_, 7);
v_subFn_x3f_1631_ = lean_ctor_get(v_s_1621_, 8);
v_negFn_x3f_1632_ = lean_ctor_get(v_s_1621_, 9);
v_powFn_x3f_1633_ = lean_ctor_get(v_s_1621_, 10);
v_intCastFn_x3f_1634_ = lean_ctor_get(v_s_1621_, 11);
v_natCastFn_x3f_1635_ = lean_ctor_get(v_s_1621_, 12);
v_natSMulFn_x3f_1636_ = lean_ctor_get(v_s_1621_, 13);
v_one_x3f_1637_ = lean_ctor_get(v_s_1621_, 15);
v_isSharedCheck_1645_ = !lean_is_exclusive(v_s_1621_);
if (v_isSharedCheck_1645_ == 0)
{
lean_object* v_unused_1646_; 
v_unused_1646_ = lean_ctor_get(v_s_1621_, 14);
lean_dec(v_unused_1646_);
v___x_1639_ = v_s_1621_;
v_isShared_1640_ = v_isSharedCheck_1645_;
goto v_resetjp_1638_;
}
else
{
lean_inc(v_one_x3f_1637_);
lean_inc(v_natSMulFn_x3f_1636_);
lean_inc(v_natCastFn_x3f_1635_);
lean_inc(v_intCastFn_x3f_1634_);
lean_inc(v_powFn_x3f_1633_);
lean_inc(v_negFn_x3f_1632_);
lean_inc(v_subFn_x3f_1631_);
lean_inc(v_mulFn_x3f_1630_);
lean_inc(v_addFn_x3f_1629_);
lean_inc(v_charInst_x3f_1627_);
lean_inc(v_semiringInst_1626_);
lean_inc(v_ringInst_1625_);
lean_inc(v_u_1624_);
lean_inc(v_type_1623_);
lean_inc(v_id_1622_);
lean_dec(v_s_1621_);
v___x_1639_ = lean_box(0);
v_isShared_1640_ = v_isSharedCheck_1645_;
goto v_resetjp_1638_;
}
v_resetjp_1638_:
{
lean_object* v___x_1641_; lean_object* v___x_1643_; 
v___x_1641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1641_, 0, v_fn_1620_);
if (v_isShared_1640_ == 0)
{
lean_ctor_set(v___x_1639_, 14, v___x_1641_);
v___x_1643_ = v___x_1639_;
goto v_reusejp_1642_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v_id_1622_);
lean_ctor_set(v_reuseFailAlloc_1644_, 1, v_type_1623_);
lean_ctor_set(v_reuseFailAlloc_1644_, 2, v_u_1624_);
lean_ctor_set(v_reuseFailAlloc_1644_, 3, v_ringInst_1625_);
lean_ctor_set(v_reuseFailAlloc_1644_, 4, v_semiringInst_1626_);
lean_ctor_set(v_reuseFailAlloc_1644_, 5, v_charInst_x3f_1627_);
lean_ctor_set(v_reuseFailAlloc_1644_, 6, v_addFn_x3f_1629_);
lean_ctor_set(v_reuseFailAlloc_1644_, 7, v_mulFn_x3f_1630_);
lean_ctor_set(v_reuseFailAlloc_1644_, 8, v_subFn_x3f_1631_);
lean_ctor_set(v_reuseFailAlloc_1644_, 9, v_negFn_x3f_1632_);
lean_ctor_set(v_reuseFailAlloc_1644_, 10, v_powFn_x3f_1633_);
lean_ctor_set(v_reuseFailAlloc_1644_, 11, v_intCastFn_x3f_1634_);
lean_ctor_set(v_reuseFailAlloc_1644_, 12, v_natCastFn_x3f_1635_);
lean_ctor_set(v_reuseFailAlloc_1644_, 13, v_natSMulFn_x3f_1636_);
lean_ctor_set(v_reuseFailAlloc_1644_, 14, v___x_1641_);
lean_ctor_set(v_reuseFailAlloc_1644_, 15, v_one_x3f_1637_);
lean_ctor_set_uint8(v_reuseFailAlloc_1644_, sizeof(void*)*16, v_symbolicChar_1628_);
v___x_1643_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1642_;
}
v_reusejp_1642_:
{
return v___x_1643_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__2(lean_object* v_toPure_1647_, lean_object* v_modifyRing_1648_, lean_object* v_toBind_1649_, lean_object* v_fn_1650_){
_start:
{
lean_object* v___f_1651_; lean_object* v___f_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; 
lean_inc_ref(v_fn_1650_);
v___f_1651_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1651_, 0, v_fn_1650_);
v___f_1652_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1652_, 0, v_toPure_1647_);
lean_closure_set(v___f_1652_, 1, v_fn_1650_);
v___x_1653_ = lean_apply_1(v_modifyRing_1648_, v___f_1651_);
v___x_1654_ = lean_apply_4(v_toBind_1649_, lean_box(0), lean_box(0), v___x_1653_, v___f_1652_);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1(lean_object* v_toPure_1661_, lean_object* v_inst_1662_, lean_object* v_inst_1663_, lean_object* v_inst_1664_, lean_object* v_toBind_1665_, lean_object* v___f_1666_, lean_object* v_ring_1667_){
_start:
{
lean_object* v_intSMulFn_x3f_1668_; 
v_intSMulFn_x3f_1668_ = lean_ctor_get(v_ring_1667_, 14);
if (lean_obj_tag(v_intSMulFn_x3f_1668_) == 1)
{
lean_object* v_val_1669_; lean_object* v___x_1670_; 
lean_inc_ref(v_intSMulFn_x3f_1668_);
lean_dec_ref(v_ring_1667_);
lean_dec(v___f_1666_);
lean_dec(v_toBind_1665_);
lean_dec_ref(v_inst_1664_);
lean_dec_ref(v_inst_1663_);
lean_dec(v_inst_1662_);
v_val_1669_ = lean_ctor_get(v_intSMulFn_x3f_1668_, 0);
lean_inc(v_val_1669_);
lean_dec_ref_known(v_intSMulFn_x3f_1668_, 1);
v___x_1670_ = lean_apply_2(v_toPure_1661_, lean_box(0), v_val_1669_);
return v___x_1670_;
}
else
{
lean_object* v_type_1671_; lean_object* v_u_1672_; lean_object* v_ringInst_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; 
lean_dec(v_toPure_1661_);
v_type_1671_ = lean_ctor_get(v_ring_1667_, 1);
lean_inc_ref_n(v_type_1671_, 2);
v_u_1672_ = lean_ctor_get(v_ring_1667_, 2);
lean_inc_n(v_u_1672_, 2);
v_ringInst_1673_ = lean_ctor_get(v_ring_1667_, 3);
lean_inc_ref(v_ringInst_1673_);
lean_dec_ref(v_ring_1667_);
v___x_1674_ = l_Lean_Int_mkType;
v___x_1675_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1));
v___x_1676_ = lean_box(0);
v___x_1677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1677_, 0, v_u_1672_);
lean_ctor_set(v___x_1677_, 1, v___x_1676_);
v___x_1678_ = l_Lean_mkConst(v___x_1675_, v___x_1677_);
v___x_1679_ = l_Lean_mkAppB(v___x_1678_, v_type_1671_, v_ringInst_1673_);
v___x_1680_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1662_, v_inst_1663_, v_inst_1664_, v_u_1672_, v_type_1671_, v___x_1674_, v___x_1679_);
v___x_1681_ = lean_apply_4(v_toBind_1665_, lean_box(0), lean_box(0), v___x_1680_, v___f_1666_);
return v___x_1681_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg(lean_object* v_inst_1682_, lean_object* v_inst_1683_, lean_object* v_inst_1684_, lean_object* v_inst_1685_){
_start:
{
lean_object* v_toApplicative_1686_; lean_object* v_toBind_1687_; lean_object* v_getRing_1688_; lean_object* v_modifyRing_1689_; lean_object* v_toPure_1690_; lean_object* v___f_1691_; lean_object* v___f_1692_; lean_object* v___x_1693_; 
v_toApplicative_1686_ = lean_ctor_get(v_inst_1683_, 0);
v_toBind_1687_ = lean_ctor_get(v_inst_1683_, 1);
lean_inc_n(v_toBind_1687_, 3);
v_getRing_1688_ = lean_ctor_get(v_inst_1685_, 0);
lean_inc(v_getRing_1688_);
v_modifyRing_1689_ = lean_ctor_get(v_inst_1685_, 1);
lean_inc(v_modifyRing_1689_);
lean_dec_ref(v_inst_1685_);
v_toPure_1690_ = lean_ctor_get(v_toApplicative_1686_, 1);
lean_inc_n(v_toPure_1690_, 2);
v___f_1691_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1691_, 0, v_toPure_1690_);
lean_closure_set(v___f_1691_, 1, v_modifyRing_1689_);
lean_closure_set(v___f_1691_, 2, v_toBind_1687_);
v___f_1692_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1), 7, 6);
lean_closure_set(v___f_1692_, 0, v_toPure_1690_);
lean_closure_set(v___f_1692_, 1, v_inst_1682_);
lean_closure_set(v___f_1692_, 2, v_inst_1683_);
lean_closure_set(v___f_1692_, 3, v_inst_1684_);
lean_closure_set(v___f_1692_, 4, v_toBind_1687_);
lean_closure_set(v___f_1692_, 5, v___f_1691_);
v___x_1693_ = lean_apply_4(v_toBind_1687_, lean_box(0), lean_box(0), v_getRing_1688_, v___f_1692_);
return v___x_1693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn(lean_object* v_m_1694_, lean_object* v_inst_1695_, lean_object* v_inst_1696_, lean_object* v_inst_1697_, lean_object* v_inst_1698_){
_start:
{
lean_object* v___x_1699_; 
v___x_1699_ = l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg(v_inst_1695_, v_inst_1696_, v_inst_1697_, v_inst_1698_);
return v___x_1699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__0(lean_object* v_addFn_1700_, lean_object* v_s_1701_){
_start:
{
lean_object* v_id_1702_; lean_object* v_type_1703_; lean_object* v_u_1704_; lean_object* v_ringInst_1705_; lean_object* v_semiringInst_1706_; lean_object* v_charInst_x3f_1707_; uint8_t v_symbolicChar_1708_; lean_object* v_mulFn_x3f_1709_; lean_object* v_subFn_x3f_1710_; lean_object* v_negFn_x3f_1711_; lean_object* v_powFn_x3f_1712_; lean_object* v_intCastFn_x3f_1713_; lean_object* v_natCastFn_x3f_1714_; lean_object* v_natSMulFn_x3f_1715_; lean_object* v_intSMulFn_x3f_1716_; lean_object* v_one_x3f_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1725_; 
v_id_1702_ = lean_ctor_get(v_s_1701_, 0);
v_type_1703_ = lean_ctor_get(v_s_1701_, 1);
v_u_1704_ = lean_ctor_get(v_s_1701_, 2);
v_ringInst_1705_ = lean_ctor_get(v_s_1701_, 3);
v_semiringInst_1706_ = lean_ctor_get(v_s_1701_, 4);
v_charInst_x3f_1707_ = lean_ctor_get(v_s_1701_, 5);
v_symbolicChar_1708_ = lean_ctor_get_uint8(v_s_1701_, sizeof(void*)*16);
v_mulFn_x3f_1709_ = lean_ctor_get(v_s_1701_, 7);
v_subFn_x3f_1710_ = lean_ctor_get(v_s_1701_, 8);
v_negFn_x3f_1711_ = lean_ctor_get(v_s_1701_, 9);
v_powFn_x3f_1712_ = lean_ctor_get(v_s_1701_, 10);
v_intCastFn_x3f_1713_ = lean_ctor_get(v_s_1701_, 11);
v_natCastFn_x3f_1714_ = lean_ctor_get(v_s_1701_, 12);
v_natSMulFn_x3f_1715_ = lean_ctor_get(v_s_1701_, 13);
v_intSMulFn_x3f_1716_ = lean_ctor_get(v_s_1701_, 14);
v_one_x3f_1717_ = lean_ctor_get(v_s_1701_, 15);
v_isSharedCheck_1725_ = !lean_is_exclusive(v_s_1701_);
if (v_isSharedCheck_1725_ == 0)
{
lean_object* v_unused_1726_; 
v_unused_1726_ = lean_ctor_get(v_s_1701_, 6);
lean_dec(v_unused_1726_);
v___x_1719_ = v_s_1701_;
v_isShared_1720_ = v_isSharedCheck_1725_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_one_x3f_1717_);
lean_inc(v_intSMulFn_x3f_1716_);
lean_inc(v_natSMulFn_x3f_1715_);
lean_inc(v_natCastFn_x3f_1714_);
lean_inc(v_intCastFn_x3f_1713_);
lean_inc(v_powFn_x3f_1712_);
lean_inc(v_negFn_x3f_1711_);
lean_inc(v_subFn_x3f_1710_);
lean_inc(v_mulFn_x3f_1709_);
lean_inc(v_charInst_x3f_1707_);
lean_inc(v_semiringInst_1706_);
lean_inc(v_ringInst_1705_);
lean_inc(v_u_1704_);
lean_inc(v_type_1703_);
lean_inc(v_id_1702_);
lean_dec(v_s_1701_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1725_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1721_; lean_object* v___x_1723_; 
v___x_1721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1721_, 0, v_addFn_1700_);
if (v_isShared_1720_ == 0)
{
lean_ctor_set(v___x_1719_, 6, v___x_1721_);
v___x_1723_ = v___x_1719_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v_id_1702_);
lean_ctor_set(v_reuseFailAlloc_1724_, 1, v_type_1703_);
lean_ctor_set(v_reuseFailAlloc_1724_, 2, v_u_1704_);
lean_ctor_set(v_reuseFailAlloc_1724_, 3, v_ringInst_1705_);
lean_ctor_set(v_reuseFailAlloc_1724_, 4, v_semiringInst_1706_);
lean_ctor_set(v_reuseFailAlloc_1724_, 5, v_charInst_x3f_1707_);
lean_ctor_set(v_reuseFailAlloc_1724_, 6, v___x_1721_);
lean_ctor_set(v_reuseFailAlloc_1724_, 7, v_mulFn_x3f_1709_);
lean_ctor_set(v_reuseFailAlloc_1724_, 8, v_subFn_x3f_1710_);
lean_ctor_set(v_reuseFailAlloc_1724_, 9, v_negFn_x3f_1711_);
lean_ctor_set(v_reuseFailAlloc_1724_, 10, v_powFn_x3f_1712_);
lean_ctor_set(v_reuseFailAlloc_1724_, 11, v_intCastFn_x3f_1713_);
lean_ctor_set(v_reuseFailAlloc_1724_, 12, v_natCastFn_x3f_1714_);
lean_ctor_set(v_reuseFailAlloc_1724_, 13, v_natSMulFn_x3f_1715_);
lean_ctor_set(v_reuseFailAlloc_1724_, 14, v_intSMulFn_x3f_1716_);
lean_ctor_set(v_reuseFailAlloc_1724_, 15, v_one_x3f_1717_);
lean_ctor_set_uint8(v_reuseFailAlloc_1724_, sizeof(void*)*16, v_symbolicChar_1708_);
v___x_1723_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
return v___x_1723_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1(lean_object* v_toPure_1727_, lean_object* v_addFn_1728_, lean_object* v_____r_1729_){
_start:
{
lean_object* v___x_1730_; 
v___x_1730_ = lean_apply_2(v_toPure_1727_, lean_box(0), v_addFn_1728_);
return v___x_1730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__2(lean_object* v_toPure_1731_, lean_object* v_modifyRing_1732_, lean_object* v_toBind_1733_, lean_object* v_addFn_1734_){
_start:
{
lean_object* v___f_1735_; lean_object* v___f_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; 
lean_inc_ref(v_addFn_1734_);
v___f_1735_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1735_, 0, v_addFn_1734_);
v___f_1736_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1736_, 0, v_toPure_1731_);
lean_closure_set(v___f_1736_, 1, v_addFn_1734_);
v___x_1737_ = lean_apply_1(v_modifyRing_1732_, v___f_1735_);
v___x_1738_ = lean_apply_4(v_toBind_1733_, lean_box(0), lean_box(0), v___x_1737_, v___f_1736_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3(lean_object* v_toPure_1744_, lean_object* v_inst_1745_, lean_object* v_inst_1746_, lean_object* v_inst_1747_, lean_object* v_inst_1748_, lean_object* v_toBind_1749_, lean_object* v___f_1750_, lean_object* v_ring_1751_){
_start:
{
lean_object* v_addFn_x3f_1752_; 
v_addFn_x3f_1752_ = lean_ctor_get(v_ring_1751_, 6);
if (lean_obj_tag(v_addFn_x3f_1752_) == 1)
{
lean_object* v_val_1753_; lean_object* v___x_1754_; 
lean_inc_ref(v_addFn_x3f_1752_);
lean_dec_ref(v_ring_1751_);
lean_dec(v___f_1750_);
lean_dec(v_toBind_1749_);
lean_dec_ref(v_inst_1748_);
lean_dec_ref(v_inst_1747_);
lean_dec_ref(v_inst_1746_);
lean_dec(v_inst_1745_);
v_val_1753_ = lean_ctor_get(v_addFn_x3f_1752_, 0);
lean_inc(v_val_1753_);
lean_dec_ref_known(v_addFn_x3f_1752_, 1);
v___x_1754_ = lean_apply_2(v_toPure_1744_, lean_box(0), v_val_1753_);
return v___x_1754_;
}
else
{
lean_object* v_type_1755_; lean_object* v_u_1756_; lean_object* v_semiringInst_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v_expectedInst_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; 
lean_dec(v_toPure_1744_);
v_type_1755_ = lean_ctor_get(v_ring_1751_, 1);
lean_inc_ref_n(v_type_1755_, 3);
v_u_1756_ = lean_ctor_get(v_ring_1751_, 2);
lean_inc_n(v_u_1756_, 2);
v_semiringInst_1757_ = lean_ctor_get(v_ring_1751_, 4);
lean_inc_ref(v_semiringInst_1757_);
lean_dec_ref(v_ring_1751_);
v___x_1758_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_1759_ = lean_box(0);
v___x_1760_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1760_, 0, v_u_1756_);
lean_ctor_set(v___x_1760_, 1, v___x_1759_);
lean_inc_ref(v___x_1760_);
v___x_1761_ = l_Lean_mkConst(v___x_1758_, v___x_1760_);
v___x_1762_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0));
v___x_1763_ = l_Lean_mkConst(v___x_1762_, v___x_1760_);
v___x_1764_ = l_Lean_mkAppB(v___x_1763_, v_type_1755_, v_semiringInst_1757_);
v_expectedInst_1765_ = l_Lean_mkAppB(v___x_1761_, v_type_1755_, v___x_1764_);
v___x_1766_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_1767_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_1768_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1745_, v_inst_1746_, v_inst_1747_, v_inst_1748_, v_type_1755_, v_u_1756_, v___x_1766_, v___x_1767_, v_expectedInst_1765_);
v___x_1769_ = lean_apply_4(v_toBind_1749_, lean_box(0), lean_box(0), v___x_1768_, v___f_1750_);
return v___x_1769_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg(lean_object* v_inst_1770_, lean_object* v_inst_1771_, lean_object* v_inst_1772_, lean_object* v_inst_1773_, lean_object* v_inst_1774_){
_start:
{
lean_object* v_toApplicative_1775_; lean_object* v_toBind_1776_; lean_object* v_getRing_1777_; lean_object* v_modifyRing_1778_; lean_object* v_toPure_1779_; lean_object* v___f_1780_; lean_object* v___f_1781_; lean_object* v___x_1782_; 
v_toApplicative_1775_ = lean_ctor_get(v_inst_1772_, 0);
v_toBind_1776_ = lean_ctor_get(v_inst_1772_, 1);
lean_inc_n(v_toBind_1776_, 3);
v_getRing_1777_ = lean_ctor_get(v_inst_1774_, 0);
lean_inc(v_getRing_1777_);
v_modifyRing_1778_ = lean_ctor_get(v_inst_1774_, 1);
lean_inc(v_modifyRing_1778_);
lean_dec_ref(v_inst_1774_);
v_toPure_1779_ = lean_ctor_get(v_toApplicative_1775_, 1);
lean_inc_n(v_toPure_1779_, 2);
v___f_1780_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1780_, 0, v_toPure_1779_);
lean_closure_set(v___f_1780_, 1, v_modifyRing_1778_);
lean_closure_set(v___f_1780_, 2, v_toBind_1776_);
v___f_1781_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1781_, 0, v_toPure_1779_);
lean_closure_set(v___f_1781_, 1, v_inst_1770_);
lean_closure_set(v___f_1781_, 2, v_inst_1771_);
lean_closure_set(v___f_1781_, 3, v_inst_1772_);
lean_closure_set(v___f_1781_, 4, v_inst_1773_);
lean_closure_set(v___f_1781_, 5, v_toBind_1776_);
lean_closure_set(v___f_1781_, 6, v___f_1780_);
v___x_1782_ = lean_apply_4(v_toBind_1776_, lean_box(0), lean_box(0), v_getRing_1777_, v___f_1781_);
return v___x_1782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn(lean_object* v_m_1783_, lean_object* v_inst_1784_, lean_object* v_inst_1785_, lean_object* v_inst_1786_, lean_object* v_inst_1787_, lean_object* v_inst_1788_){
_start:
{
lean_object* v___x_1789_; 
v___x_1789_ = l_Lean_Meta_Sym_Arith_getAddFn___redArg(v_inst_1784_, v_inst_1785_, v_inst_1786_, v_inst_1787_, v_inst_1788_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__0(lean_object* v_mulFn_1790_, lean_object* v_s_1791_){
_start:
{
lean_object* v_id_1792_; lean_object* v_type_1793_; lean_object* v_u_1794_; lean_object* v_ringInst_1795_; lean_object* v_semiringInst_1796_; lean_object* v_charInst_x3f_1797_; uint8_t v_symbolicChar_1798_; lean_object* v_addFn_x3f_1799_; lean_object* v_subFn_x3f_1800_; lean_object* v_negFn_x3f_1801_; lean_object* v_powFn_x3f_1802_; lean_object* v_intCastFn_x3f_1803_; lean_object* v_natCastFn_x3f_1804_; lean_object* v_natSMulFn_x3f_1805_; lean_object* v_intSMulFn_x3f_1806_; lean_object* v_one_x3f_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1815_; 
v_id_1792_ = lean_ctor_get(v_s_1791_, 0);
v_type_1793_ = lean_ctor_get(v_s_1791_, 1);
v_u_1794_ = lean_ctor_get(v_s_1791_, 2);
v_ringInst_1795_ = lean_ctor_get(v_s_1791_, 3);
v_semiringInst_1796_ = lean_ctor_get(v_s_1791_, 4);
v_charInst_x3f_1797_ = lean_ctor_get(v_s_1791_, 5);
v_symbolicChar_1798_ = lean_ctor_get_uint8(v_s_1791_, sizeof(void*)*16);
v_addFn_x3f_1799_ = lean_ctor_get(v_s_1791_, 6);
v_subFn_x3f_1800_ = lean_ctor_get(v_s_1791_, 8);
v_negFn_x3f_1801_ = lean_ctor_get(v_s_1791_, 9);
v_powFn_x3f_1802_ = lean_ctor_get(v_s_1791_, 10);
v_intCastFn_x3f_1803_ = lean_ctor_get(v_s_1791_, 11);
v_natCastFn_x3f_1804_ = lean_ctor_get(v_s_1791_, 12);
v_natSMulFn_x3f_1805_ = lean_ctor_get(v_s_1791_, 13);
v_intSMulFn_x3f_1806_ = lean_ctor_get(v_s_1791_, 14);
v_one_x3f_1807_ = lean_ctor_get(v_s_1791_, 15);
v_isSharedCheck_1815_ = !lean_is_exclusive(v_s_1791_);
if (v_isSharedCheck_1815_ == 0)
{
lean_object* v_unused_1816_; 
v_unused_1816_ = lean_ctor_get(v_s_1791_, 7);
lean_dec(v_unused_1816_);
v___x_1809_ = v_s_1791_;
v_isShared_1810_ = v_isSharedCheck_1815_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_one_x3f_1807_);
lean_inc(v_intSMulFn_x3f_1806_);
lean_inc(v_natSMulFn_x3f_1805_);
lean_inc(v_natCastFn_x3f_1804_);
lean_inc(v_intCastFn_x3f_1803_);
lean_inc(v_powFn_x3f_1802_);
lean_inc(v_negFn_x3f_1801_);
lean_inc(v_subFn_x3f_1800_);
lean_inc(v_addFn_x3f_1799_);
lean_inc(v_charInst_x3f_1797_);
lean_inc(v_semiringInst_1796_);
lean_inc(v_ringInst_1795_);
lean_inc(v_u_1794_);
lean_inc(v_type_1793_);
lean_inc(v_id_1792_);
lean_dec(v_s_1791_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1815_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v___x_1811_; lean_object* v___x_1813_; 
v___x_1811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1811_, 0, v_mulFn_1790_);
if (v_isShared_1810_ == 0)
{
lean_ctor_set(v___x_1809_, 7, v___x_1811_);
v___x_1813_ = v___x_1809_;
goto v_reusejp_1812_;
}
else
{
lean_object* v_reuseFailAlloc_1814_; 
v_reuseFailAlloc_1814_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1814_, 0, v_id_1792_);
lean_ctor_set(v_reuseFailAlloc_1814_, 1, v_type_1793_);
lean_ctor_set(v_reuseFailAlloc_1814_, 2, v_u_1794_);
lean_ctor_set(v_reuseFailAlloc_1814_, 3, v_ringInst_1795_);
lean_ctor_set(v_reuseFailAlloc_1814_, 4, v_semiringInst_1796_);
lean_ctor_set(v_reuseFailAlloc_1814_, 5, v_charInst_x3f_1797_);
lean_ctor_set(v_reuseFailAlloc_1814_, 6, v_addFn_x3f_1799_);
lean_ctor_set(v_reuseFailAlloc_1814_, 7, v___x_1811_);
lean_ctor_set(v_reuseFailAlloc_1814_, 8, v_subFn_x3f_1800_);
lean_ctor_set(v_reuseFailAlloc_1814_, 9, v_negFn_x3f_1801_);
lean_ctor_set(v_reuseFailAlloc_1814_, 10, v_powFn_x3f_1802_);
lean_ctor_set(v_reuseFailAlloc_1814_, 11, v_intCastFn_x3f_1803_);
lean_ctor_set(v_reuseFailAlloc_1814_, 12, v_natCastFn_x3f_1804_);
lean_ctor_set(v_reuseFailAlloc_1814_, 13, v_natSMulFn_x3f_1805_);
lean_ctor_set(v_reuseFailAlloc_1814_, 14, v_intSMulFn_x3f_1806_);
lean_ctor_set(v_reuseFailAlloc_1814_, 15, v_one_x3f_1807_);
lean_ctor_set_uint8(v_reuseFailAlloc_1814_, sizeof(void*)*16, v_symbolicChar_1798_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1(lean_object* v_toPure_1817_, lean_object* v_mulFn_1818_, lean_object* v_____r_1819_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = lean_apply_2(v_toPure_1817_, lean_box(0), v_mulFn_1818_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__2(lean_object* v_toPure_1821_, lean_object* v_modifyRing_1822_, lean_object* v_toBind_1823_, lean_object* v_mulFn_1824_){
_start:
{
lean_object* v___f_1825_; lean_object* v___f_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; 
lean_inc_ref(v_mulFn_1824_);
v___f_1825_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1825_, 0, v_mulFn_1824_);
v___f_1826_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1826_, 0, v_toPure_1821_);
lean_closure_set(v___f_1826_, 1, v_mulFn_1824_);
v___x_1827_ = lean_apply_1(v_modifyRing_1822_, v___f_1825_);
v___x_1828_ = lean_apply_4(v_toBind_1823_, lean_box(0), lean_box(0), v___x_1827_, v___f_1826_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3(lean_object* v_toPure_1845_, lean_object* v_inst_1846_, lean_object* v_inst_1847_, lean_object* v_inst_1848_, lean_object* v_inst_1849_, lean_object* v_toBind_1850_, lean_object* v___f_1851_, lean_object* v_ring_1852_){
_start:
{
lean_object* v_mulFn_x3f_1853_; 
v_mulFn_x3f_1853_ = lean_ctor_get(v_ring_1852_, 7);
if (lean_obj_tag(v_mulFn_x3f_1853_) == 1)
{
lean_object* v_val_1854_; lean_object* v___x_1855_; 
lean_inc_ref(v_mulFn_x3f_1853_);
lean_dec_ref(v_ring_1852_);
lean_dec(v___f_1851_);
lean_dec(v_toBind_1850_);
lean_dec_ref(v_inst_1849_);
lean_dec_ref(v_inst_1848_);
lean_dec_ref(v_inst_1847_);
lean_dec(v_inst_1846_);
v_val_1854_ = lean_ctor_get(v_mulFn_x3f_1853_, 0);
lean_inc(v_val_1854_);
lean_dec_ref_known(v_mulFn_x3f_1853_, 1);
v___x_1855_ = lean_apply_2(v_toPure_1845_, lean_box(0), v_val_1854_);
return v___x_1855_;
}
else
{
lean_object* v_type_1856_; lean_object* v_u_1857_; lean_object* v_semiringInst_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v_expectedInst_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; 
lean_dec(v_toPure_1845_);
v_type_1856_ = lean_ctor_get(v_ring_1852_, 1);
lean_inc_ref_n(v_type_1856_, 3);
v_u_1857_ = lean_ctor_get(v_ring_1852_, 2);
lean_inc_n(v_u_1857_, 2);
v_semiringInst_1858_ = lean_ctor_get(v_ring_1852_, 4);
lean_inc_ref(v_semiringInst_1858_);
lean_dec_ref(v_ring_1852_);
v___x_1859_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1));
v___x_1860_ = lean_box(0);
v___x_1861_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1861_, 0, v_u_1857_);
lean_ctor_set(v___x_1861_, 1, v___x_1860_);
lean_inc_ref(v___x_1861_);
v___x_1862_ = l_Lean_mkConst(v___x_1859_, v___x_1861_);
v___x_1863_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3));
v___x_1864_ = l_Lean_mkConst(v___x_1863_, v___x_1861_);
v___x_1865_ = l_Lean_mkAppB(v___x_1864_, v_type_1856_, v_semiringInst_1858_);
v_expectedInst_1866_ = l_Lean_mkAppB(v___x_1862_, v_type_1856_, v___x_1865_);
v___x_1867_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5));
v___x_1868_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7));
v___x_1869_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1846_, v_inst_1847_, v_inst_1848_, v_inst_1849_, v_type_1856_, v_u_1857_, v___x_1867_, v___x_1868_, v_expectedInst_1866_);
v___x_1870_ = lean_apply_4(v_toBind_1850_, lean_box(0), lean_box(0), v___x_1869_, v___f_1851_);
return v___x_1870_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg(lean_object* v_inst_1871_, lean_object* v_inst_1872_, lean_object* v_inst_1873_, lean_object* v_inst_1874_, lean_object* v_inst_1875_){
_start:
{
lean_object* v_toApplicative_1876_; lean_object* v_toBind_1877_; lean_object* v_getRing_1878_; lean_object* v_modifyRing_1879_; lean_object* v_toPure_1880_; lean_object* v___f_1881_; lean_object* v___f_1882_; lean_object* v___x_1883_; 
v_toApplicative_1876_ = lean_ctor_get(v_inst_1873_, 0);
v_toBind_1877_ = lean_ctor_get(v_inst_1873_, 1);
lean_inc_n(v_toBind_1877_, 3);
v_getRing_1878_ = lean_ctor_get(v_inst_1875_, 0);
lean_inc(v_getRing_1878_);
v_modifyRing_1879_ = lean_ctor_get(v_inst_1875_, 1);
lean_inc(v_modifyRing_1879_);
lean_dec_ref(v_inst_1875_);
v_toPure_1880_ = lean_ctor_get(v_toApplicative_1876_, 1);
lean_inc_n(v_toPure_1880_, 2);
v___f_1881_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1881_, 0, v_toPure_1880_);
lean_closure_set(v___f_1881_, 1, v_modifyRing_1879_);
lean_closure_set(v___f_1881_, 2, v_toBind_1877_);
v___f_1882_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1882_, 0, v_toPure_1880_);
lean_closure_set(v___f_1882_, 1, v_inst_1871_);
lean_closure_set(v___f_1882_, 2, v_inst_1872_);
lean_closure_set(v___f_1882_, 3, v_inst_1873_);
lean_closure_set(v___f_1882_, 4, v_inst_1874_);
lean_closure_set(v___f_1882_, 5, v_toBind_1877_);
lean_closure_set(v___f_1882_, 6, v___f_1881_);
v___x_1883_ = lean_apply_4(v_toBind_1877_, lean_box(0), lean_box(0), v_getRing_1878_, v___f_1882_);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn(lean_object* v_m_1884_, lean_object* v_inst_1885_, lean_object* v_inst_1886_, lean_object* v_inst_1887_, lean_object* v_inst_1888_, lean_object* v_inst_1889_){
_start:
{
lean_object* v___x_1890_; 
v___x_1890_ = l_Lean_Meta_Sym_Arith_getMulFn___redArg(v_inst_1885_, v_inst_1886_, v_inst_1887_, v_inst_1888_, v_inst_1889_);
return v___x_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__0(lean_object* v_subFn_1891_, lean_object* v_s_1892_){
_start:
{
lean_object* v_id_1893_; lean_object* v_type_1894_; lean_object* v_u_1895_; lean_object* v_ringInst_1896_; lean_object* v_semiringInst_1897_; lean_object* v_charInst_x3f_1898_; uint8_t v_symbolicChar_1899_; lean_object* v_addFn_x3f_1900_; lean_object* v_mulFn_x3f_1901_; lean_object* v_negFn_x3f_1902_; lean_object* v_powFn_x3f_1903_; lean_object* v_intCastFn_x3f_1904_; lean_object* v_natCastFn_x3f_1905_; lean_object* v_natSMulFn_x3f_1906_; lean_object* v_intSMulFn_x3f_1907_; lean_object* v_one_x3f_1908_; lean_object* v___x_1910_; uint8_t v_isShared_1911_; uint8_t v_isSharedCheck_1916_; 
v_id_1893_ = lean_ctor_get(v_s_1892_, 0);
v_type_1894_ = lean_ctor_get(v_s_1892_, 1);
v_u_1895_ = lean_ctor_get(v_s_1892_, 2);
v_ringInst_1896_ = lean_ctor_get(v_s_1892_, 3);
v_semiringInst_1897_ = lean_ctor_get(v_s_1892_, 4);
v_charInst_x3f_1898_ = lean_ctor_get(v_s_1892_, 5);
v_symbolicChar_1899_ = lean_ctor_get_uint8(v_s_1892_, sizeof(void*)*16);
v_addFn_x3f_1900_ = lean_ctor_get(v_s_1892_, 6);
v_mulFn_x3f_1901_ = lean_ctor_get(v_s_1892_, 7);
v_negFn_x3f_1902_ = lean_ctor_get(v_s_1892_, 9);
v_powFn_x3f_1903_ = lean_ctor_get(v_s_1892_, 10);
v_intCastFn_x3f_1904_ = lean_ctor_get(v_s_1892_, 11);
v_natCastFn_x3f_1905_ = lean_ctor_get(v_s_1892_, 12);
v_natSMulFn_x3f_1906_ = lean_ctor_get(v_s_1892_, 13);
v_intSMulFn_x3f_1907_ = lean_ctor_get(v_s_1892_, 14);
v_one_x3f_1908_ = lean_ctor_get(v_s_1892_, 15);
v_isSharedCheck_1916_ = !lean_is_exclusive(v_s_1892_);
if (v_isSharedCheck_1916_ == 0)
{
lean_object* v_unused_1917_; 
v_unused_1917_ = lean_ctor_get(v_s_1892_, 8);
lean_dec(v_unused_1917_);
v___x_1910_ = v_s_1892_;
v_isShared_1911_ = v_isSharedCheck_1916_;
goto v_resetjp_1909_;
}
else
{
lean_inc(v_one_x3f_1908_);
lean_inc(v_intSMulFn_x3f_1907_);
lean_inc(v_natSMulFn_x3f_1906_);
lean_inc(v_natCastFn_x3f_1905_);
lean_inc(v_intCastFn_x3f_1904_);
lean_inc(v_powFn_x3f_1903_);
lean_inc(v_negFn_x3f_1902_);
lean_inc(v_mulFn_x3f_1901_);
lean_inc(v_addFn_x3f_1900_);
lean_inc(v_charInst_x3f_1898_);
lean_inc(v_semiringInst_1897_);
lean_inc(v_ringInst_1896_);
lean_inc(v_u_1895_);
lean_inc(v_type_1894_);
lean_inc(v_id_1893_);
lean_dec(v_s_1892_);
v___x_1910_ = lean_box(0);
v_isShared_1911_ = v_isSharedCheck_1916_;
goto v_resetjp_1909_;
}
v_resetjp_1909_:
{
lean_object* v___x_1912_; lean_object* v___x_1914_; 
v___x_1912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1912_, 0, v_subFn_1891_);
if (v_isShared_1911_ == 0)
{
lean_ctor_set(v___x_1910_, 8, v___x_1912_);
v___x_1914_ = v___x_1910_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1915_; 
v_reuseFailAlloc_1915_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1915_, 0, v_id_1893_);
lean_ctor_set(v_reuseFailAlloc_1915_, 1, v_type_1894_);
lean_ctor_set(v_reuseFailAlloc_1915_, 2, v_u_1895_);
lean_ctor_set(v_reuseFailAlloc_1915_, 3, v_ringInst_1896_);
lean_ctor_set(v_reuseFailAlloc_1915_, 4, v_semiringInst_1897_);
lean_ctor_set(v_reuseFailAlloc_1915_, 5, v_charInst_x3f_1898_);
lean_ctor_set(v_reuseFailAlloc_1915_, 6, v_addFn_x3f_1900_);
lean_ctor_set(v_reuseFailAlloc_1915_, 7, v_mulFn_x3f_1901_);
lean_ctor_set(v_reuseFailAlloc_1915_, 8, v___x_1912_);
lean_ctor_set(v_reuseFailAlloc_1915_, 9, v_negFn_x3f_1902_);
lean_ctor_set(v_reuseFailAlloc_1915_, 10, v_powFn_x3f_1903_);
lean_ctor_set(v_reuseFailAlloc_1915_, 11, v_intCastFn_x3f_1904_);
lean_ctor_set(v_reuseFailAlloc_1915_, 12, v_natCastFn_x3f_1905_);
lean_ctor_set(v_reuseFailAlloc_1915_, 13, v_natSMulFn_x3f_1906_);
lean_ctor_set(v_reuseFailAlloc_1915_, 14, v_intSMulFn_x3f_1907_);
lean_ctor_set(v_reuseFailAlloc_1915_, 15, v_one_x3f_1908_);
lean_ctor_set_uint8(v_reuseFailAlloc_1915_, sizeof(void*)*16, v_symbolicChar_1899_);
v___x_1914_ = v_reuseFailAlloc_1915_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
return v___x_1914_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__1(lean_object* v_toPure_1918_, lean_object* v_subFn_1919_, lean_object* v_____r_1920_){
_start:
{
lean_object* v___x_1921_; 
v___x_1921_ = lean_apply_2(v_toPure_1918_, lean_box(0), v_subFn_1919_);
return v___x_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__2(lean_object* v_toPure_1922_, lean_object* v_modifyRing_1923_, lean_object* v_toBind_1924_, lean_object* v_subFn_1925_){
_start:
{
lean_object* v___f_1926_; lean_object* v___f_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; 
lean_inc_ref(v_subFn_1925_);
v___f_1926_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1926_, 0, v_subFn_1925_);
v___f_1927_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1927_, 0, v_toPure_1922_);
lean_closure_set(v___f_1927_, 1, v_subFn_1925_);
v___x_1928_ = lean_apply_1(v_modifyRing_1923_, v___f_1926_);
v___x_1929_ = lean_apply_4(v_toBind_1924_, lean_box(0), lean_box(0), v___x_1928_, v___f_1927_);
return v___x_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3(lean_object* v_toPure_1935_, lean_object* v_inst_1936_, lean_object* v_inst_1937_, lean_object* v_inst_1938_, lean_object* v_inst_1939_, lean_object* v_toBind_1940_, lean_object* v___f_1941_, lean_object* v_ring_1942_){
_start:
{
lean_object* v_subFn_x3f_1943_; 
v_subFn_x3f_1943_ = lean_ctor_get(v_ring_1942_, 8);
if (lean_obj_tag(v_subFn_x3f_1943_) == 1)
{
lean_object* v_val_1944_; lean_object* v___x_1945_; 
lean_inc_ref(v_subFn_x3f_1943_);
lean_dec_ref(v_ring_1942_);
lean_dec(v___f_1941_);
lean_dec(v_toBind_1940_);
lean_dec_ref(v_inst_1939_);
lean_dec_ref(v_inst_1938_);
lean_dec_ref(v_inst_1937_);
lean_dec(v_inst_1936_);
v_val_1944_ = lean_ctor_get(v_subFn_x3f_1943_, 0);
lean_inc(v_val_1944_);
lean_dec_ref_known(v_subFn_x3f_1943_, 1);
v___x_1945_ = lean_apply_2(v_toPure_1935_, lean_box(0), v_val_1944_);
return v___x_1945_;
}
else
{
lean_object* v_type_1946_; lean_object* v_u_1947_; lean_object* v_ringInst_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v_expectedInst_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; 
lean_dec(v_toPure_1935_);
v_type_1946_ = lean_ctor_get(v_ring_1942_, 1);
lean_inc_ref_n(v_type_1946_, 3);
v_u_1947_ = lean_ctor_get(v_ring_1942_, 2);
lean_inc_n(v_u_1947_, 2);
v_ringInst_1948_ = lean_ctor_get(v_ring_1942_, 3);
lean_inc_ref(v_ringInst_1948_);
lean_dec_ref(v_ring_1942_);
v___x_1949_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7));
v___x_1950_ = lean_box(0);
v___x_1951_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1951_, 0, v_u_1947_);
lean_ctor_set(v___x_1951_, 1, v___x_1950_);
lean_inc_ref(v___x_1951_);
v___x_1952_ = l_Lean_mkConst(v___x_1949_, v___x_1951_);
v___x_1953_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0));
v___x_1954_ = l_Lean_mkConst(v___x_1953_, v___x_1951_);
v___x_1955_ = l_Lean_mkAppB(v___x_1954_, v_type_1946_, v_ringInst_1948_);
v_expectedInst_1956_ = l_Lean_mkAppB(v___x_1952_, v_type_1946_, v___x_1955_);
v___x_1957_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3));
v___x_1958_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5));
v___x_1959_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1936_, v_inst_1937_, v_inst_1938_, v_inst_1939_, v_type_1946_, v_u_1947_, v___x_1957_, v___x_1958_, v_expectedInst_1956_);
v___x_1960_ = lean_apply_4(v_toBind_1940_, lean_box(0), lean_box(0), v___x_1959_, v___f_1941_);
return v___x_1960_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg(lean_object* v_inst_1961_, lean_object* v_inst_1962_, lean_object* v_inst_1963_, lean_object* v_inst_1964_, lean_object* v_inst_1965_){
_start:
{
lean_object* v_toApplicative_1966_; lean_object* v_toBind_1967_; lean_object* v_getRing_1968_; lean_object* v_modifyRing_1969_; lean_object* v_toPure_1970_; lean_object* v___f_1971_; lean_object* v___f_1972_; lean_object* v___x_1973_; 
v_toApplicative_1966_ = lean_ctor_get(v_inst_1963_, 0);
v_toBind_1967_ = lean_ctor_get(v_inst_1963_, 1);
lean_inc_n(v_toBind_1967_, 3);
v_getRing_1968_ = lean_ctor_get(v_inst_1965_, 0);
lean_inc(v_getRing_1968_);
v_modifyRing_1969_ = lean_ctor_get(v_inst_1965_, 1);
lean_inc(v_modifyRing_1969_);
lean_dec_ref(v_inst_1965_);
v_toPure_1970_ = lean_ctor_get(v_toApplicative_1966_, 1);
lean_inc_n(v_toPure_1970_, 2);
v___f_1971_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1971_, 0, v_toPure_1970_);
lean_closure_set(v___f_1971_, 1, v_modifyRing_1969_);
lean_closure_set(v___f_1971_, 2, v_toBind_1967_);
v___f_1972_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1972_, 0, v_toPure_1970_);
lean_closure_set(v___f_1972_, 1, v_inst_1961_);
lean_closure_set(v___f_1972_, 2, v_inst_1962_);
lean_closure_set(v___f_1972_, 3, v_inst_1963_);
lean_closure_set(v___f_1972_, 4, v_inst_1964_);
lean_closure_set(v___f_1972_, 5, v_toBind_1967_);
lean_closure_set(v___f_1972_, 6, v___f_1971_);
v___x_1973_ = lean_apply_4(v_toBind_1967_, lean_box(0), lean_box(0), v_getRing_1968_, v___f_1972_);
return v___x_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn(lean_object* v_m_1974_, lean_object* v_inst_1975_, lean_object* v_inst_1976_, lean_object* v_inst_1977_, lean_object* v_inst_1978_, lean_object* v_inst_1979_){
_start:
{
lean_object* v___x_1980_; 
v___x_1980_ = l_Lean_Meta_Sym_Arith_getSubFn___redArg(v_inst_1975_, v_inst_1976_, v_inst_1977_, v_inst_1978_, v_inst_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__0(lean_object* v_negFn_1981_, lean_object* v_s_1982_){
_start:
{
lean_object* v_id_1983_; lean_object* v_type_1984_; lean_object* v_u_1985_; lean_object* v_ringInst_1986_; lean_object* v_semiringInst_1987_; lean_object* v_charInst_x3f_1988_; uint8_t v_symbolicChar_1989_; lean_object* v_addFn_x3f_1990_; lean_object* v_mulFn_x3f_1991_; lean_object* v_subFn_x3f_1992_; lean_object* v_powFn_x3f_1993_; lean_object* v_intCastFn_x3f_1994_; lean_object* v_natCastFn_x3f_1995_; lean_object* v_natSMulFn_x3f_1996_; lean_object* v_intSMulFn_x3f_1997_; lean_object* v_one_x3f_1998_; lean_object* v___x_2000_; uint8_t v_isShared_2001_; uint8_t v_isSharedCheck_2006_; 
v_id_1983_ = lean_ctor_get(v_s_1982_, 0);
v_type_1984_ = lean_ctor_get(v_s_1982_, 1);
v_u_1985_ = lean_ctor_get(v_s_1982_, 2);
v_ringInst_1986_ = lean_ctor_get(v_s_1982_, 3);
v_semiringInst_1987_ = lean_ctor_get(v_s_1982_, 4);
v_charInst_x3f_1988_ = lean_ctor_get(v_s_1982_, 5);
v_symbolicChar_1989_ = lean_ctor_get_uint8(v_s_1982_, sizeof(void*)*16);
v_addFn_x3f_1990_ = lean_ctor_get(v_s_1982_, 6);
v_mulFn_x3f_1991_ = lean_ctor_get(v_s_1982_, 7);
v_subFn_x3f_1992_ = lean_ctor_get(v_s_1982_, 8);
v_powFn_x3f_1993_ = lean_ctor_get(v_s_1982_, 10);
v_intCastFn_x3f_1994_ = lean_ctor_get(v_s_1982_, 11);
v_natCastFn_x3f_1995_ = lean_ctor_get(v_s_1982_, 12);
v_natSMulFn_x3f_1996_ = lean_ctor_get(v_s_1982_, 13);
v_intSMulFn_x3f_1997_ = lean_ctor_get(v_s_1982_, 14);
v_one_x3f_1998_ = lean_ctor_get(v_s_1982_, 15);
v_isSharedCheck_2006_ = !lean_is_exclusive(v_s_1982_);
if (v_isSharedCheck_2006_ == 0)
{
lean_object* v_unused_2007_; 
v_unused_2007_ = lean_ctor_get(v_s_1982_, 9);
lean_dec(v_unused_2007_);
v___x_2000_ = v_s_1982_;
v_isShared_2001_ = v_isSharedCheck_2006_;
goto v_resetjp_1999_;
}
else
{
lean_inc(v_one_x3f_1998_);
lean_inc(v_intSMulFn_x3f_1997_);
lean_inc(v_natSMulFn_x3f_1996_);
lean_inc(v_natCastFn_x3f_1995_);
lean_inc(v_intCastFn_x3f_1994_);
lean_inc(v_powFn_x3f_1993_);
lean_inc(v_subFn_x3f_1992_);
lean_inc(v_mulFn_x3f_1991_);
lean_inc(v_addFn_x3f_1990_);
lean_inc(v_charInst_x3f_1988_);
lean_inc(v_semiringInst_1987_);
lean_inc(v_ringInst_1986_);
lean_inc(v_u_1985_);
lean_inc(v_type_1984_);
lean_inc(v_id_1983_);
lean_dec(v_s_1982_);
v___x_2000_ = lean_box(0);
v_isShared_2001_ = v_isSharedCheck_2006_;
goto v_resetjp_1999_;
}
v_resetjp_1999_:
{
lean_object* v___x_2002_; lean_object* v___x_2004_; 
v___x_2002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2002_, 0, v_negFn_1981_);
if (v_isShared_2001_ == 0)
{
lean_ctor_set(v___x_2000_, 9, v___x_2002_);
v___x_2004_ = v___x_2000_;
goto v_reusejp_2003_;
}
else
{
lean_object* v_reuseFailAlloc_2005_; 
v_reuseFailAlloc_2005_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2005_, 0, v_id_1983_);
lean_ctor_set(v_reuseFailAlloc_2005_, 1, v_type_1984_);
lean_ctor_set(v_reuseFailAlloc_2005_, 2, v_u_1985_);
lean_ctor_set(v_reuseFailAlloc_2005_, 3, v_ringInst_1986_);
lean_ctor_set(v_reuseFailAlloc_2005_, 4, v_semiringInst_1987_);
lean_ctor_set(v_reuseFailAlloc_2005_, 5, v_charInst_x3f_1988_);
lean_ctor_set(v_reuseFailAlloc_2005_, 6, v_addFn_x3f_1990_);
lean_ctor_set(v_reuseFailAlloc_2005_, 7, v_mulFn_x3f_1991_);
lean_ctor_set(v_reuseFailAlloc_2005_, 8, v_subFn_x3f_1992_);
lean_ctor_set(v_reuseFailAlloc_2005_, 9, v___x_2002_);
lean_ctor_set(v_reuseFailAlloc_2005_, 10, v_powFn_x3f_1993_);
lean_ctor_set(v_reuseFailAlloc_2005_, 11, v_intCastFn_x3f_1994_);
lean_ctor_set(v_reuseFailAlloc_2005_, 12, v_natCastFn_x3f_1995_);
lean_ctor_set(v_reuseFailAlloc_2005_, 13, v_natSMulFn_x3f_1996_);
lean_ctor_set(v_reuseFailAlloc_2005_, 14, v_intSMulFn_x3f_1997_);
lean_ctor_set(v_reuseFailAlloc_2005_, 15, v_one_x3f_1998_);
lean_ctor_set_uint8(v_reuseFailAlloc_2005_, sizeof(void*)*16, v_symbolicChar_1989_);
v___x_2004_ = v_reuseFailAlloc_2005_;
goto v_reusejp_2003_;
}
v_reusejp_2003_:
{
return v___x_2004_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__1(lean_object* v_toPure_2008_, lean_object* v_negFn_2009_, lean_object* v_____r_2010_){
_start:
{
lean_object* v___x_2011_; 
v___x_2011_ = lean_apply_2(v_toPure_2008_, lean_box(0), v_negFn_2009_);
return v___x_2011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__2(lean_object* v_toPure_2012_, lean_object* v_modifyRing_2013_, lean_object* v_toBind_2014_, lean_object* v_negFn_2015_){
_start:
{
lean_object* v___f_2016_; lean_object* v___f_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; 
lean_inc_ref(v_negFn_2015_);
v___f_2016_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2016_, 0, v_negFn_2015_);
v___f_2017_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2017_, 0, v_toPure_2012_);
lean_closure_set(v___f_2017_, 1, v_negFn_2015_);
v___x_2018_ = lean_apply_1(v_modifyRing_2013_, v___f_2016_);
v___x_2019_ = lean_apply_4(v_toBind_2014_, lean_box(0), lean_box(0), v___x_2018_, v___f_2017_);
return v___x_2019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3(lean_object* v_toPure_2025_, lean_object* v_inst_2026_, lean_object* v_inst_2027_, lean_object* v_inst_2028_, lean_object* v_inst_2029_, lean_object* v_toBind_2030_, lean_object* v___f_2031_, lean_object* v_ring_2032_){
_start:
{
lean_object* v_negFn_x3f_2033_; 
v_negFn_x3f_2033_ = lean_ctor_get(v_ring_2032_, 9);
if (lean_obj_tag(v_negFn_x3f_2033_) == 1)
{
lean_object* v_val_2034_; lean_object* v___x_2035_; 
lean_inc_ref(v_negFn_x3f_2033_);
lean_dec_ref(v_ring_2032_);
lean_dec(v___f_2031_);
lean_dec(v_toBind_2030_);
lean_dec_ref(v_inst_2029_);
lean_dec_ref(v_inst_2028_);
lean_dec_ref(v_inst_2027_);
lean_dec(v_inst_2026_);
v_val_2034_ = lean_ctor_get(v_negFn_x3f_2033_, 0);
lean_inc(v_val_2034_);
lean_dec_ref_known(v_negFn_x3f_2033_, 1);
v___x_2035_ = lean_apply_2(v_toPure_2025_, lean_box(0), v_val_2034_);
return v___x_2035_;
}
else
{
lean_object* v_type_2036_; lean_object* v_u_2037_; lean_object* v_ringInst_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v_expectedInst_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; 
lean_dec(v_toPure_2025_);
v_type_2036_ = lean_ctor_get(v_ring_2032_, 1);
lean_inc_ref_n(v_type_2036_, 2);
v_u_2037_ = lean_ctor_get(v_ring_2032_, 2);
lean_inc_n(v_u_2037_, 2);
v_ringInst_2038_ = lean_ctor_get(v_ring_2032_, 3);
lean_inc_ref(v_ringInst_2038_);
lean_dec_ref(v_ring_2032_);
v___x_2039_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0));
v___x_2040_ = lean_box(0);
v___x_2041_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2041_, 0, v_u_2037_);
lean_ctor_set(v___x_2041_, 1, v___x_2040_);
v___x_2042_ = l_Lean_mkConst(v___x_2039_, v___x_2041_);
v_expectedInst_2043_ = l_Lean_mkAppB(v___x_2042_, v_type_2036_, v_ringInst_2038_);
v___x_2044_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1));
v___x_2045_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3));
v___x_2046_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_2026_, v_inst_2027_, v_inst_2028_, v_inst_2029_, v_type_2036_, v_u_2037_, v___x_2044_, v___x_2045_, v_expectedInst_2043_);
v___x_2047_ = lean_apply_4(v_toBind_2030_, lean_box(0), lean_box(0), v___x_2046_, v___f_2031_);
return v___x_2047_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg(lean_object* v_inst_2048_, lean_object* v_inst_2049_, lean_object* v_inst_2050_, lean_object* v_inst_2051_, lean_object* v_inst_2052_){
_start:
{
lean_object* v_toApplicative_2053_; lean_object* v_toBind_2054_; lean_object* v_getRing_2055_; lean_object* v_modifyRing_2056_; lean_object* v_toPure_2057_; lean_object* v___f_2058_; lean_object* v___f_2059_; lean_object* v___x_2060_; 
v_toApplicative_2053_ = lean_ctor_get(v_inst_2050_, 0);
v_toBind_2054_ = lean_ctor_get(v_inst_2050_, 1);
lean_inc_n(v_toBind_2054_, 3);
v_getRing_2055_ = lean_ctor_get(v_inst_2052_, 0);
lean_inc(v_getRing_2055_);
v_modifyRing_2056_ = lean_ctor_get(v_inst_2052_, 1);
lean_inc(v_modifyRing_2056_);
lean_dec_ref(v_inst_2052_);
v_toPure_2057_ = lean_ctor_get(v_toApplicative_2053_, 1);
lean_inc_n(v_toPure_2057_, 2);
v___f_2058_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2058_, 0, v_toPure_2057_);
lean_closure_set(v___f_2058_, 1, v_modifyRing_2056_);
lean_closure_set(v___f_2058_, 2, v_toBind_2054_);
v___f_2059_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2059_, 0, v_toPure_2057_);
lean_closure_set(v___f_2059_, 1, v_inst_2048_);
lean_closure_set(v___f_2059_, 2, v_inst_2049_);
lean_closure_set(v___f_2059_, 3, v_inst_2050_);
lean_closure_set(v___f_2059_, 4, v_inst_2051_);
lean_closure_set(v___f_2059_, 5, v_toBind_2054_);
lean_closure_set(v___f_2059_, 6, v___f_2058_);
v___x_2060_ = lean_apply_4(v_toBind_2054_, lean_box(0), lean_box(0), v_getRing_2055_, v___f_2059_);
return v___x_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn(lean_object* v_m_2061_, lean_object* v_inst_2062_, lean_object* v_inst_2063_, lean_object* v_inst_2064_, lean_object* v_inst_2065_, lean_object* v_inst_2066_){
_start:
{
lean_object* v___x_2067_; 
v___x_2067_ = l_Lean_Meta_Sym_Arith_getNegFn___redArg(v_inst_2062_, v_inst_2063_, v_inst_2064_, v_inst_2065_, v_inst_2066_);
return v___x_2067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__0(lean_object* v_powFn_2068_, lean_object* v_s_2069_){
_start:
{
lean_object* v_id_2070_; lean_object* v_type_2071_; lean_object* v_u_2072_; lean_object* v_ringInst_2073_; lean_object* v_semiringInst_2074_; lean_object* v_charInst_x3f_2075_; uint8_t v_symbolicChar_2076_; lean_object* v_addFn_x3f_2077_; lean_object* v_mulFn_x3f_2078_; lean_object* v_subFn_x3f_2079_; lean_object* v_negFn_x3f_2080_; lean_object* v_intCastFn_x3f_2081_; lean_object* v_natCastFn_x3f_2082_; lean_object* v_natSMulFn_x3f_2083_; lean_object* v_intSMulFn_x3f_2084_; lean_object* v_one_x3f_2085_; lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2093_; 
v_id_2070_ = lean_ctor_get(v_s_2069_, 0);
v_type_2071_ = lean_ctor_get(v_s_2069_, 1);
v_u_2072_ = lean_ctor_get(v_s_2069_, 2);
v_ringInst_2073_ = lean_ctor_get(v_s_2069_, 3);
v_semiringInst_2074_ = lean_ctor_get(v_s_2069_, 4);
v_charInst_x3f_2075_ = lean_ctor_get(v_s_2069_, 5);
v_symbolicChar_2076_ = lean_ctor_get_uint8(v_s_2069_, sizeof(void*)*16);
v_addFn_x3f_2077_ = lean_ctor_get(v_s_2069_, 6);
v_mulFn_x3f_2078_ = lean_ctor_get(v_s_2069_, 7);
v_subFn_x3f_2079_ = lean_ctor_get(v_s_2069_, 8);
v_negFn_x3f_2080_ = lean_ctor_get(v_s_2069_, 9);
v_intCastFn_x3f_2081_ = lean_ctor_get(v_s_2069_, 11);
v_natCastFn_x3f_2082_ = lean_ctor_get(v_s_2069_, 12);
v_natSMulFn_x3f_2083_ = lean_ctor_get(v_s_2069_, 13);
v_intSMulFn_x3f_2084_ = lean_ctor_get(v_s_2069_, 14);
v_one_x3f_2085_ = lean_ctor_get(v_s_2069_, 15);
v_isSharedCheck_2093_ = !lean_is_exclusive(v_s_2069_);
if (v_isSharedCheck_2093_ == 0)
{
lean_object* v_unused_2094_; 
v_unused_2094_ = lean_ctor_get(v_s_2069_, 10);
lean_dec(v_unused_2094_);
v___x_2087_ = v_s_2069_;
v_isShared_2088_ = v_isSharedCheck_2093_;
goto v_resetjp_2086_;
}
else
{
lean_inc(v_one_x3f_2085_);
lean_inc(v_intSMulFn_x3f_2084_);
lean_inc(v_natSMulFn_x3f_2083_);
lean_inc(v_natCastFn_x3f_2082_);
lean_inc(v_intCastFn_x3f_2081_);
lean_inc(v_negFn_x3f_2080_);
lean_inc(v_subFn_x3f_2079_);
lean_inc(v_mulFn_x3f_2078_);
lean_inc(v_addFn_x3f_2077_);
lean_inc(v_charInst_x3f_2075_);
lean_inc(v_semiringInst_2074_);
lean_inc(v_ringInst_2073_);
lean_inc(v_u_2072_);
lean_inc(v_type_2071_);
lean_inc(v_id_2070_);
lean_dec(v_s_2069_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2093_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v___x_2089_; lean_object* v___x_2091_; 
v___x_2089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2089_, 0, v_powFn_2068_);
if (v_isShared_2088_ == 0)
{
lean_ctor_set(v___x_2087_, 10, v___x_2089_);
v___x_2091_ = v___x_2087_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v_id_2070_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v_type_2071_);
lean_ctor_set(v_reuseFailAlloc_2092_, 2, v_u_2072_);
lean_ctor_set(v_reuseFailAlloc_2092_, 3, v_ringInst_2073_);
lean_ctor_set(v_reuseFailAlloc_2092_, 4, v_semiringInst_2074_);
lean_ctor_set(v_reuseFailAlloc_2092_, 5, v_charInst_x3f_2075_);
lean_ctor_set(v_reuseFailAlloc_2092_, 6, v_addFn_x3f_2077_);
lean_ctor_set(v_reuseFailAlloc_2092_, 7, v_mulFn_x3f_2078_);
lean_ctor_set(v_reuseFailAlloc_2092_, 8, v_subFn_x3f_2079_);
lean_ctor_set(v_reuseFailAlloc_2092_, 9, v_negFn_x3f_2080_);
lean_ctor_set(v_reuseFailAlloc_2092_, 10, v___x_2089_);
lean_ctor_set(v_reuseFailAlloc_2092_, 11, v_intCastFn_x3f_2081_);
lean_ctor_set(v_reuseFailAlloc_2092_, 12, v_natCastFn_x3f_2082_);
lean_ctor_set(v_reuseFailAlloc_2092_, 13, v_natSMulFn_x3f_2083_);
lean_ctor_set(v_reuseFailAlloc_2092_, 14, v_intSMulFn_x3f_2084_);
lean_ctor_set(v_reuseFailAlloc_2092_, 15, v_one_x3f_2085_);
lean_ctor_set_uint8(v_reuseFailAlloc_2092_, sizeof(void*)*16, v_symbolicChar_2076_);
v___x_2091_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
return v___x_2091_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1(lean_object* v_toPure_2095_, lean_object* v_powFn_2096_, lean_object* v_____r_2097_){
_start:
{
lean_object* v___x_2098_; 
v___x_2098_ = lean_apply_2(v_toPure_2095_, lean_box(0), v_powFn_2096_);
return v___x_2098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__2(lean_object* v_toPure_2099_, lean_object* v_modifyRing_2100_, lean_object* v_toBind_2101_, lean_object* v_powFn_2102_){
_start:
{
lean_object* v___f_2103_; lean_object* v___f_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
lean_inc_ref(v_powFn_2102_);
v___f_2103_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2103_, 0, v_powFn_2102_);
v___f_2104_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2104_, 0, v_toPure_2099_);
lean_closure_set(v___f_2104_, 1, v_powFn_2102_);
v___x_2105_ = lean_apply_1(v_modifyRing_2100_, v___f_2103_);
v___x_2106_ = lean_apply_4(v_toBind_2101_, lean_box(0), lean_box(0), v___x_2105_, v___f_2104_);
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__3(lean_object* v_toPure_2107_, lean_object* v_inst_2108_, lean_object* v_inst_2109_, lean_object* v_inst_2110_, lean_object* v_inst_2111_, lean_object* v_toBind_2112_, lean_object* v___f_2113_, lean_object* v_ring_2114_){
_start:
{
lean_object* v_powFn_x3f_2115_; 
v_powFn_x3f_2115_ = lean_ctor_get(v_ring_2114_, 10);
if (lean_obj_tag(v_powFn_x3f_2115_) == 1)
{
lean_object* v_val_2116_; lean_object* v___x_2117_; 
lean_inc_ref(v_powFn_x3f_2115_);
lean_dec_ref(v_ring_2114_);
lean_dec(v___f_2113_);
lean_dec(v_toBind_2112_);
lean_dec_ref(v_inst_2111_);
lean_dec_ref(v_inst_2110_);
lean_dec_ref(v_inst_2109_);
lean_dec(v_inst_2108_);
v_val_2116_ = lean_ctor_get(v_powFn_x3f_2115_, 0);
lean_inc(v_val_2116_);
lean_dec_ref_known(v_powFn_x3f_2115_, 1);
v___x_2117_ = lean_apply_2(v_toPure_2107_, lean_box(0), v_val_2116_);
return v___x_2117_;
}
else
{
lean_object* v_type_2118_; lean_object* v_u_2119_; lean_object* v_semiringInst_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; 
lean_dec(v_toPure_2107_);
v_type_2118_ = lean_ctor_get(v_ring_2114_, 1);
lean_inc_ref(v_type_2118_);
v_u_2119_ = lean_ctor_get(v_ring_2114_, 2);
lean_inc(v_u_2119_);
v_semiringInst_2120_ = lean_ctor_get(v_ring_2114_, 4);
lean_inc_ref(v_semiringInst_2120_);
lean_dec_ref(v_ring_2114_);
v___x_2121_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_2108_, v_inst_2109_, v_inst_2110_, v_inst_2111_, v_u_2119_, v_type_2118_, v_semiringInst_2120_);
v___x_2122_ = lean_apply_4(v_toBind_2112_, lean_box(0), lean_box(0), v___x_2121_, v___f_2113_);
return v___x_2122_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg(lean_object* v_inst_2123_, lean_object* v_inst_2124_, lean_object* v_inst_2125_, lean_object* v_inst_2126_, lean_object* v_inst_2127_){
_start:
{
lean_object* v_toApplicative_2128_; lean_object* v_toBind_2129_; lean_object* v_getRing_2130_; lean_object* v_modifyRing_2131_; lean_object* v_toPure_2132_; lean_object* v___f_2133_; lean_object* v___f_2134_; lean_object* v___x_2135_; 
v_toApplicative_2128_ = lean_ctor_get(v_inst_2125_, 0);
v_toBind_2129_ = lean_ctor_get(v_inst_2125_, 1);
lean_inc_n(v_toBind_2129_, 3);
v_getRing_2130_ = lean_ctor_get(v_inst_2127_, 0);
lean_inc(v_getRing_2130_);
v_modifyRing_2131_ = lean_ctor_get(v_inst_2127_, 1);
lean_inc(v_modifyRing_2131_);
lean_dec_ref(v_inst_2127_);
v_toPure_2132_ = lean_ctor_get(v_toApplicative_2128_, 1);
lean_inc_n(v_toPure_2132_, 2);
v___f_2133_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2133_, 0, v_toPure_2132_);
lean_closure_set(v___f_2133_, 1, v_modifyRing_2131_);
lean_closure_set(v___f_2133_, 2, v_toBind_2129_);
v___f_2134_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2134_, 0, v_toPure_2132_);
lean_closure_set(v___f_2134_, 1, v_inst_2123_);
lean_closure_set(v___f_2134_, 2, v_inst_2124_);
lean_closure_set(v___f_2134_, 3, v_inst_2125_);
lean_closure_set(v___f_2134_, 4, v_inst_2126_);
lean_closure_set(v___f_2134_, 5, v_toBind_2129_);
lean_closure_set(v___f_2134_, 6, v___f_2133_);
v___x_2135_ = lean_apply_4(v_toBind_2129_, lean_box(0), lean_box(0), v_getRing_2130_, v___f_2134_);
return v___x_2135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn(lean_object* v_m_2136_, lean_object* v_inst_2137_, lean_object* v_inst_2138_, lean_object* v_inst_2139_, lean_object* v_inst_2140_, lean_object* v_inst_2141_){
_start:
{
lean_object* v___x_2142_; 
v___x_2142_ = l_Lean_Meta_Sym_Arith_getPowFn___redArg(v_inst_2137_, v_inst_2138_, v_inst_2139_, v_inst_2140_, v_inst_2141_);
return v___x_2142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__0(lean_object* v_intCastFn_2143_, lean_object* v_s_2144_){
_start:
{
lean_object* v_id_2145_; lean_object* v_type_2146_; lean_object* v_u_2147_; lean_object* v_ringInst_2148_; lean_object* v_semiringInst_2149_; lean_object* v_charInst_x3f_2150_; uint8_t v_symbolicChar_2151_; lean_object* v_addFn_x3f_2152_; lean_object* v_mulFn_x3f_2153_; lean_object* v_subFn_x3f_2154_; lean_object* v_negFn_x3f_2155_; lean_object* v_powFn_x3f_2156_; lean_object* v_natCastFn_x3f_2157_; lean_object* v_natSMulFn_x3f_2158_; lean_object* v_intSMulFn_x3f_2159_; lean_object* v_one_x3f_2160_; lean_object* v___x_2162_; uint8_t v_isShared_2163_; uint8_t v_isSharedCheck_2168_; 
v_id_2145_ = lean_ctor_get(v_s_2144_, 0);
v_type_2146_ = lean_ctor_get(v_s_2144_, 1);
v_u_2147_ = lean_ctor_get(v_s_2144_, 2);
v_ringInst_2148_ = lean_ctor_get(v_s_2144_, 3);
v_semiringInst_2149_ = lean_ctor_get(v_s_2144_, 4);
v_charInst_x3f_2150_ = lean_ctor_get(v_s_2144_, 5);
v_symbolicChar_2151_ = lean_ctor_get_uint8(v_s_2144_, sizeof(void*)*16);
v_addFn_x3f_2152_ = lean_ctor_get(v_s_2144_, 6);
v_mulFn_x3f_2153_ = lean_ctor_get(v_s_2144_, 7);
v_subFn_x3f_2154_ = lean_ctor_get(v_s_2144_, 8);
v_negFn_x3f_2155_ = lean_ctor_get(v_s_2144_, 9);
v_powFn_x3f_2156_ = lean_ctor_get(v_s_2144_, 10);
v_natCastFn_x3f_2157_ = lean_ctor_get(v_s_2144_, 12);
v_natSMulFn_x3f_2158_ = lean_ctor_get(v_s_2144_, 13);
v_intSMulFn_x3f_2159_ = lean_ctor_get(v_s_2144_, 14);
v_one_x3f_2160_ = lean_ctor_get(v_s_2144_, 15);
v_isSharedCheck_2168_ = !lean_is_exclusive(v_s_2144_);
if (v_isSharedCheck_2168_ == 0)
{
lean_object* v_unused_2169_; 
v_unused_2169_ = lean_ctor_get(v_s_2144_, 11);
lean_dec(v_unused_2169_);
v___x_2162_ = v_s_2144_;
v_isShared_2163_ = v_isSharedCheck_2168_;
goto v_resetjp_2161_;
}
else
{
lean_inc(v_one_x3f_2160_);
lean_inc(v_intSMulFn_x3f_2159_);
lean_inc(v_natSMulFn_x3f_2158_);
lean_inc(v_natCastFn_x3f_2157_);
lean_inc(v_powFn_x3f_2156_);
lean_inc(v_negFn_x3f_2155_);
lean_inc(v_subFn_x3f_2154_);
lean_inc(v_mulFn_x3f_2153_);
lean_inc(v_addFn_x3f_2152_);
lean_inc(v_charInst_x3f_2150_);
lean_inc(v_semiringInst_2149_);
lean_inc(v_ringInst_2148_);
lean_inc(v_u_2147_);
lean_inc(v_type_2146_);
lean_inc(v_id_2145_);
lean_dec(v_s_2144_);
v___x_2162_ = lean_box(0);
v_isShared_2163_ = v_isSharedCheck_2168_;
goto v_resetjp_2161_;
}
v_resetjp_2161_:
{
lean_object* v___x_2164_; lean_object* v___x_2166_; 
v___x_2164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2164_, 0, v_intCastFn_2143_);
if (v_isShared_2163_ == 0)
{
lean_ctor_set(v___x_2162_, 11, v___x_2164_);
v___x_2166_ = v___x_2162_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v_id_2145_);
lean_ctor_set(v_reuseFailAlloc_2167_, 1, v_type_2146_);
lean_ctor_set(v_reuseFailAlloc_2167_, 2, v_u_2147_);
lean_ctor_set(v_reuseFailAlloc_2167_, 3, v_ringInst_2148_);
lean_ctor_set(v_reuseFailAlloc_2167_, 4, v_semiringInst_2149_);
lean_ctor_set(v_reuseFailAlloc_2167_, 5, v_charInst_x3f_2150_);
lean_ctor_set(v_reuseFailAlloc_2167_, 6, v_addFn_x3f_2152_);
lean_ctor_set(v_reuseFailAlloc_2167_, 7, v_mulFn_x3f_2153_);
lean_ctor_set(v_reuseFailAlloc_2167_, 8, v_subFn_x3f_2154_);
lean_ctor_set(v_reuseFailAlloc_2167_, 9, v_negFn_x3f_2155_);
lean_ctor_set(v_reuseFailAlloc_2167_, 10, v_powFn_x3f_2156_);
lean_ctor_set(v_reuseFailAlloc_2167_, 11, v___x_2164_);
lean_ctor_set(v_reuseFailAlloc_2167_, 12, v_natCastFn_x3f_2157_);
lean_ctor_set(v_reuseFailAlloc_2167_, 13, v_natSMulFn_x3f_2158_);
lean_ctor_set(v_reuseFailAlloc_2167_, 14, v_intSMulFn_x3f_2159_);
lean_ctor_set(v_reuseFailAlloc_2167_, 15, v_one_x3f_2160_);
lean_ctor_set_uint8(v_reuseFailAlloc_2167_, sizeof(void*)*16, v_symbolicChar_2151_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__1(lean_object* v_toPure_2170_, lean_object* v_intCastFn_2171_, lean_object* v_____r_2172_){
_start:
{
lean_object* v___x_2173_; 
v___x_2173_ = lean_apply_2(v_toPure_2170_, lean_box(0), v_intCastFn_2171_);
return v___x_2173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__2(lean_object* v_toPure_2174_, lean_object* v_modifyRing_2175_, lean_object* v_toBind_2176_, lean_object* v_intCastFn_2177_){
_start:
{
lean_object* v___f_2178_; lean_object* v___f_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; 
lean_inc_ref(v_intCastFn_2177_);
v___f_2178_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2178_, 0, v_intCastFn_2177_);
v___f_2179_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2179_, 0, v_toPure_2174_);
lean_closure_set(v___f_2179_, 1, v_intCastFn_2177_);
v___x_2180_ = lean_apply_1(v_modifyRing_2175_, v___f_2178_);
v___x_2181_ = lean_apply_4(v_toBind_2176_, lean_box(0), lean_box(0), v___x_2180_, v___f_2179_);
return v___x_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__3(lean_object* v___x_2182_, lean_object* v___x_2183_, lean_object* v___x_2184_, lean_object* v_type_2185_, lean_object* v_canonExpr_2186_, lean_object* v_toBind_2187_, lean_object* v___f_2188_, lean_object* v_inst_2189_){
_start:
{
lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; 
v___x_2190_ = l_Lean_Name_mkStr2(v___x_2182_, v___x_2183_);
v___x_2191_ = l_Lean_mkConst(v___x_2190_, v___x_2184_);
v___x_2192_ = l_Lean_mkAppB(v___x_2191_, v_type_2185_, v_inst_2189_);
v___x_2193_ = lean_apply_1(v_canonExpr_2186_, v___x_2192_);
v___x_2194_ = lean_apply_4(v_toBind_2187_, lean_box(0), lean_box(0), v___x_2193_, v___f_2188_);
return v___x_2194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7(lean_object* v_toPure_2200_, lean_object* v_inst_x27_2201_, lean_object* v_toBind_2202_, lean_object* v___f_2203_, lean_object* v___f_2204_, lean_object* v_inst_2205_, lean_object* v_____do__lift_2206_){
_start:
{
if (!lean_is_scalar(v_____do__lift_2206_))
{
lean_object* v_val_2209_; lean_object* v___f_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
lean_dec(v___f_2203_);
v_val_2209_ = lean_ctor_get(v_____do__lift_2206_, 0);
lean_inc_n(v_val_2209_, 2);
lean_dec_ref_known(v_____do__lift_2206_, 1);
lean_inc(v_toBind_2202_);
v___f_2210_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2210_, 0, v_toPure_2200_);
lean_closure_set(v___f_2210_, 1, v_val_2209_);
lean_closure_set(v___f_2210_, 2, v_toBind_2202_);
lean_closure_set(v___f_2210_, 3, v___f_2204_);
v___x_2211_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__2));
v___x_2212_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_2212_, 0, v___x_2211_);
lean_closure_set(v___x_2212_, 1, v_val_2209_);
lean_closure_set(v___x_2212_, 2, v_inst_x27_2201_);
v___x_2213_ = lean_apply_2(v_inst_2205_, lean_box(0), v___x_2212_);
v___x_2214_ = lean_apply_4(v_toBind_2202_, lean_box(0), lean_box(0), v___x_2213_, v___f_2210_);
return v___x_2214_;
}
else
{
lean_object* v___x_2207_; lean_object* v___x_2208_; 
lean_dec(v_inst_2205_);
lean_dec(v___f_2204_);
v___x_2207_ = lean_apply_2(v_toPure_2200_, lean_box(0), v_inst_x27_2201_);
v___x_2208_ = lean_apply_4(v_toBind_2202_, lean_box(0), lean_box(0), v___x_2207_, v___f_2203_);
return v___x_2208_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4(lean_object* v_toPure_2224_, lean_object* v_inst_2225_, lean_object* v_toBind_2226_, lean_object* v___f_2227_, lean_object* v_inst_2228_, lean_object* v_ring_2229_){
_start:
{
lean_object* v_intCastFn_x3f_2230_; 
v_intCastFn_x3f_2230_ = lean_ctor_get(v_ring_2229_, 11);
if (lean_obj_tag(v_intCastFn_x3f_2230_) == 1)
{
lean_object* v_val_2231_; lean_object* v___x_2232_; 
lean_inc_ref(v_intCastFn_x3f_2230_);
lean_dec_ref(v_ring_2229_);
lean_dec(v_inst_2228_);
lean_dec(v___f_2227_);
lean_dec(v_toBind_2226_);
lean_dec_ref(v_inst_2225_);
v_val_2231_ = lean_ctor_get(v_intCastFn_x3f_2230_, 0);
lean_inc(v_val_2231_);
lean_dec_ref_known(v_intCastFn_x3f_2230_, 1);
v___x_2232_ = lean_apply_2(v_toPure_2224_, lean_box(0), v_val_2231_);
return v___x_2232_;
}
else
{
lean_object* v_type_2233_; lean_object* v_u_2234_; lean_object* v_ringInst_2235_; lean_object* v_canonExpr_2236_; lean_object* v_synthInstance_x3f_2237_; lean_object* v___x_2239_; uint8_t v_isShared_2240_; uint8_t v_isSharedCheck_2258_; 
v_type_2233_ = lean_ctor_get(v_ring_2229_, 1);
lean_inc_ref(v_type_2233_);
v_u_2234_ = lean_ctor_get(v_ring_2229_, 2);
lean_inc(v_u_2234_);
v_ringInst_2235_ = lean_ctor_get(v_ring_2229_, 3);
lean_inc_ref(v_ringInst_2235_);
lean_dec_ref(v_ring_2229_);
v_canonExpr_2236_ = lean_ctor_get(v_inst_2225_, 0);
v_synthInstance_x3f_2237_ = lean_ctor_get(v_inst_2225_, 1);
v_isSharedCheck_2258_ = !lean_is_exclusive(v_inst_2225_);
if (v_isSharedCheck_2258_ == 0)
{
v___x_2239_ = v_inst_2225_;
v_isShared_2240_ = v_isSharedCheck_2258_;
goto v_resetjp_2238_;
}
else
{
lean_inc(v_synthInstance_x3f_2237_);
lean_inc(v_canonExpr_2236_);
lean_dec(v_inst_2225_);
v___x_2239_ = lean_box(0);
v_isShared_2240_ = v_isSharedCheck_2258_;
goto v_resetjp_2238_;
}
v_resetjp_2238_:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2245_; 
v___x_2241_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__0));
v___x_2242_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1));
v___x_2243_ = lean_box(0);
if (v_isShared_2240_ == 0)
{
lean_ctor_set_tag(v___x_2239_, 1);
lean_ctor_set(v___x_2239_, 1, v___x_2243_);
lean_ctor_set(v___x_2239_, 0, v_u_2234_);
v___x_2245_ = v___x_2239_;
goto v_reusejp_2244_;
}
else
{
lean_object* v_reuseFailAlloc_2257_; 
v_reuseFailAlloc_2257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2257_, 0, v_u_2234_);
lean_ctor_set(v_reuseFailAlloc_2257_, 1, v___x_2243_);
v___x_2245_ = v_reuseFailAlloc_2257_;
goto v_reusejp_2244_;
}
v_reusejp_2244_:
{
lean_object* v___x_2246_; lean_object* v_inst_x27_2247_; lean_object* v___x_2248_; lean_object* v___f_2249_; lean_object* v___f_2250_; lean_object* v___f_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v_instType_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
lean_inc_ref_n(v___x_2245_, 2);
v___x_2246_ = l_Lean_mkConst(v___x_2242_, v___x_2245_);
lean_inc_ref_n(v_type_2233_, 2);
v_inst_x27_2247_ = l_Lean_mkAppB(v___x_2246_, v_type_2233_, v_ringInst_2235_);
v___x_2248_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__2));
lean_inc_n(v_toBind_2226_, 2);
v___f_2249_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2249_, 0, v___x_2248_);
lean_closure_set(v___f_2249_, 1, v___x_2241_);
lean_closure_set(v___f_2249_, 2, v___x_2245_);
lean_closure_set(v___f_2249_, 3, v_type_2233_);
lean_closure_set(v___f_2249_, 4, v_canonExpr_2236_);
lean_closure_set(v___f_2249_, 5, v_toBind_2226_);
lean_closure_set(v___f_2249_, 6, v___f_2227_);
v___f_2250_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2250_, 0, v___f_2249_);
lean_inc_ref(v___f_2250_);
v___f_2251_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7), 7, 6);
lean_closure_set(v___f_2251_, 0, v_toPure_2224_);
lean_closure_set(v___f_2251_, 1, v_inst_x27_2247_);
lean_closure_set(v___f_2251_, 2, v_toBind_2226_);
lean_closure_set(v___f_2251_, 3, v___f_2250_);
lean_closure_set(v___f_2251_, 4, v___f_2250_);
lean_closure_set(v___f_2251_, 5, v_inst_2228_);
v___x_2252_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__3));
v___x_2253_ = l_Lean_mkConst(v___x_2252_, v___x_2245_);
v_instType_2254_ = l_Lean_Expr_app___override(v___x_2253_, v_type_2233_);
v___x_2255_ = lean_apply_1(v_synthInstance_x3f_2237_, v_instType_2254_);
v___x_2256_ = lean_apply_4(v_toBind_2226_, lean_box(0), lean_box(0), v___x_2255_, v___f_2251_);
return v___x_2256_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(lean_object* v_inst_2259_, lean_object* v_inst_2260_, lean_object* v_inst_2261_, lean_object* v_inst_2262_){
_start:
{
lean_object* v_toApplicative_2263_; lean_object* v_toBind_2264_; lean_object* v_getRing_2265_; lean_object* v_modifyRing_2266_; lean_object* v_toPure_2267_; lean_object* v___f_2268_; lean_object* v___f_2269_; lean_object* v___x_2270_; 
v_toApplicative_2263_ = lean_ctor_get(v_inst_2260_, 0);
lean_inc_ref(v_toApplicative_2263_);
v_toBind_2264_ = lean_ctor_get(v_inst_2260_, 1);
lean_inc_n(v_toBind_2264_, 3);
lean_dec_ref(v_inst_2260_);
v_getRing_2265_ = lean_ctor_get(v_inst_2262_, 0);
lean_inc(v_getRing_2265_);
v_modifyRing_2266_ = lean_ctor_get(v_inst_2262_, 1);
lean_inc(v_modifyRing_2266_);
lean_dec_ref(v_inst_2262_);
v_toPure_2267_ = lean_ctor_get(v_toApplicative_2263_, 1);
lean_inc_n(v_toPure_2267_, 2);
lean_dec_ref(v_toApplicative_2263_);
v___f_2268_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2268_, 0, v_toPure_2267_);
lean_closure_set(v___f_2268_, 1, v_modifyRing_2266_);
lean_closure_set(v___f_2268_, 2, v_toBind_2264_);
v___f_2269_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4), 6, 5);
lean_closure_set(v___f_2269_, 0, v_toPure_2267_);
lean_closure_set(v___f_2269_, 1, v_inst_2261_);
lean_closure_set(v___f_2269_, 2, v_toBind_2264_);
lean_closure_set(v___f_2269_, 3, v___f_2268_);
lean_closure_set(v___f_2269_, 4, v_inst_2259_);
v___x_2270_ = lean_apply_4(v_toBind_2264_, lean_box(0), lean_box(0), v_getRing_2265_, v___f_2269_);
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn(lean_object* v_m_2271_, lean_object* v_inst_2272_, lean_object* v_inst_2273_, lean_object* v_inst_2274_, lean_object* v_inst_2275_){
_start:
{
lean_object* v___x_2276_; 
v___x_2276_ = l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(v_inst_2272_, v_inst_2273_, v_inst_2274_, v_inst_2275_);
return v___x_2276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__0(lean_object* v_natCastFn_2277_, lean_object* v_s_2278_){
_start:
{
lean_object* v_id_2279_; lean_object* v_type_2280_; lean_object* v_u_2281_; lean_object* v_ringInst_2282_; lean_object* v_semiringInst_2283_; lean_object* v_charInst_x3f_2284_; uint8_t v_symbolicChar_2285_; lean_object* v_addFn_x3f_2286_; lean_object* v_mulFn_x3f_2287_; lean_object* v_subFn_x3f_2288_; lean_object* v_negFn_x3f_2289_; lean_object* v_powFn_x3f_2290_; lean_object* v_intCastFn_x3f_2291_; lean_object* v_natSMulFn_x3f_2292_; lean_object* v_intSMulFn_x3f_2293_; lean_object* v_one_x3f_2294_; lean_object* v___x_2296_; uint8_t v_isShared_2297_; uint8_t v_isSharedCheck_2302_; 
v_id_2279_ = lean_ctor_get(v_s_2278_, 0);
v_type_2280_ = lean_ctor_get(v_s_2278_, 1);
v_u_2281_ = lean_ctor_get(v_s_2278_, 2);
v_ringInst_2282_ = lean_ctor_get(v_s_2278_, 3);
v_semiringInst_2283_ = lean_ctor_get(v_s_2278_, 4);
v_charInst_x3f_2284_ = lean_ctor_get(v_s_2278_, 5);
v_symbolicChar_2285_ = lean_ctor_get_uint8(v_s_2278_, sizeof(void*)*16);
v_addFn_x3f_2286_ = lean_ctor_get(v_s_2278_, 6);
v_mulFn_x3f_2287_ = lean_ctor_get(v_s_2278_, 7);
v_subFn_x3f_2288_ = lean_ctor_get(v_s_2278_, 8);
v_negFn_x3f_2289_ = lean_ctor_get(v_s_2278_, 9);
v_powFn_x3f_2290_ = lean_ctor_get(v_s_2278_, 10);
v_intCastFn_x3f_2291_ = lean_ctor_get(v_s_2278_, 11);
v_natSMulFn_x3f_2292_ = lean_ctor_get(v_s_2278_, 13);
v_intSMulFn_x3f_2293_ = lean_ctor_get(v_s_2278_, 14);
v_one_x3f_2294_ = lean_ctor_get(v_s_2278_, 15);
v_isSharedCheck_2302_ = !lean_is_exclusive(v_s_2278_);
if (v_isSharedCheck_2302_ == 0)
{
lean_object* v_unused_2303_; 
v_unused_2303_ = lean_ctor_get(v_s_2278_, 12);
lean_dec(v_unused_2303_);
v___x_2296_ = v_s_2278_;
v_isShared_2297_ = v_isSharedCheck_2302_;
goto v_resetjp_2295_;
}
else
{
lean_inc(v_one_x3f_2294_);
lean_inc(v_intSMulFn_x3f_2293_);
lean_inc(v_natSMulFn_x3f_2292_);
lean_inc(v_intCastFn_x3f_2291_);
lean_inc(v_powFn_x3f_2290_);
lean_inc(v_negFn_x3f_2289_);
lean_inc(v_subFn_x3f_2288_);
lean_inc(v_mulFn_x3f_2287_);
lean_inc(v_addFn_x3f_2286_);
lean_inc(v_charInst_x3f_2284_);
lean_inc(v_semiringInst_2283_);
lean_inc(v_ringInst_2282_);
lean_inc(v_u_2281_);
lean_inc(v_type_2280_);
lean_inc(v_id_2279_);
lean_dec(v_s_2278_);
v___x_2296_ = lean_box(0);
v_isShared_2297_ = v_isSharedCheck_2302_;
goto v_resetjp_2295_;
}
v_resetjp_2295_:
{
lean_object* v___x_2298_; lean_object* v___x_2300_; 
v___x_2298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2298_, 0, v_natCastFn_2277_);
if (v_isShared_2297_ == 0)
{
lean_ctor_set(v___x_2296_, 12, v___x_2298_);
v___x_2300_ = v___x_2296_;
goto v_reusejp_2299_;
}
else
{
lean_object* v_reuseFailAlloc_2301_; 
v_reuseFailAlloc_2301_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2301_, 0, v_id_2279_);
lean_ctor_set(v_reuseFailAlloc_2301_, 1, v_type_2280_);
lean_ctor_set(v_reuseFailAlloc_2301_, 2, v_u_2281_);
lean_ctor_set(v_reuseFailAlloc_2301_, 3, v_ringInst_2282_);
lean_ctor_set(v_reuseFailAlloc_2301_, 4, v_semiringInst_2283_);
lean_ctor_set(v_reuseFailAlloc_2301_, 5, v_charInst_x3f_2284_);
lean_ctor_set(v_reuseFailAlloc_2301_, 6, v_addFn_x3f_2286_);
lean_ctor_set(v_reuseFailAlloc_2301_, 7, v_mulFn_x3f_2287_);
lean_ctor_set(v_reuseFailAlloc_2301_, 8, v_subFn_x3f_2288_);
lean_ctor_set(v_reuseFailAlloc_2301_, 9, v_negFn_x3f_2289_);
lean_ctor_set(v_reuseFailAlloc_2301_, 10, v_powFn_x3f_2290_);
lean_ctor_set(v_reuseFailAlloc_2301_, 11, v_intCastFn_x3f_2291_);
lean_ctor_set(v_reuseFailAlloc_2301_, 12, v___x_2298_);
lean_ctor_set(v_reuseFailAlloc_2301_, 13, v_natSMulFn_x3f_2292_);
lean_ctor_set(v_reuseFailAlloc_2301_, 14, v_intSMulFn_x3f_2293_);
lean_ctor_set(v_reuseFailAlloc_2301_, 15, v_one_x3f_2294_);
lean_ctor_set_uint8(v_reuseFailAlloc_2301_, sizeof(void*)*16, v_symbolicChar_2285_);
v___x_2300_ = v_reuseFailAlloc_2301_;
goto v_reusejp_2299_;
}
v_reusejp_2299_:
{
return v___x_2300_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1(lean_object* v_toPure_2304_, lean_object* v_natCastFn_2305_, lean_object* v_____r_2306_){
_start:
{
lean_object* v___x_2307_; 
v___x_2307_ = lean_apply_2(v_toPure_2304_, lean_box(0), v_natCastFn_2305_);
return v___x_2307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__2(lean_object* v_toPure_2308_, lean_object* v_modifyRing_2309_, lean_object* v_toBind_2310_, lean_object* v_natCastFn_2311_){
_start:
{
lean_object* v___f_2312_; lean_object* v___f_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; 
lean_inc_ref(v_natCastFn_2311_);
v___f_2312_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2312_, 0, v_natCastFn_2311_);
v___f_2313_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2313_, 0, v_toPure_2308_);
lean_closure_set(v___f_2313_, 1, v_natCastFn_2311_);
v___x_2314_ = lean_apply_1(v_modifyRing_2309_, v___f_2312_);
v___x_2315_ = lean_apply_4(v_toBind_2310_, lean_box(0), lean_box(0), v___x_2314_, v___f_2313_);
return v___x_2315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__3(lean_object* v_toPure_2316_, lean_object* v_inst_2317_, lean_object* v_inst_2318_, lean_object* v_inst_2319_, lean_object* v_toBind_2320_, lean_object* v___f_2321_, lean_object* v_ring_2322_){
_start:
{
lean_object* v_natCastFn_x3f_2323_; 
v_natCastFn_x3f_2323_ = lean_ctor_get(v_ring_2322_, 12);
if (lean_obj_tag(v_natCastFn_x3f_2323_) == 1)
{
lean_object* v_val_2324_; lean_object* v___x_2325_; 
lean_inc_ref(v_natCastFn_x3f_2323_);
lean_dec_ref(v_ring_2322_);
lean_dec(v___f_2321_);
lean_dec(v_toBind_2320_);
lean_dec_ref(v_inst_2319_);
lean_dec_ref(v_inst_2318_);
lean_dec(v_inst_2317_);
v_val_2324_ = lean_ctor_get(v_natCastFn_x3f_2323_, 0);
lean_inc(v_val_2324_);
lean_dec_ref_known(v_natCastFn_x3f_2323_, 1);
v___x_2325_ = lean_apply_2(v_toPure_2316_, lean_box(0), v_val_2324_);
return v___x_2325_;
}
else
{
lean_object* v_type_2326_; lean_object* v_u_2327_; lean_object* v_semiringInst_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; 
lean_dec(v_toPure_2316_);
v_type_2326_ = lean_ctor_get(v_ring_2322_, 1);
lean_inc_ref(v_type_2326_);
v_u_2327_ = lean_ctor_get(v_ring_2322_, 2);
lean_inc(v_u_2327_);
v_semiringInst_2328_ = lean_ctor_get(v_ring_2322_, 4);
lean_inc_ref(v_semiringInst_2328_);
lean_dec_ref(v_ring_2322_);
v___x_2329_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_2317_, v_inst_2318_, v_inst_2319_, v_u_2327_, v_type_2326_, v_semiringInst_2328_);
v___x_2330_ = lean_apply_4(v_toBind_2320_, lean_box(0), lean_box(0), v___x_2329_, v___f_2321_);
return v___x_2330_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(lean_object* v_inst_2331_, lean_object* v_inst_2332_, lean_object* v_inst_2333_, lean_object* v_inst_2334_){
_start:
{
lean_object* v_toApplicative_2335_; lean_object* v_toBind_2336_; lean_object* v_getRing_2337_; lean_object* v_modifyRing_2338_; lean_object* v_toPure_2339_; lean_object* v___f_2340_; lean_object* v___f_2341_; lean_object* v___x_2342_; 
v_toApplicative_2335_ = lean_ctor_get(v_inst_2332_, 0);
v_toBind_2336_ = lean_ctor_get(v_inst_2332_, 1);
lean_inc_n(v_toBind_2336_, 3);
v_getRing_2337_ = lean_ctor_get(v_inst_2334_, 0);
lean_inc(v_getRing_2337_);
v_modifyRing_2338_ = lean_ctor_get(v_inst_2334_, 1);
lean_inc(v_modifyRing_2338_);
lean_dec_ref(v_inst_2334_);
v_toPure_2339_ = lean_ctor_get(v_toApplicative_2335_, 1);
lean_inc_n(v_toPure_2339_, 2);
v___f_2340_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2340_, 0, v_toPure_2339_);
lean_closure_set(v___f_2340_, 1, v_modifyRing_2338_);
lean_closure_set(v___f_2340_, 2, v_toBind_2336_);
v___f_2341_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__3), 7, 6);
lean_closure_set(v___f_2341_, 0, v_toPure_2339_);
lean_closure_set(v___f_2341_, 1, v_inst_2331_);
lean_closure_set(v___f_2341_, 2, v_inst_2332_);
lean_closure_set(v___f_2341_, 3, v_inst_2333_);
lean_closure_set(v___f_2341_, 4, v_toBind_2336_);
lean_closure_set(v___f_2341_, 5, v___f_2340_);
v___x_2342_ = lean_apply_4(v_toBind_2336_, lean_box(0), lean_box(0), v_getRing_2337_, v___f_2341_);
return v___x_2342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn(lean_object* v_m_2343_, lean_object* v_inst_2344_, lean_object* v_inst_2345_, lean_object* v_inst_2346_, lean_object* v_inst_2347_){
_start:
{
lean_object* v___x_2348_; 
v___x_2348_ = l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(v_inst_2344_, v_inst_2345_, v_inst_2346_, v_inst_2347_);
return v___x_2348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__0(lean_object* v_invFn_2349_, lean_object* v_s_2350_){
_start:
{
lean_object* v_toRing_2351_; lean_object* v_divFn_x3f_2352_; lean_object* v_zpowFn_x3f_2353_; lean_object* v_semiringId_x3f_2354_; lean_object* v_commSemiringInst_2355_; lean_object* v_commRingInst_2356_; lean_object* v_noZeroDivInst_x3f_2357_; lean_object* v_fieldInst_x3f_2358_; lean_object* v_powIdentityInst_x3f_2359_; lean_object* v___x_2361_; uint8_t v_isShared_2362_; uint8_t v_isSharedCheck_2367_; 
v_toRing_2351_ = lean_ctor_get(v_s_2350_, 0);
v_divFn_x3f_2352_ = lean_ctor_get(v_s_2350_, 2);
v_zpowFn_x3f_2353_ = lean_ctor_get(v_s_2350_, 3);
v_semiringId_x3f_2354_ = lean_ctor_get(v_s_2350_, 4);
v_commSemiringInst_2355_ = lean_ctor_get(v_s_2350_, 5);
v_commRingInst_2356_ = lean_ctor_get(v_s_2350_, 6);
v_noZeroDivInst_x3f_2357_ = lean_ctor_get(v_s_2350_, 7);
v_fieldInst_x3f_2358_ = lean_ctor_get(v_s_2350_, 8);
v_powIdentityInst_x3f_2359_ = lean_ctor_get(v_s_2350_, 9);
v_isSharedCheck_2367_ = !lean_is_exclusive(v_s_2350_);
if (v_isSharedCheck_2367_ == 0)
{
lean_object* v_unused_2368_; 
v_unused_2368_ = lean_ctor_get(v_s_2350_, 1);
lean_dec(v_unused_2368_);
v___x_2361_ = v_s_2350_;
v_isShared_2362_ = v_isSharedCheck_2367_;
goto v_resetjp_2360_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2359_);
lean_inc(v_fieldInst_x3f_2358_);
lean_inc(v_noZeroDivInst_x3f_2357_);
lean_inc(v_commRingInst_2356_);
lean_inc(v_commSemiringInst_2355_);
lean_inc(v_semiringId_x3f_2354_);
lean_inc(v_zpowFn_x3f_2353_);
lean_inc(v_divFn_x3f_2352_);
lean_inc(v_toRing_2351_);
lean_dec(v_s_2350_);
v___x_2361_ = lean_box(0);
v_isShared_2362_ = v_isSharedCheck_2367_;
goto v_resetjp_2360_;
}
v_resetjp_2360_:
{
lean_object* v___x_2363_; lean_object* v___x_2365_; 
v___x_2363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2363_, 0, v_invFn_2349_);
if (v_isShared_2362_ == 0)
{
lean_ctor_set(v___x_2361_, 1, v___x_2363_);
v___x_2365_ = v___x_2361_;
goto v_reusejp_2364_;
}
else
{
lean_object* v_reuseFailAlloc_2366_; 
v_reuseFailAlloc_2366_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2366_, 0, v_toRing_2351_);
lean_ctor_set(v_reuseFailAlloc_2366_, 1, v___x_2363_);
lean_ctor_set(v_reuseFailAlloc_2366_, 2, v_divFn_x3f_2352_);
lean_ctor_set(v_reuseFailAlloc_2366_, 3, v_zpowFn_x3f_2353_);
lean_ctor_set(v_reuseFailAlloc_2366_, 4, v_semiringId_x3f_2354_);
lean_ctor_set(v_reuseFailAlloc_2366_, 5, v_commSemiringInst_2355_);
lean_ctor_set(v_reuseFailAlloc_2366_, 6, v_commRingInst_2356_);
lean_ctor_set(v_reuseFailAlloc_2366_, 7, v_noZeroDivInst_x3f_2357_);
lean_ctor_set(v_reuseFailAlloc_2366_, 8, v_fieldInst_x3f_2358_);
lean_ctor_set(v_reuseFailAlloc_2366_, 9, v_powIdentityInst_x3f_2359_);
v___x_2365_ = v_reuseFailAlloc_2366_;
goto v_reusejp_2364_;
}
v_reusejp_2364_:
{
return v___x_2365_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__1(lean_object* v_toPure_2369_, lean_object* v_invFn_2370_, lean_object* v_____r_2371_){
_start:
{
lean_object* v___x_2372_; 
v___x_2372_ = lean_apply_2(v_toPure_2369_, lean_box(0), v_invFn_2370_);
return v___x_2372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__2(lean_object* v_toPure_2373_, lean_object* v_modifyCommRing_2374_, lean_object* v_toBind_2375_, lean_object* v_invFn_2376_){
_start:
{
lean_object* v___f_2377_; lean_object* v___f_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; 
lean_inc_ref(v_invFn_2376_);
v___f_2377_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2377_, 0, v_invFn_2376_);
v___f_2378_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2378_, 0, v_toPure_2373_);
lean_closure_set(v___f_2378_, 1, v_invFn_2376_);
v___x_2379_ = lean_apply_1(v_modifyCommRing_2374_, v___f_2377_);
v___x_2380_ = lean_apply_4(v_toBind_2375_, lean_box(0), lean_box(0), v___x_2379_, v___f_2378_);
return v___x_2380_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8(void){
_start:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; 
v___x_2396_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__7));
v___x_2397_ = l_Lean_stringToMessageData(v___x_2396_);
return v___x_2397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3(lean_object* v_toPure_2398_, lean_object* v_inst_2399_, lean_object* v_inst_2400_, lean_object* v_inst_2401_, lean_object* v_inst_2402_, lean_object* v_toBind_2403_, lean_object* v___f_2404_, lean_object* v_ring_2405_){
_start:
{
lean_object* v_fieldInst_x3f_2406_; 
v_fieldInst_x3f_2406_ = lean_ctor_get(v_ring_2405_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2406_) == 1)
{
lean_object* v_invFn_x3f_2407_; 
lean_inc_ref(v_fieldInst_x3f_2406_);
v_invFn_x3f_2407_ = lean_ctor_get(v_ring_2405_, 1);
if (lean_obj_tag(v_invFn_x3f_2407_) == 1)
{
lean_object* v_val_2408_; lean_object* v___x_2409_; 
lean_inc_ref(v_invFn_x3f_2407_);
lean_dec_ref_known(v_fieldInst_x3f_2406_, 1);
lean_dec_ref(v_ring_2405_);
lean_dec(v___f_2404_);
lean_dec(v_toBind_2403_);
lean_dec_ref(v_inst_2402_);
lean_dec_ref(v_inst_2401_);
lean_dec_ref(v_inst_2400_);
lean_dec(v_inst_2399_);
v_val_2408_ = lean_ctor_get(v_invFn_x3f_2407_, 0);
lean_inc(v_val_2408_);
lean_dec_ref_known(v_invFn_x3f_2407_, 1);
v___x_2409_ = lean_apply_2(v_toPure_2398_, lean_box(0), v_val_2408_);
return v___x_2409_;
}
else
{
lean_object* v_toRing_2410_; lean_object* v_val_2411_; lean_object* v_type_2412_; lean_object* v_u_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v_expectedInst_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; 
lean_dec(v_toPure_2398_);
v_toRing_2410_ = lean_ctor_get(v_ring_2405_, 0);
lean_inc_ref(v_toRing_2410_);
lean_dec_ref(v_ring_2405_);
v_val_2411_ = lean_ctor_get(v_fieldInst_x3f_2406_, 0);
lean_inc(v_val_2411_);
lean_dec_ref_known(v_fieldInst_x3f_2406_, 1);
v_type_2412_ = lean_ctor_get(v_toRing_2410_, 1);
lean_inc_ref_n(v_type_2412_, 2);
v_u_2413_ = lean_ctor_get(v_toRing_2410_, 2);
lean_inc_n(v_u_2413_, 2);
lean_dec_ref(v_toRing_2410_);
v___x_2414_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2));
v___x_2415_ = lean_box(0);
v___x_2416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2416_, 0, v_u_2413_);
lean_ctor_set(v___x_2416_, 1, v___x_2415_);
v___x_2417_ = l_Lean_mkConst(v___x_2414_, v___x_2416_);
v_expectedInst_2418_ = l_Lean_mkAppB(v___x_2417_, v_type_2412_, v_val_2411_);
v___x_2419_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__4));
v___x_2420_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__6));
v___x_2421_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_2399_, v_inst_2400_, v_inst_2401_, v_inst_2402_, v_type_2412_, v_u_2413_, v___x_2419_, v___x_2420_, v_expectedInst_2418_);
v___x_2422_ = lean_apply_4(v_toBind_2403_, lean_box(0), lean_box(0), v___x_2421_, v___f_2404_);
return v___x_2422_;
}
}
else
{
lean_object* v_toRing_2423_; lean_object* v_type_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; 
lean_dec(v___f_2404_);
lean_dec(v_toBind_2403_);
lean_dec_ref(v_inst_2402_);
lean_dec(v_inst_2399_);
lean_dec(v_toPure_2398_);
v_toRing_2423_ = lean_ctor_get(v_ring_2405_, 0);
lean_inc_ref(v_toRing_2423_);
lean_dec_ref(v_ring_2405_);
v_type_2424_ = lean_ctor_get(v_toRing_2423_, 1);
lean_inc_ref(v_type_2424_);
lean_dec_ref(v_toRing_2423_);
v___x_2425_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2426_ = l_Lean_indentExpr(v_type_2424_);
v___x_2427_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2427_, 0, v___x_2425_);
lean_ctor_set(v___x_2427_, 1, v___x_2426_);
v___x_2428_ = l_Lean_throwError___redArg(v_inst_2401_, v_inst_2400_, v___x_2427_);
return v___x_2428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg(lean_object* v_inst_2429_, lean_object* v_inst_2430_, lean_object* v_inst_2431_, lean_object* v_inst_2432_, lean_object* v_inst_2433_){
_start:
{
lean_object* v_toApplicative_2434_; lean_object* v_toBind_2435_; lean_object* v_getCommRing_2436_; lean_object* v_modifyCommRing_2437_; lean_object* v_toPure_2438_; lean_object* v___f_2439_; lean_object* v___f_2440_; lean_object* v___x_2441_; 
v_toApplicative_2434_ = lean_ctor_get(v_inst_2431_, 0);
v_toBind_2435_ = lean_ctor_get(v_inst_2431_, 1);
lean_inc_n(v_toBind_2435_, 3);
v_getCommRing_2436_ = lean_ctor_get(v_inst_2433_, 0);
lean_inc(v_getCommRing_2436_);
v_modifyCommRing_2437_ = lean_ctor_get(v_inst_2433_, 1);
lean_inc(v_modifyCommRing_2437_);
lean_dec_ref(v_inst_2433_);
v_toPure_2438_ = lean_ctor_get(v_toApplicative_2434_, 1);
lean_inc_n(v_toPure_2438_, 2);
v___f_2439_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2439_, 0, v_toPure_2438_);
lean_closure_set(v___f_2439_, 1, v_modifyCommRing_2437_);
lean_closure_set(v___f_2439_, 2, v_toBind_2435_);
v___f_2440_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2440_, 0, v_toPure_2438_);
lean_closure_set(v___f_2440_, 1, v_inst_2429_);
lean_closure_set(v___f_2440_, 2, v_inst_2430_);
lean_closure_set(v___f_2440_, 3, v_inst_2431_);
lean_closure_set(v___f_2440_, 4, v_inst_2432_);
lean_closure_set(v___f_2440_, 5, v_toBind_2435_);
lean_closure_set(v___f_2440_, 6, v___f_2439_);
v___x_2441_ = lean_apply_4(v_toBind_2435_, lean_box(0), lean_box(0), v_getCommRing_2436_, v___f_2440_);
return v___x_2441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn(lean_object* v_m_2442_, lean_object* v_inst_2443_, lean_object* v_inst_2444_, lean_object* v_inst_2445_, lean_object* v_inst_2446_, lean_object* v_inst_2447_){
_start:
{
lean_object* v___x_2448_; 
v___x_2448_ = l_Lean_Meta_Sym_Arith_getInvFn___redArg(v_inst_2443_, v_inst_2444_, v_inst_2445_, v_inst_2446_, v_inst_2447_);
return v___x_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__0(lean_object* v_divFn_2449_, lean_object* v_s_2450_){
_start:
{
lean_object* v_toRing_2451_; lean_object* v_invFn_x3f_2452_; lean_object* v_zpowFn_x3f_2453_; lean_object* v_semiringId_x3f_2454_; lean_object* v_commSemiringInst_2455_; lean_object* v_commRingInst_2456_; lean_object* v_noZeroDivInst_x3f_2457_; lean_object* v_fieldInst_x3f_2458_; lean_object* v_powIdentityInst_x3f_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2467_; 
v_toRing_2451_ = lean_ctor_get(v_s_2450_, 0);
v_invFn_x3f_2452_ = lean_ctor_get(v_s_2450_, 1);
v_zpowFn_x3f_2453_ = lean_ctor_get(v_s_2450_, 3);
v_semiringId_x3f_2454_ = lean_ctor_get(v_s_2450_, 4);
v_commSemiringInst_2455_ = lean_ctor_get(v_s_2450_, 5);
v_commRingInst_2456_ = lean_ctor_get(v_s_2450_, 6);
v_noZeroDivInst_x3f_2457_ = lean_ctor_get(v_s_2450_, 7);
v_fieldInst_x3f_2458_ = lean_ctor_get(v_s_2450_, 8);
v_powIdentityInst_x3f_2459_ = lean_ctor_get(v_s_2450_, 9);
v_isSharedCheck_2467_ = !lean_is_exclusive(v_s_2450_);
if (v_isSharedCheck_2467_ == 0)
{
lean_object* v_unused_2468_; 
v_unused_2468_ = lean_ctor_get(v_s_2450_, 2);
lean_dec(v_unused_2468_);
v___x_2461_ = v_s_2450_;
v_isShared_2462_ = v_isSharedCheck_2467_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2459_);
lean_inc(v_fieldInst_x3f_2458_);
lean_inc(v_noZeroDivInst_x3f_2457_);
lean_inc(v_commRingInst_2456_);
lean_inc(v_commSemiringInst_2455_);
lean_inc(v_semiringId_x3f_2454_);
lean_inc(v_zpowFn_x3f_2453_);
lean_inc(v_invFn_x3f_2452_);
lean_inc(v_toRing_2451_);
lean_dec(v_s_2450_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2467_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
lean_object* v___x_2463_; lean_object* v___x_2465_; 
v___x_2463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2463_, 0, v_divFn_2449_);
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 2, v___x_2463_);
v___x_2465_ = v___x_2461_;
goto v_reusejp_2464_;
}
else
{
lean_object* v_reuseFailAlloc_2466_; 
v_reuseFailAlloc_2466_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2466_, 0, v_toRing_2451_);
lean_ctor_set(v_reuseFailAlloc_2466_, 1, v_invFn_x3f_2452_);
lean_ctor_set(v_reuseFailAlloc_2466_, 2, v___x_2463_);
lean_ctor_set(v_reuseFailAlloc_2466_, 3, v_zpowFn_x3f_2453_);
lean_ctor_set(v_reuseFailAlloc_2466_, 4, v_semiringId_x3f_2454_);
lean_ctor_set(v_reuseFailAlloc_2466_, 5, v_commSemiringInst_2455_);
lean_ctor_set(v_reuseFailAlloc_2466_, 6, v_commRingInst_2456_);
lean_ctor_set(v_reuseFailAlloc_2466_, 7, v_noZeroDivInst_x3f_2457_);
lean_ctor_set(v_reuseFailAlloc_2466_, 8, v_fieldInst_x3f_2458_);
lean_ctor_set(v_reuseFailAlloc_2466_, 9, v_powIdentityInst_x3f_2459_);
v___x_2465_ = v_reuseFailAlloc_2466_;
goto v_reusejp_2464_;
}
v_reusejp_2464_:
{
return v___x_2465_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__1(lean_object* v_toPure_2469_, lean_object* v_divFn_2470_, lean_object* v_____r_2471_){
_start:
{
lean_object* v___x_2472_; 
v___x_2472_ = lean_apply_2(v_toPure_2469_, lean_box(0), v_divFn_2470_);
return v___x_2472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__2(lean_object* v_toPure_2473_, lean_object* v_modifyCommRing_2474_, lean_object* v_toBind_2475_, lean_object* v_divFn_2476_){
_start:
{
lean_object* v___f_2477_; lean_object* v___f_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; 
lean_inc_ref(v_divFn_2476_);
v___f_2477_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2477_, 0, v_divFn_2476_);
v___f_2478_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2478_, 0, v_toPure_2473_);
lean_closure_set(v___f_2478_, 1, v_divFn_2476_);
v___x_2479_ = lean_apply_1(v_modifyCommRing_2474_, v___f_2477_);
v___x_2480_ = lean_apply_4(v_toBind_2475_, lean_box(0), lean_box(0), v___x_2479_, v___f_2478_);
return v___x_2480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3(lean_object* v_toPure_2497_, lean_object* v_inst_2498_, lean_object* v_inst_2499_, lean_object* v_inst_2500_, lean_object* v_inst_2501_, lean_object* v_toBind_2502_, lean_object* v___f_2503_, lean_object* v_ring_2504_){
_start:
{
lean_object* v_fieldInst_x3f_2505_; 
v_fieldInst_x3f_2505_ = lean_ctor_get(v_ring_2504_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2505_) == 1)
{
lean_object* v_divFn_x3f_2506_; 
lean_inc_ref(v_fieldInst_x3f_2505_);
v_divFn_x3f_2506_ = lean_ctor_get(v_ring_2504_, 2);
if (lean_obj_tag(v_divFn_x3f_2506_) == 1)
{
lean_object* v_val_2507_; lean_object* v___x_2508_; 
lean_inc_ref(v_divFn_x3f_2506_);
lean_dec_ref_known(v_fieldInst_x3f_2505_, 1);
lean_dec_ref(v_ring_2504_);
lean_dec(v___f_2503_);
lean_dec(v_toBind_2502_);
lean_dec_ref(v_inst_2501_);
lean_dec_ref(v_inst_2500_);
lean_dec_ref(v_inst_2499_);
lean_dec(v_inst_2498_);
v_val_2507_ = lean_ctor_get(v_divFn_x3f_2506_, 0);
lean_inc(v_val_2507_);
lean_dec_ref_known(v_divFn_x3f_2506_, 1);
v___x_2508_ = lean_apply_2(v_toPure_2497_, lean_box(0), v_val_2507_);
return v___x_2508_;
}
else
{
lean_object* v_toRing_2509_; lean_object* v_val_2510_; lean_object* v_type_2511_; lean_object* v_u_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v_expectedInst_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; 
lean_dec(v_toPure_2497_);
v_toRing_2509_ = lean_ctor_get(v_ring_2504_, 0);
lean_inc_ref(v_toRing_2509_);
lean_dec_ref(v_ring_2504_);
v_val_2510_ = lean_ctor_get(v_fieldInst_x3f_2505_, 0);
lean_inc(v_val_2510_);
lean_dec_ref_known(v_fieldInst_x3f_2505_, 1);
v_type_2511_ = lean_ctor_get(v_toRing_2509_, 1);
lean_inc_ref_n(v_type_2511_, 3);
v_u_2512_ = lean_ctor_get(v_toRing_2509_, 2);
lean_inc_n(v_u_2512_, 2);
lean_dec_ref(v_toRing_2509_);
v___x_2513_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__1));
v___x_2514_ = lean_box(0);
v___x_2515_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2515_, 0, v_u_2512_);
lean_ctor_set(v___x_2515_, 1, v___x_2514_);
lean_inc_ref(v___x_2515_);
v___x_2516_ = l_Lean_mkConst(v___x_2513_, v___x_2515_);
v___x_2517_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3));
v___x_2518_ = l_Lean_mkConst(v___x_2517_, v___x_2515_);
v___x_2519_ = l_Lean_mkAppB(v___x_2518_, v_type_2511_, v_val_2510_);
v_expectedInst_2520_ = l_Lean_mkAppB(v___x_2516_, v_type_2511_, v___x_2519_);
v___x_2521_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__5));
v___x_2522_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__7));
v___x_2523_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2498_, v_inst_2499_, v_inst_2500_, v_inst_2501_, v_type_2511_, v_u_2512_, v___x_2521_, v___x_2522_, v_expectedInst_2520_);
v___x_2524_ = lean_apply_4(v_toBind_2502_, lean_box(0), lean_box(0), v___x_2523_, v___f_2503_);
return v___x_2524_;
}
}
else
{
lean_object* v_toRing_2525_; lean_object* v_type_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; 
lean_dec(v___f_2503_);
lean_dec(v_toBind_2502_);
lean_dec_ref(v_inst_2501_);
lean_dec(v_inst_2498_);
lean_dec(v_toPure_2497_);
v_toRing_2525_ = lean_ctor_get(v_ring_2504_, 0);
lean_inc_ref(v_toRing_2525_);
lean_dec_ref(v_ring_2504_);
v_type_2526_ = lean_ctor_get(v_toRing_2525_, 1);
lean_inc_ref(v_type_2526_);
lean_dec_ref(v_toRing_2525_);
v___x_2527_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2528_ = l_Lean_indentExpr(v_type_2526_);
v___x_2529_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2527_);
lean_ctor_set(v___x_2529_, 1, v___x_2528_);
v___x_2530_ = l_Lean_throwError___redArg(v_inst_2500_, v_inst_2499_, v___x_2529_);
return v___x_2530_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg(lean_object* v_inst_2531_, lean_object* v_inst_2532_, lean_object* v_inst_2533_, lean_object* v_inst_2534_, lean_object* v_inst_2535_){
_start:
{
lean_object* v_toApplicative_2536_; lean_object* v_toBind_2537_; lean_object* v_getCommRing_2538_; lean_object* v_modifyCommRing_2539_; lean_object* v_toPure_2540_; lean_object* v___f_2541_; lean_object* v___f_2542_; lean_object* v___x_2543_; 
v_toApplicative_2536_ = lean_ctor_get(v_inst_2533_, 0);
v_toBind_2537_ = lean_ctor_get(v_inst_2533_, 1);
lean_inc_n(v_toBind_2537_, 3);
v_getCommRing_2538_ = lean_ctor_get(v_inst_2535_, 0);
lean_inc(v_getCommRing_2538_);
v_modifyCommRing_2539_ = lean_ctor_get(v_inst_2535_, 1);
lean_inc(v_modifyCommRing_2539_);
lean_dec_ref(v_inst_2535_);
v_toPure_2540_ = lean_ctor_get(v_toApplicative_2536_, 1);
lean_inc_n(v_toPure_2540_, 2);
v___f_2541_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2541_, 0, v_toPure_2540_);
lean_closure_set(v___f_2541_, 1, v_modifyCommRing_2539_);
lean_closure_set(v___f_2541_, 2, v_toBind_2537_);
v___f_2542_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2542_, 0, v_toPure_2540_);
lean_closure_set(v___f_2542_, 1, v_inst_2531_);
lean_closure_set(v___f_2542_, 2, v_inst_2532_);
lean_closure_set(v___f_2542_, 3, v_inst_2533_);
lean_closure_set(v___f_2542_, 4, v_inst_2534_);
lean_closure_set(v___f_2542_, 5, v_toBind_2537_);
lean_closure_set(v___f_2542_, 6, v___f_2541_);
v___x_2543_ = lean_apply_4(v_toBind_2537_, lean_box(0), lean_box(0), v_getCommRing_2538_, v___f_2542_);
return v___x_2543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn(lean_object* v_m_2544_, lean_object* v_inst_2545_, lean_object* v_inst_2546_, lean_object* v_inst_2547_, lean_object* v_inst_2548_, lean_object* v_inst_2549_){
_start:
{
lean_object* v___x_2550_; 
v___x_2550_ = l_Lean_Meta_Sym_Arith_getDivFn___redArg(v_inst_2545_, v_inst_2546_, v_inst_2547_, v_inst_2548_, v_inst_2549_);
return v___x_2550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__0(lean_object* v_zpowFn_2551_, lean_object* v_s_2552_){
_start:
{
lean_object* v_toRing_2553_; lean_object* v_invFn_x3f_2554_; lean_object* v_divFn_x3f_2555_; lean_object* v_semiringId_x3f_2556_; lean_object* v_commSemiringInst_2557_; lean_object* v_commRingInst_2558_; lean_object* v_noZeroDivInst_x3f_2559_; lean_object* v_fieldInst_x3f_2560_; lean_object* v_powIdentityInst_x3f_2561_; lean_object* v___x_2563_; uint8_t v_isShared_2564_; uint8_t v_isSharedCheck_2569_; 
v_toRing_2553_ = lean_ctor_get(v_s_2552_, 0);
v_invFn_x3f_2554_ = lean_ctor_get(v_s_2552_, 1);
v_divFn_x3f_2555_ = lean_ctor_get(v_s_2552_, 2);
v_semiringId_x3f_2556_ = lean_ctor_get(v_s_2552_, 4);
v_commSemiringInst_2557_ = lean_ctor_get(v_s_2552_, 5);
v_commRingInst_2558_ = lean_ctor_get(v_s_2552_, 6);
v_noZeroDivInst_x3f_2559_ = lean_ctor_get(v_s_2552_, 7);
v_fieldInst_x3f_2560_ = lean_ctor_get(v_s_2552_, 8);
v_powIdentityInst_x3f_2561_ = lean_ctor_get(v_s_2552_, 9);
v_isSharedCheck_2569_ = !lean_is_exclusive(v_s_2552_);
if (v_isSharedCheck_2569_ == 0)
{
lean_object* v_unused_2570_; 
v_unused_2570_ = lean_ctor_get(v_s_2552_, 3);
lean_dec(v_unused_2570_);
v___x_2563_ = v_s_2552_;
v_isShared_2564_ = v_isSharedCheck_2569_;
goto v_resetjp_2562_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2561_);
lean_inc(v_fieldInst_x3f_2560_);
lean_inc(v_noZeroDivInst_x3f_2559_);
lean_inc(v_commRingInst_2558_);
lean_inc(v_commSemiringInst_2557_);
lean_inc(v_semiringId_x3f_2556_);
lean_inc(v_divFn_x3f_2555_);
lean_inc(v_invFn_x3f_2554_);
lean_inc(v_toRing_2553_);
lean_dec(v_s_2552_);
v___x_2563_ = lean_box(0);
v_isShared_2564_ = v_isSharedCheck_2569_;
goto v_resetjp_2562_;
}
v_resetjp_2562_:
{
lean_object* v___x_2565_; lean_object* v___x_2567_; 
v___x_2565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2565_, 0, v_zpowFn_2551_);
if (v_isShared_2564_ == 0)
{
lean_ctor_set(v___x_2563_, 3, v___x_2565_);
v___x_2567_ = v___x_2563_;
goto v_reusejp_2566_;
}
else
{
lean_object* v_reuseFailAlloc_2568_; 
v_reuseFailAlloc_2568_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2568_, 0, v_toRing_2553_);
lean_ctor_set(v_reuseFailAlloc_2568_, 1, v_invFn_x3f_2554_);
lean_ctor_set(v_reuseFailAlloc_2568_, 2, v_divFn_x3f_2555_);
lean_ctor_set(v_reuseFailAlloc_2568_, 3, v___x_2565_);
lean_ctor_set(v_reuseFailAlloc_2568_, 4, v_semiringId_x3f_2556_);
lean_ctor_set(v_reuseFailAlloc_2568_, 5, v_commSemiringInst_2557_);
lean_ctor_set(v_reuseFailAlloc_2568_, 6, v_commRingInst_2558_);
lean_ctor_set(v_reuseFailAlloc_2568_, 7, v_noZeroDivInst_x3f_2559_);
lean_ctor_set(v_reuseFailAlloc_2568_, 8, v_fieldInst_x3f_2560_);
lean_ctor_set(v_reuseFailAlloc_2568_, 9, v_powIdentityInst_x3f_2561_);
v___x_2567_ = v_reuseFailAlloc_2568_;
goto v_reusejp_2566_;
}
v_reusejp_2566_:
{
return v___x_2567_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__1(lean_object* v_toPure_2571_, lean_object* v_zpowFn_2572_, lean_object* v_____r_2573_){
_start:
{
lean_object* v___x_2574_; 
v___x_2574_ = lean_apply_2(v_toPure_2571_, lean_box(0), v_zpowFn_2572_);
return v___x_2574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__2(lean_object* v_toPure_2575_, lean_object* v_modifyCommRing_2576_, lean_object* v_toBind_2577_, lean_object* v_zpowFn_2578_){
_start:
{
lean_object* v___f_2579_; lean_object* v___f_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; 
lean_inc_ref(v_zpowFn_2578_);
v___f_2579_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2579_, 0, v_zpowFn_2578_);
v___f_2580_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2580_, 0, v_toPure_2575_);
lean_closure_set(v___f_2580_, 1, v_zpowFn_2578_);
v___x_2581_ = lean_apply_1(v_modifyCommRing_2576_, v___f_2579_);
v___x_2582_ = lean_apply_4(v_toBind_2577_, lean_box(0), lean_box(0), v___x_2581_, v___f_2580_);
return v___x_2582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__3(lean_object* v_inst_2583_, lean_object* v___x_2584_, lean_object* v___x_2585_, lean_object* v_type_2586_, lean_object* v___x_2587_, lean_object* v_inst_2588_, lean_object* v_toBind_2589_, lean_object* v___f_2590_, lean_object* v_____r_2591_){
_start:
{
lean_object* v_canonExpr_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; 
v_canonExpr_2592_ = lean_ctor_get(v_inst_2583_, 0);
lean_inc(v_canonExpr_2592_);
lean_dec_ref(v_inst_2583_);
v___x_2593_ = l_Lean_mkConst(v___x_2584_, v___x_2585_);
lean_inc_ref(v_type_2586_);
v___x_2594_ = l_Lean_mkApp4(v___x_2593_, v_type_2586_, v___x_2587_, v_type_2586_, v_inst_2588_);
v___x_2595_ = lean_apply_1(v_canonExpr_2592_, v___x_2594_);
v___x_2596_ = lean_apply_4(v_toBind_2589_, lean_box(0), lean_box(0), v___x_2595_, v___f_2590_);
return v___x_2596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4(lean_object* v___x_2603_, lean_object* v_inst_2604_, lean_object* v___x_2605_, lean_object* v_type_2606_, lean_object* v___x_2607_, lean_object* v_toBind_2608_, lean_object* v___f_2609_, lean_object* v___x_2610_, lean_object* v_val_2611_, lean_object* v_inst_2612_, lean_object* v_inst_2613_){
_start:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___f_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2614_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4));
v___x_2615_ = l_Lean_Name_mkStr2(v___x_2603_, v___x_2614_);
lean_inc(v_toBind_2608_);
lean_inc_ref(v_inst_2613_);
lean_inc_ref(v_type_2606_);
lean_inc(v___x_2615_);
v___f_2616_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__3), 9, 8);
lean_closure_set(v___f_2616_, 0, v_inst_2604_);
lean_closure_set(v___f_2616_, 1, v___x_2615_);
lean_closure_set(v___f_2616_, 2, v___x_2605_);
lean_closure_set(v___f_2616_, 3, v_type_2606_);
lean_closure_set(v___f_2616_, 4, v___x_2607_);
lean_closure_set(v___f_2616_, 5, v_inst_2613_);
lean_closure_set(v___f_2616_, 6, v_toBind_2608_);
lean_closure_set(v___f_2616_, 7, v___f_2609_);
v___x_2617_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1));
v___x_2618_ = l_Lean_mkConst(v___x_2617_, v___x_2610_);
v___x_2619_ = l_Lean_mkAppB(v___x_2618_, v_type_2606_, v_val_2611_);
v___x_2620_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_2620_, 0, v___x_2615_);
lean_closure_set(v___x_2620_, 1, v_inst_2613_);
lean_closure_set(v___x_2620_, 2, v___x_2619_);
v___x_2621_ = lean_apply_2(v_inst_2612_, lean_box(0), v___x_2620_);
v___x_2622_ = lean_apply_4(v_toBind_2608_, lean_box(0), lean_box(0), v___x_2621_, v___f_2616_);
return v___x_2622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__5(lean_object* v_toPure_2623_, lean_object* v_inst_2624_, lean_object* v_toBind_2625_, lean_object* v___f_2626_, lean_object* v_inst_2627_, lean_object* v_inst_2628_, lean_object* v_inst_2629_, lean_object* v_ring_2630_){
_start:
{
lean_object* v_fieldInst_x3f_2631_; 
v_fieldInst_x3f_2631_ = lean_ctor_get(v_ring_2630_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2631_) == 1)
{
lean_object* v_zpowFn_x3f_2632_; 
lean_inc_ref(v_fieldInst_x3f_2631_);
v_zpowFn_x3f_2632_ = lean_ctor_get(v_ring_2630_, 3);
if (lean_obj_tag(v_zpowFn_x3f_2632_) == 1)
{
lean_object* v_val_2633_; lean_object* v___x_2634_; 
lean_inc_ref(v_zpowFn_x3f_2632_);
lean_dec_ref_known(v_fieldInst_x3f_2631_, 1);
lean_dec_ref(v_ring_2630_);
lean_dec_ref(v_inst_2629_);
lean_dec_ref(v_inst_2628_);
lean_dec(v_inst_2627_);
lean_dec(v___f_2626_);
lean_dec(v_toBind_2625_);
lean_dec_ref(v_inst_2624_);
v_val_2633_ = lean_ctor_get(v_zpowFn_x3f_2632_, 0);
lean_inc(v_val_2633_);
lean_dec_ref_known(v_zpowFn_x3f_2632_, 1);
v___x_2634_ = lean_apply_2(v_toPure_2623_, lean_box(0), v_val_2633_);
return v___x_2634_;
}
else
{
lean_object* v_toRing_2635_; lean_object* v_val_2636_; lean_object* v_type_2637_; lean_object* v_u_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___f_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; 
lean_dec(v_toPure_2623_);
v_toRing_2635_ = lean_ctor_get(v_ring_2630_, 0);
lean_inc_ref(v_toRing_2635_);
lean_dec_ref(v_ring_2630_);
v_val_2636_ = lean_ctor_get(v_fieldInst_x3f_2631_, 0);
lean_inc(v_val_2636_);
lean_dec_ref_known(v_fieldInst_x3f_2631_, 1);
v_type_2637_ = lean_ctor_get(v_toRing_2635_, 1);
lean_inc_ref_n(v_type_2637_, 3);
v_u_2638_ = lean_ctor_get(v_toRing_2635_, 2);
lean_inc_n(v_u_2638_, 2);
lean_dec_ref(v_toRing_2635_);
v___x_2639_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0));
v___x_2640_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1));
v___x_2641_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_2642_ = lean_box(0);
v___x_2643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2643_, 0, v_u_2638_);
lean_ctor_set(v___x_2643_, 1, v___x_2642_);
lean_inc_ref(v___x_2643_);
v___x_2644_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2641_);
lean_ctor_set(v___x_2644_, 1, v___x_2643_);
v___x_2645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2645_, 0, v_u_2638_);
lean_ctor_set(v___x_2645_, 1, v___x_2644_);
lean_inc_ref(v___x_2645_);
v___x_2646_ = l_Lean_mkConst(v___x_2640_, v___x_2645_);
v___x_2647_ = l_Lean_Int_mkType;
lean_inc(v_toBind_2625_);
lean_inc_ref(v_inst_2624_);
v___f_2648_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4), 11, 10);
lean_closure_set(v___f_2648_, 0, v___x_2639_);
lean_closure_set(v___f_2648_, 1, v_inst_2624_);
lean_closure_set(v___f_2648_, 2, v___x_2645_);
lean_closure_set(v___f_2648_, 3, v_type_2637_);
lean_closure_set(v___f_2648_, 4, v___x_2647_);
lean_closure_set(v___f_2648_, 5, v_toBind_2625_);
lean_closure_set(v___f_2648_, 6, v___f_2626_);
lean_closure_set(v___f_2648_, 7, v___x_2643_);
lean_closure_set(v___f_2648_, 8, v_val_2636_);
lean_closure_set(v___f_2648_, 9, v_inst_2627_);
v___x_2649_ = l_Lean_mkApp3(v___x_2646_, v_type_2637_, v___x_2647_, v_type_2637_);
v___x_2650_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_2628_, v_inst_2629_, v_inst_2624_, v___x_2649_);
v___x_2651_ = lean_apply_4(v_toBind_2625_, lean_box(0), lean_box(0), v___x_2650_, v___f_2648_);
return v___x_2651_;
}
}
else
{
lean_object* v_toRing_2652_; lean_object* v_type_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; 
lean_dec(v_inst_2627_);
lean_dec(v___f_2626_);
lean_dec(v_toBind_2625_);
lean_dec_ref(v_inst_2624_);
lean_dec(v_toPure_2623_);
v_toRing_2652_ = lean_ctor_get(v_ring_2630_, 0);
lean_inc_ref(v_toRing_2652_);
lean_dec_ref(v_ring_2630_);
v_type_2653_ = lean_ctor_get(v_toRing_2652_, 1);
lean_inc_ref(v_type_2653_);
lean_dec_ref(v_toRing_2652_);
v___x_2654_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2655_ = l_Lean_indentExpr(v_type_2653_);
v___x_2656_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2656_, 0, v___x_2654_);
lean_ctor_set(v___x_2656_, 1, v___x_2655_);
v___x_2657_ = l_Lean_throwError___redArg(v_inst_2628_, v_inst_2629_, v___x_2656_);
return v___x_2657_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg(lean_object* v_inst_2658_, lean_object* v_inst_2659_, lean_object* v_inst_2660_, lean_object* v_inst_2661_, lean_object* v_inst_2662_){
_start:
{
lean_object* v_toApplicative_2663_; lean_object* v_toBind_2664_; lean_object* v_getCommRing_2665_; lean_object* v_modifyCommRing_2666_; lean_object* v_toPure_2667_; lean_object* v___f_2668_; lean_object* v___f_2669_; lean_object* v___x_2670_; 
v_toApplicative_2663_ = lean_ctor_get(v_inst_2660_, 0);
v_toBind_2664_ = lean_ctor_get(v_inst_2660_, 1);
lean_inc_n(v_toBind_2664_, 3);
v_getCommRing_2665_ = lean_ctor_get(v_inst_2662_, 0);
lean_inc(v_getCommRing_2665_);
v_modifyCommRing_2666_ = lean_ctor_get(v_inst_2662_, 1);
lean_inc(v_modifyCommRing_2666_);
lean_dec_ref(v_inst_2662_);
v_toPure_2667_ = lean_ctor_get(v_toApplicative_2663_, 1);
lean_inc_n(v_toPure_2667_, 2);
v___f_2668_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2668_, 0, v_toPure_2667_);
lean_closure_set(v___f_2668_, 1, v_modifyCommRing_2666_);
lean_closure_set(v___f_2668_, 2, v_toBind_2664_);
v___f_2669_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__5), 8, 7);
lean_closure_set(v___f_2669_, 0, v_toPure_2667_);
lean_closure_set(v___f_2669_, 1, v_inst_2661_);
lean_closure_set(v___f_2669_, 2, v_toBind_2664_);
lean_closure_set(v___f_2669_, 3, v___f_2668_);
lean_closure_set(v___f_2669_, 4, v_inst_2658_);
lean_closure_set(v___f_2669_, 5, v_inst_2660_);
lean_closure_set(v___f_2669_, 6, v_inst_2659_);
v___x_2670_ = lean_apply_4(v_toBind_2664_, lean_box(0), lean_box(0), v_getCommRing_2665_, v___f_2669_);
return v___x_2670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn(lean_object* v_m_2671_, lean_object* v_inst_2672_, lean_object* v_inst_2673_, lean_object* v_inst_2674_, lean_object* v_inst_2675_, lean_object* v_inst_2676_){
_start:
{
lean_object* v___x_2677_; 
v___x_2677_ = l_Lean_Meta_Sym_Arith_getZPowFn___redArg(v_inst_2672_, v_inst_2673_, v_inst_2674_, v_inst_2675_, v_inst_2676_);
return v___x_2677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__0(lean_object* v_fn_2678_, lean_object* v_s_2679_){
_start:
{
lean_object* v_id_2680_; lean_object* v_type_2681_; lean_object* v_u_2682_; lean_object* v_semiringInst_2683_; lean_object* v_charInst_x3f_2684_; uint8_t v_symbolicChar_2685_; lean_object* v_addFn_x3f_2686_; lean_object* v_mulFn_x3f_2687_; lean_object* v_powFn_x3f_2688_; lean_object* v_natCastFn_x3f_2689_; lean_object* v___x_2691_; uint8_t v_isShared_2692_; uint8_t v_isSharedCheck_2697_; 
v_id_2680_ = lean_ctor_get(v_s_2679_, 0);
v_type_2681_ = lean_ctor_get(v_s_2679_, 1);
v_u_2682_ = lean_ctor_get(v_s_2679_, 2);
v_semiringInst_2683_ = lean_ctor_get(v_s_2679_, 3);
v_charInst_x3f_2684_ = lean_ctor_get(v_s_2679_, 4);
v_symbolicChar_2685_ = lean_ctor_get_uint8(v_s_2679_, sizeof(void*)*10);
v_addFn_x3f_2686_ = lean_ctor_get(v_s_2679_, 5);
v_mulFn_x3f_2687_ = lean_ctor_get(v_s_2679_, 6);
v_powFn_x3f_2688_ = lean_ctor_get(v_s_2679_, 7);
v_natCastFn_x3f_2689_ = lean_ctor_get(v_s_2679_, 8);
v_isSharedCheck_2697_ = !lean_is_exclusive(v_s_2679_);
if (v_isSharedCheck_2697_ == 0)
{
lean_object* v_unused_2698_; 
v_unused_2698_ = lean_ctor_get(v_s_2679_, 9);
lean_dec(v_unused_2698_);
v___x_2691_ = v_s_2679_;
v_isShared_2692_ = v_isSharedCheck_2697_;
goto v_resetjp_2690_;
}
else
{
lean_inc(v_natCastFn_x3f_2689_);
lean_inc(v_powFn_x3f_2688_);
lean_inc(v_mulFn_x3f_2687_);
lean_inc(v_addFn_x3f_2686_);
lean_inc(v_charInst_x3f_2684_);
lean_inc(v_semiringInst_2683_);
lean_inc(v_u_2682_);
lean_inc(v_type_2681_);
lean_inc(v_id_2680_);
lean_dec(v_s_2679_);
v___x_2691_ = lean_box(0);
v_isShared_2692_ = v_isSharedCheck_2697_;
goto v_resetjp_2690_;
}
v_resetjp_2690_:
{
lean_object* v___x_2693_; lean_object* v___x_2695_; 
v___x_2693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2693_, 0, v_fn_2678_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 9, v___x_2693_);
v___x_2695_ = v___x_2691_;
goto v_reusejp_2694_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v_id_2680_);
lean_ctor_set(v_reuseFailAlloc_2696_, 1, v_type_2681_);
lean_ctor_set(v_reuseFailAlloc_2696_, 2, v_u_2682_);
lean_ctor_set(v_reuseFailAlloc_2696_, 3, v_semiringInst_2683_);
lean_ctor_set(v_reuseFailAlloc_2696_, 4, v_charInst_x3f_2684_);
lean_ctor_set(v_reuseFailAlloc_2696_, 5, v_addFn_x3f_2686_);
lean_ctor_set(v_reuseFailAlloc_2696_, 6, v_mulFn_x3f_2687_);
lean_ctor_set(v_reuseFailAlloc_2696_, 7, v_powFn_x3f_2688_);
lean_ctor_set(v_reuseFailAlloc_2696_, 8, v_natCastFn_x3f_2689_);
lean_ctor_set(v_reuseFailAlloc_2696_, 9, v___x_2693_);
lean_ctor_set_uint8(v_reuseFailAlloc_2696_, sizeof(void*)*10, v_symbolicChar_2685_);
v___x_2695_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2694_;
}
v_reusejp_2694_:
{
return v___x_2695_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__2(lean_object* v_toPure_2699_, lean_object* v_modifySemiring_2700_, lean_object* v_toBind_2701_, lean_object* v_fn_2702_){
_start:
{
lean_object* v___f_2703_; lean_object* v___f_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; 
lean_inc_ref(v_fn_2702_);
v___f_2703_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2703_, 0, v_fn_2702_);
v___f_2704_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2704_, 0, v_toPure_2699_);
lean_closure_set(v___f_2704_, 1, v_fn_2702_);
v___x_2705_ = lean_apply_1(v_modifySemiring_2700_, v___f_2703_);
v___x_2706_ = lean_apply_4(v_toBind_2701_, lean_box(0), lean_box(0), v___x_2705_, v___f_2704_);
return v___x_2706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__1(lean_object* v_toPure_2707_, lean_object* v_inst_2708_, lean_object* v_inst_2709_, lean_object* v_inst_2710_, lean_object* v_toBind_2711_, lean_object* v___f_2712_, lean_object* v_sr_2713_){
_start:
{
lean_object* v_natSMulFn_x3f_2714_; 
v_natSMulFn_x3f_2714_ = lean_ctor_get(v_sr_2713_, 9);
if (lean_obj_tag(v_natSMulFn_x3f_2714_) == 1)
{
lean_object* v_val_2715_; lean_object* v___x_2716_; 
lean_inc_ref(v_natSMulFn_x3f_2714_);
lean_dec_ref(v_sr_2713_);
lean_dec(v___f_2712_);
lean_dec(v_toBind_2711_);
lean_dec_ref(v_inst_2710_);
lean_dec_ref(v_inst_2709_);
lean_dec(v_inst_2708_);
v_val_2715_ = lean_ctor_get(v_natSMulFn_x3f_2714_, 0);
lean_inc(v_val_2715_);
lean_dec_ref_known(v_natSMulFn_x3f_2714_, 1);
v___x_2716_ = lean_apply_2(v_toPure_2707_, lean_box(0), v_val_2715_);
return v___x_2716_;
}
else
{
lean_object* v_type_2717_; lean_object* v_u_2718_; lean_object* v_semiringInst_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; 
lean_dec(v_toPure_2707_);
v_type_2717_ = lean_ctor_get(v_sr_2713_, 1);
lean_inc_ref_n(v_type_2717_, 2);
v_u_2718_ = lean_ctor_get(v_sr_2713_, 2);
lean_inc_n(v_u_2718_, 2);
v_semiringInst_2719_ = lean_ctor_get(v_sr_2713_, 3);
lean_inc_ref(v_semiringInst_2719_);
lean_dec_ref(v_sr_2713_);
v___x_2720_ = l_Lean_Nat_mkType;
v___x_2721_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0));
v___x_2722_ = lean_box(0);
v___x_2723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2723_, 0, v_u_2718_);
lean_ctor_set(v___x_2723_, 1, v___x_2722_);
v___x_2724_ = l_Lean_mkConst(v___x_2721_, v___x_2723_);
v___x_2725_ = l_Lean_mkAppB(v___x_2724_, v_type_2717_, v_semiringInst_2719_);
v___x_2726_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_2708_, v_inst_2709_, v_inst_2710_, v_u_2718_, v_type_2717_, v___x_2720_, v___x_2725_);
v___x_2727_ = lean_apply_4(v_toBind_2711_, lean_box(0), lean_box(0), v___x_2726_, v___f_2712_);
return v___x_2727_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg(lean_object* v_inst_2728_, lean_object* v_inst_2729_, lean_object* v_inst_2730_, lean_object* v_inst_2731_){
_start:
{
lean_object* v_toApplicative_2732_; lean_object* v_toBind_2733_; lean_object* v_getSemiring_2734_; lean_object* v_modifySemiring_2735_; lean_object* v_toPure_2736_; lean_object* v___f_2737_; lean_object* v___f_2738_; lean_object* v___x_2739_; 
v_toApplicative_2732_ = lean_ctor_get(v_inst_2729_, 0);
v_toBind_2733_ = lean_ctor_get(v_inst_2729_, 1);
lean_inc_n(v_toBind_2733_, 3);
v_getSemiring_2734_ = lean_ctor_get(v_inst_2731_, 0);
lean_inc(v_getSemiring_2734_);
v_modifySemiring_2735_ = lean_ctor_get(v_inst_2731_, 1);
lean_inc(v_modifySemiring_2735_);
lean_dec_ref(v_inst_2731_);
v_toPure_2736_ = lean_ctor_get(v_toApplicative_2732_, 1);
lean_inc_n(v_toPure_2736_, 2);
v___f_2737_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2737_, 0, v_toPure_2736_);
lean_closure_set(v___f_2737_, 1, v_modifySemiring_2735_);
lean_closure_set(v___f_2737_, 2, v_toBind_2733_);
v___f_2738_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2738_, 0, v_toPure_2736_);
lean_closure_set(v___f_2738_, 1, v_inst_2728_);
lean_closure_set(v___f_2738_, 2, v_inst_2729_);
lean_closure_set(v___f_2738_, 3, v_inst_2730_);
lean_closure_set(v___f_2738_, 4, v_toBind_2733_);
lean_closure_set(v___f_2738_, 5, v___f_2737_);
v___x_2739_ = lean_apply_4(v_toBind_2733_, lean_box(0), lean_box(0), v_getSemiring_2734_, v___f_2738_);
return v___x_2739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27(lean_object* v_m_2740_, lean_object* v_inst_2741_, lean_object* v_inst_2742_, lean_object* v_inst_2743_, lean_object* v_inst_2744_){
_start:
{
lean_object* v___x_2745_; 
v___x_2745_ = l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg(v_inst_2741_, v_inst_2742_, v_inst_2743_, v_inst_2744_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__0(lean_object* v_addFn_2746_, lean_object* v_s_2747_){
_start:
{
lean_object* v_id_2748_; lean_object* v_type_2749_; lean_object* v_u_2750_; lean_object* v_semiringInst_2751_; lean_object* v_charInst_x3f_2752_; uint8_t v_symbolicChar_2753_; lean_object* v_mulFn_x3f_2754_; lean_object* v_powFn_x3f_2755_; lean_object* v_natCastFn_x3f_2756_; lean_object* v_natSMulFn_x3f_2757_; lean_object* v___x_2759_; uint8_t v_isShared_2760_; uint8_t v_isSharedCheck_2765_; 
v_id_2748_ = lean_ctor_get(v_s_2747_, 0);
v_type_2749_ = lean_ctor_get(v_s_2747_, 1);
v_u_2750_ = lean_ctor_get(v_s_2747_, 2);
v_semiringInst_2751_ = lean_ctor_get(v_s_2747_, 3);
v_charInst_x3f_2752_ = lean_ctor_get(v_s_2747_, 4);
v_symbolicChar_2753_ = lean_ctor_get_uint8(v_s_2747_, sizeof(void*)*10);
v_mulFn_x3f_2754_ = lean_ctor_get(v_s_2747_, 6);
v_powFn_x3f_2755_ = lean_ctor_get(v_s_2747_, 7);
v_natCastFn_x3f_2756_ = lean_ctor_get(v_s_2747_, 8);
v_natSMulFn_x3f_2757_ = lean_ctor_get(v_s_2747_, 9);
v_isSharedCheck_2765_ = !lean_is_exclusive(v_s_2747_);
if (v_isSharedCheck_2765_ == 0)
{
lean_object* v_unused_2766_; 
v_unused_2766_ = lean_ctor_get(v_s_2747_, 5);
lean_dec(v_unused_2766_);
v___x_2759_ = v_s_2747_;
v_isShared_2760_ = v_isSharedCheck_2765_;
goto v_resetjp_2758_;
}
else
{
lean_inc(v_natSMulFn_x3f_2757_);
lean_inc(v_natCastFn_x3f_2756_);
lean_inc(v_powFn_x3f_2755_);
lean_inc(v_mulFn_x3f_2754_);
lean_inc(v_charInst_x3f_2752_);
lean_inc(v_semiringInst_2751_);
lean_inc(v_u_2750_);
lean_inc(v_type_2749_);
lean_inc(v_id_2748_);
lean_dec(v_s_2747_);
v___x_2759_ = lean_box(0);
v_isShared_2760_ = v_isSharedCheck_2765_;
goto v_resetjp_2758_;
}
v_resetjp_2758_:
{
lean_object* v___x_2761_; lean_object* v___x_2763_; 
v___x_2761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2761_, 0, v_addFn_2746_);
if (v_isShared_2760_ == 0)
{
lean_ctor_set(v___x_2759_, 5, v___x_2761_);
v___x_2763_ = v___x_2759_;
goto v_reusejp_2762_;
}
else
{
lean_object* v_reuseFailAlloc_2764_; 
v_reuseFailAlloc_2764_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2764_, 0, v_id_2748_);
lean_ctor_set(v_reuseFailAlloc_2764_, 1, v_type_2749_);
lean_ctor_set(v_reuseFailAlloc_2764_, 2, v_u_2750_);
lean_ctor_set(v_reuseFailAlloc_2764_, 3, v_semiringInst_2751_);
lean_ctor_set(v_reuseFailAlloc_2764_, 4, v_charInst_x3f_2752_);
lean_ctor_set(v_reuseFailAlloc_2764_, 5, v___x_2761_);
lean_ctor_set(v_reuseFailAlloc_2764_, 6, v_mulFn_x3f_2754_);
lean_ctor_set(v_reuseFailAlloc_2764_, 7, v_powFn_x3f_2755_);
lean_ctor_set(v_reuseFailAlloc_2764_, 8, v_natCastFn_x3f_2756_);
lean_ctor_set(v_reuseFailAlloc_2764_, 9, v_natSMulFn_x3f_2757_);
lean_ctor_set_uint8(v_reuseFailAlloc_2764_, sizeof(void*)*10, v_symbolicChar_2753_);
v___x_2763_ = v_reuseFailAlloc_2764_;
goto v_reusejp_2762_;
}
v_reusejp_2762_:
{
return v___x_2763_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__2(lean_object* v_toPure_2767_, lean_object* v_modifySemiring_2768_, lean_object* v_toBind_2769_, lean_object* v_addFn_2770_){
_start:
{
lean_object* v___f_2771_; lean_object* v___f_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; 
lean_inc_ref(v_addFn_2770_);
v___f_2771_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2771_, 0, v_addFn_2770_);
v___f_2772_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2772_, 0, v_toPure_2767_);
lean_closure_set(v___f_2772_, 1, v_addFn_2770_);
v___x_2773_ = lean_apply_1(v_modifySemiring_2768_, v___f_2771_);
v___x_2774_ = lean_apply_4(v_toBind_2769_, lean_box(0), lean_box(0), v___x_2773_, v___f_2772_);
return v___x_2774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__1(lean_object* v_toPure_2775_, lean_object* v_inst_2776_, lean_object* v_inst_2777_, lean_object* v_inst_2778_, lean_object* v_inst_2779_, lean_object* v_toBind_2780_, lean_object* v___f_2781_, lean_object* v_sr_2782_){
_start:
{
lean_object* v_addFn_x3f_2783_; 
v_addFn_x3f_2783_ = lean_ctor_get(v_sr_2782_, 5);
if (lean_obj_tag(v_addFn_x3f_2783_) == 1)
{
lean_object* v_val_2784_; lean_object* v___x_2785_; 
lean_inc_ref(v_addFn_x3f_2783_);
lean_dec_ref(v_sr_2782_);
lean_dec(v___f_2781_);
lean_dec(v_toBind_2780_);
lean_dec_ref(v_inst_2779_);
lean_dec_ref(v_inst_2778_);
lean_dec_ref(v_inst_2777_);
lean_dec(v_inst_2776_);
v_val_2784_ = lean_ctor_get(v_addFn_x3f_2783_, 0);
lean_inc(v_val_2784_);
lean_dec_ref_known(v_addFn_x3f_2783_, 1);
v___x_2785_ = lean_apply_2(v_toPure_2775_, lean_box(0), v_val_2784_);
return v___x_2785_;
}
else
{
lean_object* v_type_2786_; lean_object* v_u_2787_; lean_object* v_semiringInst_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v_expectedInst_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; 
lean_dec(v_toPure_2775_);
v_type_2786_ = lean_ctor_get(v_sr_2782_, 1);
lean_inc_ref_n(v_type_2786_, 3);
v_u_2787_ = lean_ctor_get(v_sr_2782_, 2);
lean_inc_n(v_u_2787_, 2);
v_semiringInst_2788_ = lean_ctor_get(v_sr_2782_, 3);
lean_inc_ref(v_semiringInst_2788_);
lean_dec_ref(v_sr_2782_);
v___x_2789_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_2790_ = lean_box(0);
v___x_2791_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2791_, 0, v_u_2787_);
lean_ctor_set(v___x_2791_, 1, v___x_2790_);
lean_inc_ref(v___x_2791_);
v___x_2792_ = l_Lean_mkConst(v___x_2789_, v___x_2791_);
v___x_2793_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0));
v___x_2794_ = l_Lean_mkConst(v___x_2793_, v___x_2791_);
v___x_2795_ = l_Lean_mkAppB(v___x_2794_, v_type_2786_, v_semiringInst_2788_);
v_expectedInst_2796_ = l_Lean_mkAppB(v___x_2792_, v_type_2786_, v___x_2795_);
v___x_2797_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_2798_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_2799_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2776_, v_inst_2777_, v_inst_2778_, v_inst_2779_, v_type_2786_, v_u_2787_, v___x_2797_, v___x_2798_, v_expectedInst_2796_);
v___x_2800_ = lean_apply_4(v_toBind_2780_, lean_box(0), lean_box(0), v___x_2799_, v___f_2781_);
return v___x_2800_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg(lean_object* v_inst_2801_, lean_object* v_inst_2802_, lean_object* v_inst_2803_, lean_object* v_inst_2804_, lean_object* v_inst_2805_){
_start:
{
lean_object* v_toApplicative_2806_; lean_object* v_toBind_2807_; lean_object* v_getSemiring_2808_; lean_object* v_modifySemiring_2809_; lean_object* v_toPure_2810_; lean_object* v___f_2811_; lean_object* v___f_2812_; lean_object* v___x_2813_; 
v_toApplicative_2806_ = lean_ctor_get(v_inst_2803_, 0);
v_toBind_2807_ = lean_ctor_get(v_inst_2803_, 1);
lean_inc_n(v_toBind_2807_, 3);
v_getSemiring_2808_ = lean_ctor_get(v_inst_2805_, 0);
lean_inc(v_getSemiring_2808_);
v_modifySemiring_2809_ = lean_ctor_get(v_inst_2805_, 1);
lean_inc(v_modifySemiring_2809_);
lean_dec_ref(v_inst_2805_);
v_toPure_2810_ = lean_ctor_get(v_toApplicative_2806_, 1);
lean_inc_n(v_toPure_2810_, 2);
v___f_2811_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2811_, 0, v_toPure_2810_);
lean_closure_set(v___f_2811_, 1, v_modifySemiring_2809_);
lean_closure_set(v___f_2811_, 2, v_toBind_2807_);
v___f_2812_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2812_, 0, v_toPure_2810_);
lean_closure_set(v___f_2812_, 1, v_inst_2801_);
lean_closure_set(v___f_2812_, 2, v_inst_2802_);
lean_closure_set(v___f_2812_, 3, v_inst_2803_);
lean_closure_set(v___f_2812_, 4, v_inst_2804_);
lean_closure_set(v___f_2812_, 5, v_toBind_2807_);
lean_closure_set(v___f_2812_, 6, v___f_2811_);
v___x_2813_ = lean_apply_4(v_toBind_2807_, lean_box(0), lean_box(0), v_getSemiring_2808_, v___f_2812_);
return v___x_2813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27(lean_object* v_m_2814_, lean_object* v_inst_2815_, lean_object* v_inst_2816_, lean_object* v_inst_2817_, lean_object* v_inst_2818_, lean_object* v_inst_2819_){
_start:
{
lean_object* v___x_2820_; 
v___x_2820_ = l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg(v_inst_2815_, v_inst_2816_, v_inst_2817_, v_inst_2818_, v_inst_2819_);
return v___x_2820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__0(lean_object* v_mulFn_2821_, lean_object* v_s_2822_){
_start:
{
lean_object* v_id_2823_; lean_object* v_type_2824_; lean_object* v_u_2825_; lean_object* v_semiringInst_2826_; lean_object* v_charInst_x3f_2827_; uint8_t v_symbolicChar_2828_; lean_object* v_addFn_x3f_2829_; lean_object* v_powFn_x3f_2830_; lean_object* v_natCastFn_x3f_2831_; lean_object* v_natSMulFn_x3f_2832_; lean_object* v___x_2834_; uint8_t v_isShared_2835_; uint8_t v_isSharedCheck_2840_; 
v_id_2823_ = lean_ctor_get(v_s_2822_, 0);
v_type_2824_ = lean_ctor_get(v_s_2822_, 1);
v_u_2825_ = lean_ctor_get(v_s_2822_, 2);
v_semiringInst_2826_ = lean_ctor_get(v_s_2822_, 3);
v_charInst_x3f_2827_ = lean_ctor_get(v_s_2822_, 4);
v_symbolicChar_2828_ = lean_ctor_get_uint8(v_s_2822_, sizeof(void*)*10);
v_addFn_x3f_2829_ = lean_ctor_get(v_s_2822_, 5);
v_powFn_x3f_2830_ = lean_ctor_get(v_s_2822_, 7);
v_natCastFn_x3f_2831_ = lean_ctor_get(v_s_2822_, 8);
v_natSMulFn_x3f_2832_ = lean_ctor_get(v_s_2822_, 9);
v_isSharedCheck_2840_ = !lean_is_exclusive(v_s_2822_);
if (v_isSharedCheck_2840_ == 0)
{
lean_object* v_unused_2841_; 
v_unused_2841_ = lean_ctor_get(v_s_2822_, 6);
lean_dec(v_unused_2841_);
v___x_2834_ = v_s_2822_;
v_isShared_2835_ = v_isSharedCheck_2840_;
goto v_resetjp_2833_;
}
else
{
lean_inc(v_natSMulFn_x3f_2832_);
lean_inc(v_natCastFn_x3f_2831_);
lean_inc(v_powFn_x3f_2830_);
lean_inc(v_addFn_x3f_2829_);
lean_inc(v_charInst_x3f_2827_);
lean_inc(v_semiringInst_2826_);
lean_inc(v_u_2825_);
lean_inc(v_type_2824_);
lean_inc(v_id_2823_);
lean_dec(v_s_2822_);
v___x_2834_ = lean_box(0);
v_isShared_2835_ = v_isSharedCheck_2840_;
goto v_resetjp_2833_;
}
v_resetjp_2833_:
{
lean_object* v___x_2836_; lean_object* v___x_2838_; 
v___x_2836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2836_, 0, v_mulFn_2821_);
if (v_isShared_2835_ == 0)
{
lean_ctor_set(v___x_2834_, 6, v___x_2836_);
v___x_2838_ = v___x_2834_;
goto v_reusejp_2837_;
}
else
{
lean_object* v_reuseFailAlloc_2839_; 
v_reuseFailAlloc_2839_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2839_, 0, v_id_2823_);
lean_ctor_set(v_reuseFailAlloc_2839_, 1, v_type_2824_);
lean_ctor_set(v_reuseFailAlloc_2839_, 2, v_u_2825_);
lean_ctor_set(v_reuseFailAlloc_2839_, 3, v_semiringInst_2826_);
lean_ctor_set(v_reuseFailAlloc_2839_, 4, v_charInst_x3f_2827_);
lean_ctor_set(v_reuseFailAlloc_2839_, 5, v_addFn_x3f_2829_);
lean_ctor_set(v_reuseFailAlloc_2839_, 6, v___x_2836_);
lean_ctor_set(v_reuseFailAlloc_2839_, 7, v_powFn_x3f_2830_);
lean_ctor_set(v_reuseFailAlloc_2839_, 8, v_natCastFn_x3f_2831_);
lean_ctor_set(v_reuseFailAlloc_2839_, 9, v_natSMulFn_x3f_2832_);
lean_ctor_set_uint8(v_reuseFailAlloc_2839_, sizeof(void*)*10, v_symbolicChar_2828_);
v___x_2838_ = v_reuseFailAlloc_2839_;
goto v_reusejp_2837_;
}
v_reusejp_2837_:
{
return v___x_2838_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__2(lean_object* v_toPure_2842_, lean_object* v_modifySemiring_2843_, lean_object* v_toBind_2844_, lean_object* v_mulFn_2845_){
_start:
{
lean_object* v___f_2846_; lean_object* v___f_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; 
lean_inc_ref(v_mulFn_2845_);
v___f_2846_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2846_, 0, v_mulFn_2845_);
v___f_2847_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2847_, 0, v_toPure_2842_);
lean_closure_set(v___f_2847_, 1, v_mulFn_2845_);
v___x_2848_ = lean_apply_1(v_modifySemiring_2843_, v___f_2846_);
v___x_2849_ = lean_apply_4(v_toBind_2844_, lean_box(0), lean_box(0), v___x_2848_, v___f_2847_);
return v___x_2849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__1(lean_object* v_toPure_2850_, lean_object* v_inst_2851_, lean_object* v_inst_2852_, lean_object* v_inst_2853_, lean_object* v_inst_2854_, lean_object* v_toBind_2855_, lean_object* v___f_2856_, lean_object* v_sr_2857_){
_start:
{
lean_object* v_mulFn_x3f_2858_; 
v_mulFn_x3f_2858_ = lean_ctor_get(v_sr_2857_, 6);
if (lean_obj_tag(v_mulFn_x3f_2858_) == 1)
{
lean_object* v_val_2859_; lean_object* v___x_2860_; 
lean_inc_ref(v_mulFn_x3f_2858_);
lean_dec_ref(v_sr_2857_);
lean_dec(v___f_2856_);
lean_dec(v_toBind_2855_);
lean_dec_ref(v_inst_2854_);
lean_dec_ref(v_inst_2853_);
lean_dec_ref(v_inst_2852_);
lean_dec(v_inst_2851_);
v_val_2859_ = lean_ctor_get(v_mulFn_x3f_2858_, 0);
lean_inc(v_val_2859_);
lean_dec_ref_known(v_mulFn_x3f_2858_, 1);
v___x_2860_ = lean_apply_2(v_toPure_2850_, lean_box(0), v_val_2859_);
return v___x_2860_;
}
else
{
lean_object* v_type_2861_; lean_object* v_u_2862_; lean_object* v_semiringInst_2863_; lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v_expectedInst_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; 
lean_dec(v_toPure_2850_);
v_type_2861_ = lean_ctor_get(v_sr_2857_, 1);
lean_inc_ref_n(v_type_2861_, 3);
v_u_2862_ = lean_ctor_get(v_sr_2857_, 2);
lean_inc_n(v_u_2862_, 2);
v_semiringInst_2863_ = lean_ctor_get(v_sr_2857_, 3);
lean_inc_ref(v_semiringInst_2863_);
lean_dec_ref(v_sr_2857_);
v___x_2864_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1));
v___x_2865_ = lean_box(0);
v___x_2866_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2866_, 0, v_u_2862_);
lean_ctor_set(v___x_2866_, 1, v___x_2865_);
lean_inc_ref(v___x_2866_);
v___x_2867_ = l_Lean_mkConst(v___x_2864_, v___x_2866_);
v___x_2868_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3));
v___x_2869_ = l_Lean_mkConst(v___x_2868_, v___x_2866_);
v___x_2870_ = l_Lean_mkAppB(v___x_2869_, v_type_2861_, v_semiringInst_2863_);
v_expectedInst_2871_ = l_Lean_mkAppB(v___x_2867_, v_type_2861_, v___x_2870_);
v___x_2872_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5));
v___x_2873_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7));
v___x_2874_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2851_, v_inst_2852_, v_inst_2853_, v_inst_2854_, v_type_2861_, v_u_2862_, v___x_2872_, v___x_2873_, v_expectedInst_2871_);
v___x_2875_ = lean_apply_4(v_toBind_2855_, lean_box(0), lean_box(0), v___x_2874_, v___f_2856_);
return v___x_2875_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg(lean_object* v_inst_2876_, lean_object* v_inst_2877_, lean_object* v_inst_2878_, lean_object* v_inst_2879_, lean_object* v_inst_2880_){
_start:
{
lean_object* v_toApplicative_2881_; lean_object* v_toBind_2882_; lean_object* v_getSemiring_2883_; lean_object* v_modifySemiring_2884_; lean_object* v_toPure_2885_; lean_object* v___f_2886_; lean_object* v___f_2887_; lean_object* v___x_2888_; 
v_toApplicative_2881_ = lean_ctor_get(v_inst_2878_, 0);
v_toBind_2882_ = lean_ctor_get(v_inst_2878_, 1);
lean_inc_n(v_toBind_2882_, 3);
v_getSemiring_2883_ = lean_ctor_get(v_inst_2880_, 0);
lean_inc(v_getSemiring_2883_);
v_modifySemiring_2884_ = lean_ctor_get(v_inst_2880_, 1);
lean_inc(v_modifySemiring_2884_);
lean_dec_ref(v_inst_2880_);
v_toPure_2885_ = lean_ctor_get(v_toApplicative_2881_, 1);
lean_inc_n(v_toPure_2885_, 2);
v___f_2886_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2886_, 0, v_toPure_2885_);
lean_closure_set(v___f_2886_, 1, v_modifySemiring_2884_);
lean_closure_set(v___f_2886_, 2, v_toBind_2882_);
v___f_2887_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2887_, 0, v_toPure_2885_);
lean_closure_set(v___f_2887_, 1, v_inst_2876_);
lean_closure_set(v___f_2887_, 2, v_inst_2877_);
lean_closure_set(v___f_2887_, 3, v_inst_2878_);
lean_closure_set(v___f_2887_, 4, v_inst_2879_);
lean_closure_set(v___f_2887_, 5, v_toBind_2882_);
lean_closure_set(v___f_2887_, 6, v___f_2886_);
v___x_2888_ = lean_apply_4(v_toBind_2882_, lean_box(0), lean_box(0), v_getSemiring_2883_, v___f_2887_);
return v___x_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27(lean_object* v_m_2889_, lean_object* v_inst_2890_, lean_object* v_inst_2891_, lean_object* v_inst_2892_, lean_object* v_inst_2893_, lean_object* v_inst_2894_){
_start:
{
lean_object* v___x_2895_; 
v___x_2895_ = l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg(v_inst_2890_, v_inst_2891_, v_inst_2892_, v_inst_2893_, v_inst_2894_);
return v___x_2895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__0(lean_object* v_powFn_2896_, lean_object* v_s_2897_){
_start:
{
lean_object* v_id_2898_; lean_object* v_type_2899_; lean_object* v_u_2900_; lean_object* v_semiringInst_2901_; lean_object* v_charInst_x3f_2902_; uint8_t v_symbolicChar_2903_; lean_object* v_addFn_x3f_2904_; lean_object* v_mulFn_x3f_2905_; lean_object* v_natCastFn_x3f_2906_; lean_object* v_natSMulFn_x3f_2907_; lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2915_; 
v_id_2898_ = lean_ctor_get(v_s_2897_, 0);
v_type_2899_ = lean_ctor_get(v_s_2897_, 1);
v_u_2900_ = lean_ctor_get(v_s_2897_, 2);
v_semiringInst_2901_ = lean_ctor_get(v_s_2897_, 3);
v_charInst_x3f_2902_ = lean_ctor_get(v_s_2897_, 4);
v_symbolicChar_2903_ = lean_ctor_get_uint8(v_s_2897_, sizeof(void*)*10);
v_addFn_x3f_2904_ = lean_ctor_get(v_s_2897_, 5);
v_mulFn_x3f_2905_ = lean_ctor_get(v_s_2897_, 6);
v_natCastFn_x3f_2906_ = lean_ctor_get(v_s_2897_, 8);
v_natSMulFn_x3f_2907_ = lean_ctor_get(v_s_2897_, 9);
v_isSharedCheck_2915_ = !lean_is_exclusive(v_s_2897_);
if (v_isSharedCheck_2915_ == 0)
{
lean_object* v_unused_2916_; 
v_unused_2916_ = lean_ctor_get(v_s_2897_, 7);
lean_dec(v_unused_2916_);
v___x_2909_ = v_s_2897_;
v_isShared_2910_ = v_isSharedCheck_2915_;
goto v_resetjp_2908_;
}
else
{
lean_inc(v_natSMulFn_x3f_2907_);
lean_inc(v_natCastFn_x3f_2906_);
lean_inc(v_mulFn_x3f_2905_);
lean_inc(v_addFn_x3f_2904_);
lean_inc(v_charInst_x3f_2902_);
lean_inc(v_semiringInst_2901_);
lean_inc(v_u_2900_);
lean_inc(v_type_2899_);
lean_inc(v_id_2898_);
lean_dec(v_s_2897_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2915_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v___x_2911_; lean_object* v___x_2913_; 
v___x_2911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2911_, 0, v_powFn_2896_);
if (v_isShared_2910_ == 0)
{
lean_ctor_set(v___x_2909_, 7, v___x_2911_);
v___x_2913_ = v___x_2909_;
goto v_reusejp_2912_;
}
else
{
lean_object* v_reuseFailAlloc_2914_; 
v_reuseFailAlloc_2914_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2914_, 0, v_id_2898_);
lean_ctor_set(v_reuseFailAlloc_2914_, 1, v_type_2899_);
lean_ctor_set(v_reuseFailAlloc_2914_, 2, v_u_2900_);
lean_ctor_set(v_reuseFailAlloc_2914_, 3, v_semiringInst_2901_);
lean_ctor_set(v_reuseFailAlloc_2914_, 4, v_charInst_x3f_2902_);
lean_ctor_set(v_reuseFailAlloc_2914_, 5, v_addFn_x3f_2904_);
lean_ctor_set(v_reuseFailAlloc_2914_, 6, v_mulFn_x3f_2905_);
lean_ctor_set(v_reuseFailAlloc_2914_, 7, v___x_2911_);
lean_ctor_set(v_reuseFailAlloc_2914_, 8, v_natCastFn_x3f_2906_);
lean_ctor_set(v_reuseFailAlloc_2914_, 9, v_natSMulFn_x3f_2907_);
lean_ctor_set_uint8(v_reuseFailAlloc_2914_, sizeof(void*)*10, v_symbolicChar_2903_);
v___x_2913_ = v_reuseFailAlloc_2914_;
goto v_reusejp_2912_;
}
v_reusejp_2912_:
{
return v___x_2913_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__2(lean_object* v_toPure_2917_, lean_object* v_modifySemiring_2918_, lean_object* v_toBind_2919_, lean_object* v_powFn_2920_){
_start:
{
lean_object* v___f_2921_; lean_object* v___f_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; 
lean_inc_ref(v_powFn_2920_);
v___f_2921_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2921_, 0, v_powFn_2920_);
v___f_2922_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2922_, 0, v_toPure_2917_);
lean_closure_set(v___f_2922_, 1, v_powFn_2920_);
v___x_2923_ = lean_apply_1(v_modifySemiring_2918_, v___f_2921_);
v___x_2924_ = lean_apply_4(v_toBind_2919_, lean_box(0), lean_box(0), v___x_2923_, v___f_2922_);
return v___x_2924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__1(lean_object* v_toPure_2925_, lean_object* v_inst_2926_, lean_object* v_inst_2927_, lean_object* v_inst_2928_, lean_object* v_inst_2929_, lean_object* v_toBind_2930_, lean_object* v___f_2931_, lean_object* v_sr_2932_){
_start:
{
lean_object* v_powFn_x3f_2933_; 
v_powFn_x3f_2933_ = lean_ctor_get(v_sr_2932_, 7);
if (lean_obj_tag(v_powFn_x3f_2933_) == 1)
{
lean_object* v_val_2934_; lean_object* v___x_2935_; 
lean_inc_ref(v_powFn_x3f_2933_);
lean_dec_ref(v_sr_2932_);
lean_dec(v___f_2931_);
lean_dec(v_toBind_2930_);
lean_dec_ref(v_inst_2929_);
lean_dec_ref(v_inst_2928_);
lean_dec_ref(v_inst_2927_);
lean_dec(v_inst_2926_);
v_val_2934_ = lean_ctor_get(v_powFn_x3f_2933_, 0);
lean_inc(v_val_2934_);
lean_dec_ref_known(v_powFn_x3f_2933_, 1);
v___x_2935_ = lean_apply_2(v_toPure_2925_, lean_box(0), v_val_2934_);
return v___x_2935_;
}
else
{
lean_object* v_type_2936_; lean_object* v_u_2937_; lean_object* v_semiringInst_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; 
lean_dec(v_toPure_2925_);
v_type_2936_ = lean_ctor_get(v_sr_2932_, 1);
lean_inc_ref(v_type_2936_);
v_u_2937_ = lean_ctor_get(v_sr_2932_, 2);
lean_inc(v_u_2937_);
v_semiringInst_2938_ = lean_ctor_get(v_sr_2932_, 3);
lean_inc_ref(v_semiringInst_2938_);
lean_dec_ref(v_sr_2932_);
v___x_2939_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_2926_, v_inst_2927_, v_inst_2928_, v_inst_2929_, v_u_2937_, v_type_2936_, v_semiringInst_2938_);
v___x_2940_ = lean_apply_4(v_toBind_2930_, lean_box(0), lean_box(0), v___x_2939_, v___f_2931_);
return v___x_2940_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg(lean_object* v_inst_2941_, lean_object* v_inst_2942_, lean_object* v_inst_2943_, lean_object* v_inst_2944_, lean_object* v_inst_2945_){
_start:
{
lean_object* v_toApplicative_2946_; lean_object* v_toBind_2947_; lean_object* v_getSemiring_2948_; lean_object* v_modifySemiring_2949_; lean_object* v_toPure_2950_; lean_object* v___f_2951_; lean_object* v___f_2952_; lean_object* v___x_2953_; 
v_toApplicative_2946_ = lean_ctor_get(v_inst_2943_, 0);
v_toBind_2947_ = lean_ctor_get(v_inst_2943_, 1);
lean_inc_n(v_toBind_2947_, 3);
v_getSemiring_2948_ = lean_ctor_get(v_inst_2945_, 0);
lean_inc(v_getSemiring_2948_);
v_modifySemiring_2949_ = lean_ctor_get(v_inst_2945_, 1);
lean_inc(v_modifySemiring_2949_);
lean_dec_ref(v_inst_2945_);
v_toPure_2950_ = lean_ctor_get(v_toApplicative_2946_, 1);
lean_inc_n(v_toPure_2950_, 2);
v___f_2951_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2951_, 0, v_toPure_2950_);
lean_closure_set(v___f_2951_, 1, v_modifySemiring_2949_);
lean_closure_set(v___f_2951_, 2, v_toBind_2947_);
v___f_2952_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2952_, 0, v_toPure_2950_);
lean_closure_set(v___f_2952_, 1, v_inst_2941_);
lean_closure_set(v___f_2952_, 2, v_inst_2942_);
lean_closure_set(v___f_2952_, 3, v_inst_2943_);
lean_closure_set(v___f_2952_, 4, v_inst_2944_);
lean_closure_set(v___f_2952_, 5, v_toBind_2947_);
lean_closure_set(v___f_2952_, 6, v___f_2951_);
v___x_2953_ = lean_apply_4(v_toBind_2947_, lean_box(0), lean_box(0), v_getSemiring_2948_, v___f_2952_);
return v___x_2953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27(lean_object* v_m_2954_, lean_object* v_inst_2955_, lean_object* v_inst_2956_, lean_object* v_inst_2957_, lean_object* v_inst_2958_, lean_object* v_inst_2959_){
_start:
{
lean_object* v___x_2960_; 
v___x_2960_ = l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg(v_inst_2955_, v_inst_2956_, v_inst_2957_, v_inst_2958_, v_inst_2959_);
return v___x_2960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__0(lean_object* v_natCastFn_2961_, lean_object* v_s_2962_){
_start:
{
lean_object* v_id_2963_; lean_object* v_type_2964_; lean_object* v_u_2965_; lean_object* v_semiringInst_2966_; lean_object* v_charInst_x3f_2967_; uint8_t v_symbolicChar_2968_; lean_object* v_addFn_x3f_2969_; lean_object* v_mulFn_x3f_2970_; lean_object* v_powFn_x3f_2971_; lean_object* v_natSMulFn_x3f_2972_; lean_object* v___x_2974_; uint8_t v_isShared_2975_; uint8_t v_isSharedCheck_2980_; 
v_id_2963_ = lean_ctor_get(v_s_2962_, 0);
v_type_2964_ = lean_ctor_get(v_s_2962_, 1);
v_u_2965_ = lean_ctor_get(v_s_2962_, 2);
v_semiringInst_2966_ = lean_ctor_get(v_s_2962_, 3);
v_charInst_x3f_2967_ = lean_ctor_get(v_s_2962_, 4);
v_symbolicChar_2968_ = lean_ctor_get_uint8(v_s_2962_, sizeof(void*)*10);
v_addFn_x3f_2969_ = lean_ctor_get(v_s_2962_, 5);
v_mulFn_x3f_2970_ = lean_ctor_get(v_s_2962_, 6);
v_powFn_x3f_2971_ = lean_ctor_get(v_s_2962_, 7);
v_natSMulFn_x3f_2972_ = lean_ctor_get(v_s_2962_, 9);
v_isSharedCheck_2980_ = !lean_is_exclusive(v_s_2962_);
if (v_isSharedCheck_2980_ == 0)
{
lean_object* v_unused_2981_; 
v_unused_2981_ = lean_ctor_get(v_s_2962_, 8);
lean_dec(v_unused_2981_);
v___x_2974_ = v_s_2962_;
v_isShared_2975_ = v_isSharedCheck_2980_;
goto v_resetjp_2973_;
}
else
{
lean_inc(v_natSMulFn_x3f_2972_);
lean_inc(v_powFn_x3f_2971_);
lean_inc(v_mulFn_x3f_2970_);
lean_inc(v_addFn_x3f_2969_);
lean_inc(v_charInst_x3f_2967_);
lean_inc(v_semiringInst_2966_);
lean_inc(v_u_2965_);
lean_inc(v_type_2964_);
lean_inc(v_id_2963_);
lean_dec(v_s_2962_);
v___x_2974_ = lean_box(0);
v_isShared_2975_ = v_isSharedCheck_2980_;
goto v_resetjp_2973_;
}
v_resetjp_2973_:
{
lean_object* v___x_2976_; lean_object* v___x_2978_; 
v___x_2976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2976_, 0, v_natCastFn_2961_);
if (v_isShared_2975_ == 0)
{
lean_ctor_set(v___x_2974_, 8, v___x_2976_);
v___x_2978_ = v___x_2974_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2979_; 
v_reuseFailAlloc_2979_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2979_, 0, v_id_2963_);
lean_ctor_set(v_reuseFailAlloc_2979_, 1, v_type_2964_);
lean_ctor_set(v_reuseFailAlloc_2979_, 2, v_u_2965_);
lean_ctor_set(v_reuseFailAlloc_2979_, 3, v_semiringInst_2966_);
lean_ctor_set(v_reuseFailAlloc_2979_, 4, v_charInst_x3f_2967_);
lean_ctor_set(v_reuseFailAlloc_2979_, 5, v_addFn_x3f_2969_);
lean_ctor_set(v_reuseFailAlloc_2979_, 6, v_mulFn_x3f_2970_);
lean_ctor_set(v_reuseFailAlloc_2979_, 7, v_powFn_x3f_2971_);
lean_ctor_set(v_reuseFailAlloc_2979_, 8, v___x_2976_);
lean_ctor_set(v_reuseFailAlloc_2979_, 9, v_natSMulFn_x3f_2972_);
lean_ctor_set_uint8(v_reuseFailAlloc_2979_, sizeof(void*)*10, v_symbolicChar_2968_);
v___x_2978_ = v_reuseFailAlloc_2979_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
return v___x_2978_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__2(lean_object* v_toPure_2982_, lean_object* v_modifySemiring_2983_, lean_object* v_toBind_2984_, lean_object* v_natCastFn_2985_){
_start:
{
lean_object* v___f_2986_; lean_object* v___f_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; 
lean_inc_ref(v_natCastFn_2985_);
v___f_2986_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2986_, 0, v_natCastFn_2985_);
v___f_2987_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2987_, 0, v_toPure_2982_);
lean_closure_set(v___f_2987_, 1, v_natCastFn_2985_);
v___x_2988_ = lean_apply_1(v_modifySemiring_2983_, v___f_2986_);
v___x_2989_ = lean_apply_4(v_toBind_2984_, lean_box(0), lean_box(0), v___x_2988_, v___f_2987_);
return v___x_2989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__1(lean_object* v_toPure_2990_, lean_object* v_inst_2991_, lean_object* v_inst_2992_, lean_object* v_inst_2993_, lean_object* v_toBind_2994_, lean_object* v___f_2995_, lean_object* v_sr_2996_){
_start:
{
lean_object* v_natCastFn_x3f_2997_; 
v_natCastFn_x3f_2997_ = lean_ctor_get(v_sr_2996_, 8);
if (lean_obj_tag(v_natCastFn_x3f_2997_) == 1)
{
lean_object* v_val_2998_; lean_object* v___x_2999_; 
lean_inc_ref(v_natCastFn_x3f_2997_);
lean_dec_ref(v_sr_2996_);
lean_dec(v___f_2995_);
lean_dec(v_toBind_2994_);
lean_dec_ref(v_inst_2993_);
lean_dec_ref(v_inst_2992_);
lean_dec(v_inst_2991_);
v_val_2998_ = lean_ctor_get(v_natCastFn_x3f_2997_, 0);
lean_inc(v_val_2998_);
lean_dec_ref_known(v_natCastFn_x3f_2997_, 1);
v___x_2999_ = lean_apply_2(v_toPure_2990_, lean_box(0), v_val_2998_);
return v___x_2999_;
}
else
{
lean_object* v_type_3000_; lean_object* v_u_3001_; lean_object* v_semiringInst_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; 
lean_dec(v_toPure_2990_);
v_type_3000_ = lean_ctor_get(v_sr_2996_, 1);
lean_inc_ref(v_type_3000_);
v_u_3001_ = lean_ctor_get(v_sr_2996_, 2);
lean_inc(v_u_3001_);
v_semiringInst_3002_ = lean_ctor_get(v_sr_2996_, 3);
lean_inc_ref(v_semiringInst_3002_);
lean_dec_ref(v_sr_2996_);
v___x_3003_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_2991_, v_inst_2992_, v_inst_2993_, v_u_3001_, v_type_3000_, v_semiringInst_3002_);
v___x_3004_ = lean_apply_4(v_toBind_2994_, lean_box(0), lean_box(0), v___x_3003_, v___f_2995_);
return v___x_3004_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg(lean_object* v_inst_3005_, lean_object* v_inst_3006_, lean_object* v_inst_3007_, lean_object* v_inst_3008_){
_start:
{
lean_object* v_toApplicative_3009_; lean_object* v_toBind_3010_; lean_object* v_getSemiring_3011_; lean_object* v_modifySemiring_3012_; lean_object* v_toPure_3013_; lean_object* v___f_3014_; lean_object* v___f_3015_; lean_object* v___x_3016_; 
v_toApplicative_3009_ = lean_ctor_get(v_inst_3006_, 0);
v_toBind_3010_ = lean_ctor_get(v_inst_3006_, 1);
lean_inc_n(v_toBind_3010_, 3);
v_getSemiring_3011_ = lean_ctor_get(v_inst_3008_, 0);
lean_inc(v_getSemiring_3011_);
v_modifySemiring_3012_ = lean_ctor_get(v_inst_3008_, 1);
lean_inc(v_modifySemiring_3012_);
lean_dec_ref(v_inst_3008_);
v_toPure_3013_ = lean_ctor_get(v_toApplicative_3009_, 1);
lean_inc_n(v_toPure_3013_, 2);
v___f_3014_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3014_, 0, v_toPure_3013_);
lean_closure_set(v___f_3014_, 1, v_modifySemiring_3012_);
lean_closure_set(v___f_3014_, 2, v_toBind_3010_);
v___f_3015_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__1), 7, 6);
lean_closure_set(v___f_3015_, 0, v_toPure_3013_);
lean_closure_set(v___f_3015_, 1, v_inst_3005_);
lean_closure_set(v___f_3015_, 2, v_inst_3006_);
lean_closure_set(v___f_3015_, 3, v_inst_3007_);
lean_closure_set(v___f_3015_, 4, v_toBind_3010_);
lean_closure_set(v___f_3015_, 5, v___f_3014_);
v___x_3016_ = lean_apply_4(v_toBind_3010_, lean_box(0), lean_box(0), v_getSemiring_3011_, v___f_3015_);
return v___x_3016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27(lean_object* v_m_3017_, lean_object* v_inst_3018_, lean_object* v_inst_3019_, lean_object* v_inst_3020_, lean_object* v_inst_3021_){
_start:
{
lean_object* v___x_3022_; 
v___x_3022_ = l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg(v_inst_3018_, v_inst_3019_, v_inst_3020_, v_inst_3021_);
return v___x_3022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__0(lean_object* v_toQFn_3023_, lean_object* v_s_3024_){
_start:
{
lean_object* v_toSemiring_3025_; lean_object* v_ringId_3026_; lean_object* v_commSemiringInst_3027_; lean_object* v_addRightCancelInst_x3f_3028_; lean_object* v___x_3030_; uint8_t v_isShared_3031_; uint8_t v_isSharedCheck_3036_; 
v_toSemiring_3025_ = lean_ctor_get(v_s_3024_, 0);
v_ringId_3026_ = lean_ctor_get(v_s_3024_, 1);
v_commSemiringInst_3027_ = lean_ctor_get(v_s_3024_, 2);
v_addRightCancelInst_x3f_3028_ = lean_ctor_get(v_s_3024_, 3);
v_isSharedCheck_3036_ = !lean_is_exclusive(v_s_3024_);
if (v_isSharedCheck_3036_ == 0)
{
lean_object* v_unused_3037_; 
v_unused_3037_ = lean_ctor_get(v_s_3024_, 4);
lean_dec(v_unused_3037_);
v___x_3030_ = v_s_3024_;
v_isShared_3031_ = v_isSharedCheck_3036_;
goto v_resetjp_3029_;
}
else
{
lean_inc(v_addRightCancelInst_x3f_3028_);
lean_inc(v_commSemiringInst_3027_);
lean_inc(v_ringId_3026_);
lean_inc(v_toSemiring_3025_);
lean_dec(v_s_3024_);
v___x_3030_ = lean_box(0);
v_isShared_3031_ = v_isSharedCheck_3036_;
goto v_resetjp_3029_;
}
v_resetjp_3029_:
{
lean_object* v___x_3032_; lean_object* v___x_3034_; 
v___x_3032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3032_, 0, v_toQFn_3023_);
if (v_isShared_3031_ == 0)
{
lean_ctor_set(v___x_3030_, 4, v___x_3032_);
v___x_3034_ = v___x_3030_;
goto v_reusejp_3033_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v_toSemiring_3025_);
lean_ctor_set(v_reuseFailAlloc_3035_, 1, v_ringId_3026_);
lean_ctor_set(v_reuseFailAlloc_3035_, 2, v_commSemiringInst_3027_);
lean_ctor_set(v_reuseFailAlloc_3035_, 3, v_addRightCancelInst_x3f_3028_);
lean_ctor_set(v_reuseFailAlloc_3035_, 4, v___x_3032_);
v___x_3034_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3033_;
}
v_reusejp_3033_:
{
return v___x_3034_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__1(lean_object* v_toPure_3038_, lean_object* v_toQFn_3039_, lean_object* v_____r_3040_){
_start:
{
lean_object* v___x_3041_; 
v___x_3041_ = lean_apply_2(v_toPure_3038_, lean_box(0), v_toQFn_3039_);
return v___x_3041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__2(lean_object* v_toPure_3042_, lean_object* v_modifyCommSemiring_3043_, lean_object* v_toBind_3044_, lean_object* v_toQFn_3045_){
_start:
{
lean_object* v___f_3046_; lean_object* v___f_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
lean_inc_ref(v_toQFn_3045_);
v___f_3046_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3046_, 0, v_toQFn_3045_);
v___f_3047_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3047_, 0, v_toPure_3042_);
lean_closure_set(v___f_3047_, 1, v_toQFn_3045_);
v___x_3048_ = lean_apply_1(v_modifyCommSemiring_3043_, v___f_3046_);
v___x_3049_ = lean_apply_4(v_toBind_3044_, lean_box(0), lean_box(0), v___x_3048_, v___f_3047_);
return v___x_3049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3(lean_object* v_toPure_3058_, lean_object* v_inst_3059_, lean_object* v_toBind_3060_, lean_object* v___f_3061_, lean_object* v_s_3062_){
_start:
{
lean_object* v_toQFn_x3f_3063_; 
v_toQFn_x3f_3063_ = lean_ctor_get(v_s_3062_, 4);
if (lean_obj_tag(v_toQFn_x3f_3063_) == 1)
{
lean_object* v_val_3064_; lean_object* v___x_3065_; 
lean_inc_ref(v_toQFn_x3f_3063_);
lean_dec_ref(v_s_3062_);
lean_dec(v___f_3061_);
lean_dec(v_toBind_3060_);
lean_dec_ref(v_inst_3059_);
v_val_3064_ = lean_ctor_get(v_toQFn_x3f_3063_, 0);
lean_inc(v_val_3064_);
lean_dec_ref_known(v_toQFn_x3f_3063_, 1);
v___x_3065_ = lean_apply_2(v_toPure_3058_, lean_box(0), v_val_3064_);
return v___x_3065_;
}
else
{
lean_object* v_toSemiring_3066_; lean_object* v_canonExpr_3067_; lean_object* v___x_3069_; uint8_t v_isShared_3070_; uint8_t v_isSharedCheck_3083_; 
lean_dec(v_toPure_3058_);
v_toSemiring_3066_ = lean_ctor_get(v_s_3062_, 0);
lean_inc_ref(v_toSemiring_3066_);
lean_dec_ref(v_s_3062_);
v_canonExpr_3067_ = lean_ctor_get(v_inst_3059_, 0);
v_isSharedCheck_3083_ = !lean_is_exclusive(v_inst_3059_);
if (v_isSharedCheck_3083_ == 0)
{
lean_object* v_unused_3084_; 
v_unused_3084_ = lean_ctor_get(v_inst_3059_, 1);
lean_dec(v_unused_3084_);
v___x_3069_ = v_inst_3059_;
v_isShared_3070_ = v_isSharedCheck_3083_;
goto v_resetjp_3068_;
}
else
{
lean_inc(v_canonExpr_3067_);
lean_dec(v_inst_3059_);
v___x_3069_ = lean_box(0);
v_isShared_3070_ = v_isSharedCheck_3083_;
goto v_resetjp_3068_;
}
v_resetjp_3068_:
{
lean_object* v_type_3071_; lean_object* v_u_3072_; lean_object* v_semiringInst_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3077_; 
v_type_3071_ = lean_ctor_get(v_toSemiring_3066_, 1);
lean_inc_ref(v_type_3071_);
v_u_3072_ = lean_ctor_get(v_toSemiring_3066_, 2);
lean_inc(v_u_3072_);
v_semiringInst_3073_ = lean_ctor_get(v_toSemiring_3066_, 3);
lean_inc_ref(v_semiringInst_3073_);
lean_dec_ref(v_toSemiring_3066_);
v___x_3074_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2));
v___x_3075_ = lean_box(0);
if (v_isShared_3070_ == 0)
{
lean_ctor_set_tag(v___x_3069_, 1);
lean_ctor_set(v___x_3069_, 1, v___x_3075_);
lean_ctor_set(v___x_3069_, 0, v_u_3072_);
v___x_3077_ = v___x_3069_;
goto v_reusejp_3076_;
}
else
{
lean_object* v_reuseFailAlloc_3082_; 
v_reuseFailAlloc_3082_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3082_, 0, v_u_3072_);
lean_ctor_set(v_reuseFailAlloc_3082_, 1, v___x_3075_);
v___x_3077_ = v_reuseFailAlloc_3082_;
goto v_reusejp_3076_;
}
v_reusejp_3076_:
{
lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; 
v___x_3078_ = l_Lean_mkConst(v___x_3074_, v___x_3077_);
v___x_3079_ = l_Lean_mkAppB(v___x_3078_, v_type_3071_, v_semiringInst_3073_);
v___x_3080_ = lean_apply_1(v_canonExpr_3067_, v___x_3079_);
v___x_3081_ = lean_apply_4(v_toBind_3060_, lean_box(0), lean_box(0), v___x_3080_, v___f_3061_);
return v___x_3081_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg(lean_object* v_inst_3085_, lean_object* v_inst_3086_, lean_object* v_inst_3087_){
_start:
{
lean_object* v_toApplicative_3088_; lean_object* v_toBind_3089_; lean_object* v_getCommSemiring_3090_; lean_object* v_modifyCommSemiring_3091_; lean_object* v_toPure_3092_; lean_object* v___f_3093_; lean_object* v___f_3094_; lean_object* v___x_3095_; 
v_toApplicative_3088_ = lean_ctor_get(v_inst_3085_, 0);
lean_inc_ref(v_toApplicative_3088_);
v_toBind_3089_ = lean_ctor_get(v_inst_3085_, 1);
lean_inc_n(v_toBind_3089_, 3);
lean_dec_ref(v_inst_3085_);
v_getCommSemiring_3090_ = lean_ctor_get(v_inst_3087_, 0);
lean_inc(v_getCommSemiring_3090_);
v_modifyCommSemiring_3091_ = lean_ctor_get(v_inst_3087_, 1);
lean_inc(v_modifyCommSemiring_3091_);
lean_dec_ref(v_inst_3087_);
v_toPure_3092_ = lean_ctor_get(v_toApplicative_3088_, 1);
lean_inc_n(v_toPure_3092_, 2);
lean_dec_ref(v_toApplicative_3088_);
v___f_3093_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3093_, 0, v_toPure_3092_);
lean_closure_set(v___f_3093_, 1, v_modifyCommSemiring_3091_);
lean_closure_set(v___f_3093_, 2, v_toBind_3089_);
v___f_3094_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_3094_, 0, v_toPure_3092_);
lean_closure_set(v___f_3094_, 1, v_inst_3086_);
lean_closure_set(v___f_3094_, 2, v_toBind_3089_);
lean_closure_set(v___f_3094_, 3, v___f_3093_);
v___x_3095_ = lean_apply_4(v_toBind_3089_, lean_box(0), lean_box(0), v_getCommSemiring_3090_, v___f_3094_);
return v___x_3095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn(lean_object* v_m_3096_, lean_object* v_inst_3097_, lean_object* v_inst_3098_, lean_object* v_inst_3099_){
_start:
{
lean_object* v___x_3100_; 
v___x_3100_ = l_Lean_Meta_Sym_Arith_getToQFn___redArg(v_inst_3097_, v_inst_3098_, v_inst_3099_);
return v___x_3100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__0(lean_object* v_addRightCancelInst_x3f_3101_, lean_object* v_s_3102_){
_start:
{
lean_object* v_toSemiring_3103_; lean_object* v_ringId_3104_; lean_object* v_commSemiringInst_3105_; lean_object* v_toQFn_x3f_3106_; lean_object* v___x_3108_; uint8_t v_isShared_3109_; uint8_t v_isSharedCheck_3114_; 
v_toSemiring_3103_ = lean_ctor_get(v_s_3102_, 0);
v_ringId_3104_ = lean_ctor_get(v_s_3102_, 1);
v_commSemiringInst_3105_ = lean_ctor_get(v_s_3102_, 2);
v_toQFn_x3f_3106_ = lean_ctor_get(v_s_3102_, 4);
v_isSharedCheck_3114_ = !lean_is_exclusive(v_s_3102_);
if (v_isSharedCheck_3114_ == 0)
{
lean_object* v_unused_3115_; 
v_unused_3115_ = lean_ctor_get(v_s_3102_, 3);
lean_dec(v_unused_3115_);
v___x_3108_ = v_s_3102_;
v_isShared_3109_ = v_isSharedCheck_3114_;
goto v_resetjp_3107_;
}
else
{
lean_inc(v_toQFn_x3f_3106_);
lean_inc(v_commSemiringInst_3105_);
lean_inc(v_ringId_3104_);
lean_inc(v_toSemiring_3103_);
lean_dec(v_s_3102_);
v___x_3108_ = lean_box(0);
v_isShared_3109_ = v_isSharedCheck_3114_;
goto v_resetjp_3107_;
}
v_resetjp_3107_:
{
lean_object* v___x_3110_; lean_object* v___x_3112_; 
v___x_3110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3110_, 0, v_addRightCancelInst_x3f_3101_);
if (v_isShared_3109_ == 0)
{
lean_ctor_set(v___x_3108_, 3, v___x_3110_);
v___x_3112_ = v___x_3108_;
goto v_reusejp_3111_;
}
else
{
lean_object* v_reuseFailAlloc_3113_; 
v_reuseFailAlloc_3113_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3113_, 0, v_toSemiring_3103_);
lean_ctor_set(v_reuseFailAlloc_3113_, 1, v_ringId_3104_);
lean_ctor_set(v_reuseFailAlloc_3113_, 2, v_commSemiringInst_3105_);
lean_ctor_set(v_reuseFailAlloc_3113_, 3, v___x_3110_);
lean_ctor_set(v_reuseFailAlloc_3113_, 4, v_toQFn_x3f_3106_);
v___x_3112_ = v_reuseFailAlloc_3113_;
goto v_reusejp_3111_;
}
v_reusejp_3111_:
{
return v___x_3112_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__1(lean_object* v_toPure_3116_, lean_object* v_addRightCancelInst_x3f_3117_, lean_object* v_____r_3118_){
_start:
{
lean_object* v___x_3119_; 
v___x_3119_ = lean_apply_2(v_toPure_3116_, lean_box(0), v_addRightCancelInst_x3f_3117_);
return v___x_3119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__2(lean_object* v_toPure_3120_, lean_object* v_modifyCommSemiring_3121_, lean_object* v_toBind_3122_, lean_object* v_addRightCancelInst_x3f_3123_){
_start:
{
lean_object* v___f_3124_; lean_object* v___f_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; 
lean_inc(v_addRightCancelInst_x3f_3123_);
v___f_3124_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3124_, 0, v_addRightCancelInst_x3f_3123_);
v___f_3125_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3125_, 0, v_toPure_3120_);
lean_closure_set(v___f_3125_, 1, v_addRightCancelInst_x3f_3123_);
v___x_3126_ = lean_apply_1(v_modifyCommSemiring_3121_, v___f_3124_);
v___x_3127_ = lean_apply_4(v_toBind_3122_, lean_box(0), lean_box(0), v___x_3126_, v___f_3125_);
return v___x_3127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__3(lean_object* v___f_3128_, lean_object* v_addRightCancelInst_x3f_3129_){
_start:
{
lean_object* v___x_3130_; 
v___x_3130_ = lean_apply_1(v___f_3128_, v_addRightCancelInst_x3f_3129_);
return v___x_3130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5(lean_object* v___x_3136_, lean_object* v_type_3137_, lean_object* v_synthInstance_x3f_3138_, lean_object* v_toBind_3139_, lean_object* v___f_3140_, lean_object* v_toPure_3141_, lean_object* v___f_3142_, lean_object* v_____x_3143_){
_start:
{
if (lean_obj_tag(v_____x_3143_) == 1)
{
lean_object* v_val_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3149_; 
lean_dec(v___f_3142_);
lean_dec(v_toPure_3141_);
v_val_3144_ = lean_ctor_get(v_____x_3143_, 0);
lean_inc(v_val_3144_);
lean_dec_ref_known(v_____x_3143_, 1);
v___x_3145_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1));
v___x_3146_ = l_Lean_mkConst(v___x_3145_, v___x_3136_);
v___x_3147_ = l_Lean_mkAppB(v___x_3146_, v_type_3137_, v_val_3144_);
v___x_3148_ = lean_apply_1(v_synthInstance_x3f_3138_, v___x_3147_);
v___x_3149_ = lean_apply_4(v_toBind_3139_, lean_box(0), lean_box(0), v___x_3148_, v___f_3140_);
return v___x_3149_;
}
else
{
lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; 
lean_dec(v_____x_3143_);
lean_dec(v___f_3140_);
lean_dec(v_synthInstance_x3f_3138_);
lean_dec_ref(v_type_3137_);
lean_dec(v___x_3136_);
v___x_3150_ = lean_box(0);
v___x_3151_ = lean_apply_2(v_toPure_3141_, lean_box(0), v___x_3150_);
v___x_3152_ = lean_apply_4(v_toBind_3139_, lean_box(0), lean_box(0), v___x_3151_, v___f_3142_);
return v___x_3152_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4(lean_object* v_toPure_3156_, lean_object* v_inst_3157_, lean_object* v_toBind_3158_, lean_object* v___f_3159_, lean_object* v___f_3160_, lean_object* v_s_3161_){
_start:
{
lean_object* v_addRightCancelInst_x3f_3162_; 
v_addRightCancelInst_x3f_3162_ = lean_ctor_get(v_s_3161_, 3);
if (lean_obj_tag(v_addRightCancelInst_x3f_3162_) == 1)
{
lean_object* v_val_3163_; lean_object* v___x_3164_; 
lean_inc_ref(v_addRightCancelInst_x3f_3162_);
lean_dec_ref(v_s_3161_);
lean_dec(v___f_3160_);
lean_dec(v___f_3159_);
lean_dec(v_toBind_3158_);
lean_dec_ref(v_inst_3157_);
v_val_3163_ = lean_ctor_get(v_addRightCancelInst_x3f_3162_, 0);
lean_inc(v_val_3163_);
lean_dec_ref_known(v_addRightCancelInst_x3f_3162_, 1);
v___x_3164_ = lean_apply_2(v_toPure_3156_, lean_box(0), v_val_3163_);
return v___x_3164_;
}
else
{
lean_object* v_toSemiring_3165_; lean_object* v_synthInstance_x3f_3166_; lean_object* v___x_3168_; uint8_t v_isShared_3169_; uint8_t v_isSharedCheck_3182_; 
v_toSemiring_3165_ = lean_ctor_get(v_s_3161_, 0);
lean_inc_ref(v_toSemiring_3165_);
lean_dec_ref(v_s_3161_);
v_synthInstance_x3f_3166_ = lean_ctor_get(v_inst_3157_, 1);
v_isSharedCheck_3182_ = !lean_is_exclusive(v_inst_3157_);
if (v_isSharedCheck_3182_ == 0)
{
lean_object* v_unused_3183_; 
v_unused_3183_ = lean_ctor_get(v_inst_3157_, 0);
lean_dec(v_unused_3183_);
v___x_3168_ = v_inst_3157_;
v_isShared_3169_ = v_isSharedCheck_3182_;
goto v_resetjp_3167_;
}
else
{
lean_inc(v_synthInstance_x3f_3166_);
lean_dec(v_inst_3157_);
v___x_3168_ = lean_box(0);
v_isShared_3169_ = v_isSharedCheck_3182_;
goto v_resetjp_3167_;
}
v_resetjp_3167_:
{
lean_object* v_type_3170_; lean_object* v_u_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3175_; 
v_type_3170_ = lean_ctor_get(v_toSemiring_3165_, 1);
lean_inc_ref(v_type_3170_);
v_u_3171_ = lean_ctor_get(v_toSemiring_3165_, 2);
lean_inc(v_u_3171_);
lean_dec_ref(v_toSemiring_3165_);
v___x_3172_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__1));
v___x_3173_ = lean_box(0);
if (v_isShared_3169_ == 0)
{
lean_ctor_set_tag(v___x_3168_, 1);
lean_ctor_set(v___x_3168_, 1, v___x_3173_);
lean_ctor_set(v___x_3168_, 0, v_u_3171_);
v___x_3175_ = v___x_3168_;
goto v_reusejp_3174_;
}
else
{
lean_object* v_reuseFailAlloc_3181_; 
v_reuseFailAlloc_3181_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3181_, 0, v_u_3171_);
lean_ctor_set(v_reuseFailAlloc_3181_, 1, v___x_3173_);
v___x_3175_ = v_reuseFailAlloc_3181_;
goto v_reusejp_3174_;
}
v_reusejp_3174_:
{
lean_object* v___f_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; 
lean_inc(v_toBind_3158_);
lean_inc(v_synthInstance_x3f_3166_);
lean_inc_ref(v_type_3170_);
lean_inc_ref(v___x_3175_);
v___f_3176_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5), 8, 7);
lean_closure_set(v___f_3176_, 0, v___x_3175_);
lean_closure_set(v___f_3176_, 1, v_type_3170_);
lean_closure_set(v___f_3176_, 2, v_synthInstance_x3f_3166_);
lean_closure_set(v___f_3176_, 3, v_toBind_3158_);
lean_closure_set(v___f_3176_, 4, v___f_3159_);
lean_closure_set(v___f_3176_, 5, v_toPure_3156_);
lean_closure_set(v___f_3176_, 6, v___f_3160_);
v___x_3177_ = l_Lean_mkConst(v___x_3172_, v___x_3175_);
v___x_3178_ = l_Lean_Expr_app___override(v___x_3177_, v_type_3170_);
v___x_3179_ = lean_apply_1(v_synthInstance_x3f_3166_, v___x_3178_);
v___x_3180_ = lean_apply_4(v_toBind_3158_, lean_box(0), lean_box(0), v___x_3179_, v___f_3176_);
return v___x_3180_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg(lean_object* v_inst_3184_, lean_object* v_inst_3185_, lean_object* v_inst_3186_){
_start:
{
lean_object* v_toApplicative_3187_; lean_object* v_toBind_3188_; lean_object* v_getCommSemiring_3189_; lean_object* v_modifyCommSemiring_3190_; lean_object* v_toPure_3191_; lean_object* v___f_3192_; lean_object* v___f_3193_; lean_object* v___f_3194_; lean_object* v___x_3195_; 
v_toApplicative_3187_ = lean_ctor_get(v_inst_3184_, 0);
lean_inc_ref(v_toApplicative_3187_);
v_toBind_3188_ = lean_ctor_get(v_inst_3184_, 1);
lean_inc_n(v_toBind_3188_, 3);
lean_dec_ref(v_inst_3184_);
v_getCommSemiring_3189_ = lean_ctor_get(v_inst_3186_, 0);
lean_inc(v_getCommSemiring_3189_);
v_modifyCommSemiring_3190_ = lean_ctor_get(v_inst_3186_, 1);
lean_inc(v_modifyCommSemiring_3190_);
lean_dec_ref(v_inst_3186_);
v_toPure_3191_ = lean_ctor_get(v_toApplicative_3187_, 1);
lean_inc_n(v_toPure_3191_, 2);
lean_dec_ref(v_toApplicative_3187_);
v___f_3192_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3192_, 0, v_toPure_3191_);
lean_closure_set(v___f_3192_, 1, v_modifyCommSemiring_3190_);
lean_closure_set(v___f_3192_, 2, v_toBind_3188_);
v___f_3193_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3193_, 0, v___f_3192_);
lean_inc_ref(v___f_3193_);
v___f_3194_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4), 6, 5);
lean_closure_set(v___f_3194_, 0, v_toPure_3191_);
lean_closure_set(v___f_3194_, 1, v_inst_3185_);
lean_closure_set(v___f_3194_, 2, v_toBind_3188_);
lean_closure_set(v___f_3194_, 3, v___f_3193_);
lean_closure_set(v___f_3194_, 4, v___f_3193_);
v___x_3195_ = lean_apply_4(v_toBind_3188_, lean_box(0), lean_box(0), v_getCommSemiring_3189_, v___f_3194_);
return v___x_3195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f(lean_object* v_m_3196_, lean_object* v_inst_3197_, lean_object* v_inst_3198_, lean_object* v_inst_3199_){
_start:
{
lean_object* v___x_3200_; 
v___x_3200_ = l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg(v_inst_3197_, v_inst_3198_, v_inst_3199_);
return v___x_3200_;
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
