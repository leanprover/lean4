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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_(lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_(lean_object* v___x_11_){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; uint8_t v_tag_15_; 
v___x_13_ = lean_st_mk_ref(v___x_11_);
v___x_14_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_14_, 0, v___x_13_);
v_tag_15_ = 0;
struct lean_results_1 _res = {v___x_14_, v_tag_15_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2____boxed(lean_object* v___x_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_(v___x_16_);
v_res_18_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_18_, 0, _res.v0);
}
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; 
v___f_33_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__0_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_);
v___x_34_ = lean_box(0);
v___x_35_ = lean_box(2);
v___x_36_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__6_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_));
v___x_37_ = 0;
return l_Lean_registerEnvExtension___redArg(v___f_33_, v___x_34_, v___x_35_, v___x_36_, v___x_37_, v___x_37_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2____boxed(lean_object* v_a_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_();
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
return v_res_41_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___lam__0(lean_object* v_env_42_, uint8_t v___x_43_, lean_object* v_e_44_){
_start:
{
if (lean_ptr_tag(v_e_44_) == 4)
{
lean_object* v_declName_45_; uint8_t v___x_46_; 
v_declName_45_ = lean_ctor_get(v_e_44_, 0);
v___x_46_ = l_Lean_Environment_isImportedConst(v_env_42_, v_declName_45_);
if (v___x_46_ == 0)
{
uint8_t v___x_47_; 
v___x_47_ = 1;
return v___x_47_;
}
else
{
return v___x_43_;
}
}
else
{
return v___x_43_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___lam__0___boxed(lean_object* v_env_48_, lean_object* v___x_49_, lean_object* v_e_50_){
_start:
{
uint8_t v___x_182__boxed_51_; uint8_t v_res_52_; lean_object* v_r_53_; 
v___x_182__boxed_51_ = lean_unbox(v___x_49_);
v_res_52_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___lam__0(v_env_48_, v___x_182__boxed_51_, v_e_50_);
lean_dec_ref(v_e_50_);
lean_dec_ref(v_env_48_);
v_r_53_ = lean_box(v_res_52_);
return v_r_53_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(lean_object* v_env_54_, lean_object* v_e_55_){
_start:
{
uint8_t v___x_56_; 
v___x_56_ = l_Lean_Expr_hasFVar(v_e_55_);
if (v___x_56_ == 0)
{
uint8_t v___x_57_; 
v___x_57_ = l_Lean_Expr_hasMVar(v_e_55_);
if (v___x_57_ == 0)
{
uint8_t v___x_58_; 
v___x_58_ = l_Lean_Expr_hasLevelParam(v_e_55_);
if (v___x_58_ == 0)
{
lean_object* v___x_59_; lean_object* v___f_60_; lean_object* v___x_61_; 
v___x_59_ = lean_box(v___x_58_);
v___f_60_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___lam__0___boxed), 3, 2);
lean_closure_set(v___f_60_, 0, v_env_54_);
lean_closure_set(v___f_60_, 1, v___x_59_);
v___x_61_ = lean_find_expr(v___f_60_, v_e_55_);
lean_dec_ref(v___f_60_);
if (!lean_is_scalar(v___x_61_))
{
lean_dec_ref_known(v___x_61_, 1);
return v___x_58_;
}
else
{
uint8_t v___x_62_; 
v___x_62_ = 1;
return v___x_62_;
}
}
else
{
lean_dec_ref(v_env_54_);
return v___x_57_;
}
}
else
{
lean_dec_ref(v_env_54_);
return v___x_56_;
}
}
else
{
uint8_t v___x_63_; 
lean_dec_ref(v_env_54_);
v___x_63_ = 0;
return v___x_63_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported___boxed(lean_object* v_env_64_, lean_object* v_e_65_){
_start:
{
uint8_t v_res_66_; lean_object* v_r_67_; 
v_res_66_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(v_env_64_, v_e_65_);
lean_dec_ref(v_e_65_);
v_r_67_ = lean_box(v_res_66_);
return v_r_67_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(lean_object* v_keys_68_, lean_object* v_k_69_, uint8_t v_miss_70_, size_t v_i_71_){
_start:
{
size_t v___x_76_; uint8_t v___x_77_; 
v___x_76_ = lean_array_size(v_keys_68_);
v___x_77_ = lean_usize_dec_lt(v_i_71_, v___x_76_);
if (v___x_77_ == 0)
{
return v_miss_70_;
}
else
{
lean_object* v_fst_78_; lean_object* v_snd_79_; lean_object* v_key_80_; lean_object* v_fst_81_; lean_object* v_snd_82_; uint8_t v___x_83_; 
v_fst_78_ = lean_ctor_get(v_k_69_, 0);
v_snd_79_ = lean_ctor_get(v_k_69_, 1);
v_key_80_ = lean_array_uget_borrowed(v_keys_68_, v_i_71_);
v_fst_81_ = lean_ctor_get(v_key_80_, 0);
v_snd_82_ = lean_ctor_get(v_key_80_, 1);
v___x_83_ = lean_expr_eqv(v_fst_78_, v_fst_81_);
if (v___x_83_ == 0)
{
goto v___jp_72_;
}
else
{
uint8_t v___x_84_; 
v___x_84_ = lean_expr_eqv(v_snd_79_, v_snd_82_);
if (v___x_84_ == 0)
{
goto v___jp_72_;
}
else
{
return v___x_84_;
}
}
}
v___jp_72_:
{
size_t v___x_73_; size_t v___x_74_; 
v___x_73_ = ((size_t)1ULL);
v___x_74_ = lean_usize_add(v_i_71_, v___x_73_);
v_i_71_ = v___x_74_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_keys_85_, lean_object* v_k_86_, lean_object* v_miss_87_, lean_object* v_i_88_){
_start:
{
uint8_t v_miss_boxed_89_; size_t v_i_boxed_90_; uint8_t v_res_91_; lean_object* v_r_92_; 
v_miss_boxed_89_ = lean_unbox(v_miss_87_);
v_i_boxed_90_ = lean_unbox_usize(v_i_88_);
lean_dec(v_i_88_);
v_res_91_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(v_keys_85_, v_k_86_, v_miss_boxed_89_, v_i_boxed_90_);
lean_dec_ref(v_k_86_);
lean_dec_ref(v_keys_85_);
v_r_92_ = lean_box(v_res_91_);
return v_r_92_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(lean_object* v_x_93_, size_t v_x_94_, lean_object* v_x_95_){
_start:
{
if (lean_ptr_tag(v_x_93_) == 0)
{
lean_object* v_es_96_; lean_object* v___x_97_; size_t v___x_98_; size_t v___x_99_; lean_object* v_j_100_; lean_object* v___x_101_; 
v_es_96_ = lean_ctor_get(v_x_93_, 0);
v___x_97_ = lean_box(2);
v___x_98_ = ((size_t)31ULL);
v___x_99_ = lean_usize_land(v_x_94_, v___x_98_);
v_j_100_ = lean_usize_to_nat(v___x_99_);
v___x_101_ = lean_array_get_borrowed(v___x_97_, v_es_96_, v_j_100_);
lean_dec(v_j_100_);
switch(lean_obj_tag(v___x_101_))
{
case 0:
{
lean_object* v_key_102_; lean_object* v_fst_103_; lean_object* v_snd_104_; lean_object* v_fst_105_; lean_object* v_snd_106_; uint8_t v___x_107_; 
v_key_102_ = lean_ctor_get(v___x_101_, 0);
v_fst_103_ = lean_ctor_get(v_x_95_, 0);
v_snd_104_ = lean_ctor_get(v_x_95_, 1);
v_fst_105_ = lean_ctor_get(v_key_102_, 0);
v_snd_106_ = lean_ctor_get(v_key_102_, 1);
v___x_107_ = lean_expr_eqv(v_fst_103_, v_fst_105_);
if (v___x_107_ == 0)
{
return v___x_107_;
}
else
{
uint8_t v___x_108_; 
v___x_108_ = lean_expr_eqv(v_snd_104_, v_snd_106_);
return v___x_108_;
}
}
case 1:
{
lean_object* v_node_109_; size_t v___x_110_; size_t v___x_111_; 
v_node_109_ = lean_ctor_get(v___x_101_, 0);
v___x_110_ = ((size_t)5ULL);
v___x_111_ = lean_usize_shift_right(v_x_94_, v___x_110_);
v_x_93_ = v_node_109_;
v_x_94_ = v___x_111_;
goto _start;
}
case 2:
{
uint8_t v___x_113_; 
v___x_113_ = 0;
return v___x_113_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_114_; uint8_t v___x_115_; size_t v_i_116_; uint8_t v___x_117_; 
v_ks_114_ = lean_ctor_get(v_x_93_, 0);
v___x_115_ = 0;
v_i_116_ = ((size_t)0ULL);
v___x_117_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(v_ks_114_, v_x_95_, v___x_115_, v_i_116_);
return v___x_117_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg___boxed(lean_object* v_x_118_, lean_object* v_x_119_, lean_object* v_x_120_){
_start:
{
size_t v_x_3086__boxed_121_; uint8_t v_res_122_; lean_object* v_r_123_; 
v_x_3086__boxed_121_ = lean_unbox_usize(v_x_119_);
lean_dec(v_x_119_);
v_res_122_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_118_, v_x_3086__boxed_121_, v_x_120_);
lean_dec_ref(v_x_120_);
lean_dec_ref(v_x_118_);
v_r_123_ = lean_box(v_res_122_);
return v_r_123_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(lean_object* v_x_124_, lean_object* v_x_125_){
_start:
{
lean_object* v_fst_126_; lean_object* v_snd_127_; uint64_t v___x_128_; uint64_t v___x_129_; uint64_t v___x_130_; size_t v___x_131_; uint8_t v___x_132_; 
v_fst_126_ = lean_ctor_get(v_x_125_, 0);
v_snd_127_ = lean_ctor_get(v_x_125_, 1);
v___x_128_ = l_Lean_Expr_hash(v_fst_126_);
v___x_129_ = l_Lean_Expr_hash(v_snd_127_);
v___x_130_ = lean_uint64_mix_hash(v___x_128_, v___x_129_);
v___x_131_ = lean_uint64_to_usize(v___x_130_);
v___x_132_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_124_, v___x_131_, v_x_125_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg___boxed(lean_object* v_x_133_, lean_object* v_x_134_){
_start:
{
uint8_t v_res_135_; lean_object* v_r_136_; 
v_res_135_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v_x_133_, v_x_134_);
lean_dec_ref(v_x_134_);
lean_dec_ref(v_x_133_);
v_r_136_ = lean_box(v_res_135_);
return v_r_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(lean_object* v_msgData_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
lean_object* v___x_143_; lean_object* v_env_144_; uint8_t v___x_145_; lean_object* v_env_146_; lean_object* v___x_147_; lean_object* v_toCold_148_; lean_object* v_mctx_149_; lean_object* v_lctx_150_; lean_object* v_options_151_; lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v_tag_154_; 
v___x_143_ = lean_st_ref_get(v___y_141_);
v_env_144_ = lean_ctor_get(v___x_143_, 0);
lean_inc_ref(v_env_144_);
lean_dec(v___x_143_);
v___x_145_ = 0;
v_env_146_ = l_Lean_Environment_setRecordingDeps(v_env_144_, v___x_145_);
v___x_147_ = lean_st_ref_get(v___y_139_);
v_toCold_148_ = lean_ctor_get(v___y_140_, 0);
v_mctx_149_ = lean_ctor_get(v___x_147_, 0);
lean_inc_ref(v_mctx_149_);
lean_dec(v___x_147_);
v_lctx_150_ = lean_ctor_get(v___y_138_, 2);
v_options_151_ = lean_ctor_get(v_toCold_148_, 2);
lean_inc_ref(v_options_151_);
lean_inc_ref(v_lctx_150_);
v___x_152_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_152_, 0, v_env_146_);
lean_ctor_set(v___x_152_, 1, v_mctx_149_);
lean_ctor_set(v___x_152_, 2, v_lctx_150_);
lean_ctor_set(v___x_152_, 3, v_options_151_);
v___x_153_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_153_, 0, v___x_152_);
lean_ctor_set(v___x_153_, 1, v_msgData_137_);
v_tag_154_ = 0;
struct lean_results_1 _res = {v___x_153_, v_tag_154_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2___boxed(lean_object* v_msgData_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_){
_start:
{
lean_object* v_res_161_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(v_msgData_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_);
v_res_161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_161_, 0, _res.v0);
}
lean_dec(v___y_159_);
lean_dec_ref(v___y_158_);
lean_dec(v___y_157_);
lean_dec_ref(v___y_156_);
return v_res_161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(lean_object* v_msg_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
lean_object* v_ref_168_; lean_object* v___y_169_; uint8_t v___y_170_; lean_object* v___x_171_; uint8_t v_tag_172_; 
v_ref_168_ = lean_ctor_get(v___y_165_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1_spec__2(v_msg_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
v___y_169_ = _res.v0;
v___y_170_ = _res.v1;
}
lean_inc(v_ref_168_);
v___x_171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_171_, 0, v_ref_168_);
lean_ctor_set(v___x_171_, 1, v___y_169_);
v_tag_172_ = 1;
struct lean_results_1 _res = {v___x_171_, v_tag_172_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg___boxed(lean_object* v_msg_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v_msg_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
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
case 2:
{
lean_object* v___x_279_; 
v___x_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_279_, 0, v_x_227_);
lean_ctor_set(v___x_279_, 1, v_x_228_);
v___y_243_ = v___x_279_;
goto v___jp_242_;
}
default: LEAN_UNREACHABLE();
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
size_t v_x_3306__boxed_338_; size_t v_x_3307__boxed_339_; lean_object* v_res_340_; 
v_x_3306__boxed_338_ = lean_unbox_usize(v_x_334_);
lean_dec(v_x_334_);
v_x_3307__boxed_339_ = lean_unbox_usize(v_x_335_);
lean_dec(v_x_335_);
v_res_340_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_333_, v_x_3306__boxed_338_, v_x_3307__boxed_339_, v_x_336_, v_x_337_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object* v_declName_364_, lean_object* v_inst_365_, lean_object* v_inst_x27_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
lean_object* v___y_376_; uint8_t v___y_377_; lean_object* v___y_386_; lean_object* v___y_387_; uint8_t v___y_388_; lean_object* v___y_389_; lean_object* v___y_390_; lean_object* v___y_391_; lean_object* v___y_392_; lean_object* v___y_413_; uint8_t v___y_414_; lean_object* v___y_415_; lean_object* v___y_416_; lean_object* v___y_417_; lean_object* v___y_418_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v_env_440_; uint8_t v___y_442_; uint8_t v___x_454_; 
v___x_438_ = lean_box(0);
v___x_439_ = lean_st_ref_get(v_a_370_);
v_env_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc_ref_n(v_env_440_, 2);
lean_dec(v___x_439_);
v___x_454_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(v_env_440_, v_inst_365_);
if (v___x_454_ == 0)
{
v___y_442_ = v___x_454_;
goto v___jp_441_;
}
else
{
uint8_t v___x_455_; 
lean_inc_ref(v_env_440_);
v___x_455_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_isClosedImported(v_env_440_, v_inst_x27_366_);
v___y_442_ = v___x_455_;
goto v___jp_441_;
}
v___jp_372_:
{
lean_object* v___x_373_; uint8_t v_tag_374_; 
v___x_373_ = lean_box(0);
v_tag_374_ = 0;
struct lean_results_1 _res = {v___x_373_, v_tag_374_};
return _res;
}
v___jp_375_:
{
if (v___y_377_ == 1)
{
if (lean_obj_tag(v___y_376_) == 1)
{
lean_object* v_val_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; uint8_t v_tag_384_; 
v_val_378_ = lean_ctor_get(v___y_376_, 0);
lean_inc(v_val_378_);
lean_dec_ref_known(v___y_376_, 1);
v___x_379_ = lean_st_ref_take(v_val_378_);
v___x_380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_380_, 0, v_inst_365_);
lean_ctor_set(v___x_380_, 1, v_inst_x27_366_);
v___x_381_ = lean_box(0);
v___x_382_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(v___x_379_, v___x_380_, v___x_381_);
v___x_383_ = lean_st_ref_put(v_val_378_, v___x_382_);
lean_dec(v_val_378_);
v_tag_384_ = 0;
struct lean_results_1 _res = {v___x_383_, v_tag_384_};
return _res;
}
else
{
lean_dec(v___y_376_);
lean_dec_ref(v_inst_x27_366_);
lean_dec_ref(v_inst_365_);
goto v___jp_372_;
}
}
else
{
lean_dec(v___y_376_);
lean_dec_ref(v_inst_x27_366_);
lean_dec_ref(v_inst_365_);
goto v___jp_372_;
}
}
v___jp_385_:
{
if (lean_ptr_tag(v___y_392_) == 0)
{
lean_object* v_a_393_; uint8_t v___x_394_; 
v_a_393_ = lean_ctor_get(v___y_392_, 0);
lean_inc(v_a_393_);
lean_dec_ref_known(v___y_392_, 1);
v___x_394_ = lean_unbox(v_a_393_);
lean_dec(v_a_393_);
if (v___x_394_ == 0)
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
lean_dec(v___y_386_);
v___x_395_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__1);
v___x_396_ = l_Lean_MessageData_ofName(v_declName_364_);
v___x_397_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_397_, 0, v___x_395_);
lean_ctor_set(v___x_397_, 1, v___x_396_);
v___x_398_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__3);
v___x_399_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_399_, 0, v___x_397_);
lean_ctor_set(v___x_399_, 1, v___x_398_);
v___x_400_ = l_Lean_indentExpr(v_inst_365_);
v___x_401_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_401_, 0, v___x_399_);
lean_ctor_set(v___x_401_, 1, v___x_400_);
v___x_402_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__5);
v___x_403_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_403_, 0, v___x_401_);
lean_ctor_set(v___x_403_, 1, v___x_402_);
v___x_404_ = l_Lean_indentExpr(v_inst_x27_366_);
v___x_405_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_405_, 0, v___x_403_);
lean_ctor_set(v___x_405_, 1, v___x_404_);
v___x_406_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___closed__7);
v___x_407_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_405_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v___x_407_, v___y_387_, v___y_389_, v___y_391_, v___y_390_);
}
else
{
lean_dec(v_declName_364_);
v___y_376_ = v___y_386_;
v___y_377_ = v___y_388_;
goto v___jp_375_;
}
}
else
{
lean_object* v_a_410_; uint8_t v_tag_411_; 
lean_dec(v___y_386_);
lean_dec_ref(v_inst_x27_366_);
lean_dec_ref(v_inst_365_);
lean_dec(v_declName_364_);
v_a_410_ = lean_ctor_get(v___y_392_, 0);
lean_inc(v_a_410_);
lean_dec_ref_known(v___y_392_, 1);
v_tag_411_ = 1;
struct lean_results_1 _res = {v_a_410_, v_tag_411_};
return _res;
}
}
v___jp_412_:
{
lean_object* v___x_419_; uint8_t v_transparency_420_; uint8_t v___x_421_; uint8_t v___x_422_; 
v___x_419_ = l_Lean_Meta_Context_config(v___y_415_);
v_transparency_420_ = lean_ctor_get_uint8(v___x_419_, 9);
lean_dec_ref(v___x_419_);
v___x_421_ = 3;
v___x_422_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_420_, v___x_421_);
if (v___x_422_ == 0)
{
lean_object* v_keyedConfig_423_; uint8_t v_trackZetaDelta_424_; lean_object* v_zetaDeltaSet_425_; lean_object* v_lctx_426_; lean_object* v_localInstances_427_; lean_object* v_defEqCtx_x3f_428_; lean_object* v_synthPendingDepth_429_; lean_object* v_customCanUnfoldPredicate_x3f_430_; uint8_t v_univApprox_431_; uint8_t v_inTypeClassResolution_432_; uint8_t v_cacheInferType_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v_keyedConfig_423_ = lean_ctor_get(v___y_415_, 0);
v_trackZetaDelta_424_ = lean_ctor_get_uint8(v___y_415_, sizeof(void*)*7);
v_zetaDeltaSet_425_ = lean_ctor_get(v___y_415_, 1);
v_lctx_426_ = lean_ctor_get(v___y_415_, 2);
v_localInstances_427_ = lean_ctor_get(v___y_415_, 3);
v_defEqCtx_x3f_428_ = lean_ctor_get(v___y_415_, 4);
v_synthPendingDepth_429_ = lean_ctor_get(v___y_415_, 5);
v_customCanUnfoldPredicate_x3f_430_ = lean_ctor_get(v___y_415_, 6);
v_univApprox_431_ = lean_ctor_get_uint8(v___y_415_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_432_ = lean_ctor_get_uint8(v___y_415_, sizeof(void*)*7 + 2);
v_cacheInferType_433_ = lean_ctor_get_uint8(v___y_415_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_423_);
v___x_434_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_421_, v_keyedConfig_423_);
lean_inc(v_customCanUnfoldPredicate_x3f_430_);
lean_inc(v_synthPendingDepth_429_);
lean_inc(v_defEqCtx_x3f_428_);
lean_inc_ref(v_localInstances_427_);
lean_inc_ref(v_lctx_426_);
lean_inc(v_zetaDeltaSet_425_);
v___x_435_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_435_, 0, v___x_434_);
lean_ctor_set(v___x_435_, 1, v_zetaDeltaSet_425_);
lean_ctor_set(v___x_435_, 2, v_lctx_426_);
lean_ctor_set(v___x_435_, 3, v_localInstances_427_);
lean_ctor_set(v___x_435_, 4, v_defEqCtx_x3f_428_);
lean_ctor_set(v___x_435_, 5, v_synthPendingDepth_429_);
lean_ctor_set(v___x_435_, 6, v_customCanUnfoldPredicate_x3f_430_);
lean_ctor_set_uint8(v___x_435_, sizeof(void*)*7, v_trackZetaDelta_424_);
lean_ctor_set_uint8(v___x_435_, sizeof(void*)*7 + 1, v_univApprox_431_);
lean_ctor_set_uint8(v___x_435_, sizeof(void*)*7 + 2, v_inTypeClassResolution_432_);
lean_ctor_set_uint8(v___x_435_, sizeof(void*)*7 + 3, v_cacheInferType_433_);
lean_inc_ref(v_inst_x27_366_);
lean_inc_ref(v_inst_365_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_inst_365_, v_inst_x27_366_, v___x_435_, v___y_416_, v___y_417_, v___y_418_);
v___x_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_436_, 0, _res.v0);
}
lean_dec_ref_known(v___x_435_, 7);
v___y_386_ = v___y_413_;
v___y_387_ = v___y_415_;
v___y_388_ = v___y_414_;
v___y_389_ = v___y_416_;
v___y_390_ = v___y_418_;
v___y_391_ = v___y_417_;
v___y_392_ = v___x_436_;
goto v___jp_385_;
}
else
{
lean_object* v___x_437_; 
lean_inc_ref(v_inst_x27_366_);
lean_inc_ref(v_inst_365_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_inst_365_, v_inst_x27_366_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
v___x_437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_437_, 0, _res.v0);
}
v___y_386_ = v___y_413_;
v___y_387_ = v___y_415_;
v___y_388_ = v___y_414_;
v___y_389_ = v___y_416_;
v___y_390_ = v___y_418_;
v___y_391_ = v___y_417_;
v___y_392_ = v___x_437_;
goto v___jp_385_;
}
}
v___jp_441_:
{
lean_object* v___x_443_; lean_object* v_asyncMode_444_; lean_object* v___x_445_; uint8_t v___x_446_; lean_object* v___x_447_; 
v___x_443_ = l_Lean_Meta_Sym_Arith_checkedInstsExt;
v_asyncMode_444_ = lean_ctor_get(v___x_443_, 2);
v___x_445_ = lean_box(0);
v___x_446_ = 0;
v___x_447_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_438_, v___x_443_, v_env_440_, v_asyncMode_444_, v___x_445_, v___x_446_);
lean_dec_ref(v_env_440_);
if (v___y_442_ == 1)
{
if (lean_obj_tag(v___x_447_) == 1)
{
lean_object* v_val_448_; lean_object* v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v_val_448_ = lean_ctor_get(v___x_447_, 0);
v___x_449_ = lean_st_ref_get(v_val_448_);
lean_inc_ref(v_inst_x27_366_);
lean_inc_ref(v_inst_365_);
v___x_450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_450_, 0, v_inst_365_);
lean_ctor_set(v___x_450_, 1, v_inst_x27_366_);
v___x_451_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v___x_449_, v___x_450_);
lean_dec_ref_known(v___x_450_, 2);
lean_dec(v___x_449_);
if (v___x_451_ == 0)
{
v___y_413_ = v___x_447_;
v___y_414_ = v___y_442_;
v___y_415_ = v_a_367_;
v___y_416_ = v_a_368_;
v___y_417_ = v_a_369_;
v___y_418_ = v_a_370_;
goto v___jp_412_;
}
else
{
lean_object* v___x_452_; uint8_t v_tag_453_; 
lean_dec_ref_known(v___x_447_, 1);
lean_dec_ref(v_inst_x27_366_);
lean_dec_ref(v_inst_365_);
lean_dec(v_declName_364_);
v___x_452_ = lean_box(0);
v_tag_453_ = 0;
struct lean_results_1 _res = {v___x_452_, v_tag_453_};
return _res;
}
}
else
{
v___y_413_ = v___x_447_;
v___y_414_ = v___y_442_;
v___y_415_ = v_a_367_;
v___y_416_ = v_a_368_;
v___y_417_ = v_a_369_;
v___y_418_ = v_a_370_;
goto v___jp_412_;
}
}
else
{
v___y_413_ = v___x_447_;
v___y_414_ = v___y_442_;
v___y_415_ = v_a_367_;
v___y_416_ = v_a_368_;
v___y_417_ = v_a_369_;
v___y_418_ = v_a_370_;
goto v___jp_412_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed(lean_object* v_declName_456_, lean_object* v_inst_457_, lean_object* v_inst_x27_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_){
_start:
{
lean_object* v_res_464_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_456_, v_inst_457_, v_inst_x27_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_);
v_res_464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_464_, 0, _res.v0);
}
lean_dec(v_a_462_);
lean_dec_ref(v_a_461_);
lean_dec(v_a_460_);
lean_dec_ref(v_a_459_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0(lean_object* v_00_u03b2_465_, lean_object* v_x_466_, lean_object* v_x_467_, lean_object* v_x_468_){
_start:
{
lean_object* v___x_469_; 
v___x_469_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0___redArg(v_x_466_, v_x_467_, v_x_468_);
return v___x_469_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1(lean_object* v_00_u03b1_470_, lean_object* v_msg_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___redArg(v_msg_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1___boxed(lean_object* v_00_u03b1_479_, lean_object* v_msg_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_){
_start:
{
lean_object* v_res_486_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__1(v_00_u03b1_479_, v_msg_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_);
v_res_486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_486_, 0, _res.v0);
}
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
return v_res_486_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2(lean_object* v_00_u03b2_487_, lean_object* v_x_488_, lean_object* v_x_489_){
_start:
{
uint8_t v___x_490_; 
v___x_490_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___redArg(v_x_488_, v_x_489_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2___boxed(lean_object* v_00_u03b2_491_, lean_object* v_x_492_, lean_object* v_x_493_){
_start:
{
uint8_t v_res_494_; lean_object* v_r_495_; 
v_res_494_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2(v_00_u03b2_491_, v_x_492_, v_x_493_);
lean_dec_ref(v_x_493_);
lean_dec_ref(v_x_492_);
v_r_495_ = lean_box(v_res_494_);
return v_r_495_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0(lean_object* v_00_u03b2_496_, lean_object* v_x_497_, size_t v_x_498_, size_t v_x_499_, lean_object* v_x_500_, lean_object* v_x_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___redArg(v_x_497_, v_x_498_, v_x_499_, v_x_500_, v_x_501_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0___boxed(lean_object* v_00_u03b2_503_, lean_object* v_x_504_, lean_object* v_x_505_, lean_object* v_x_506_, lean_object* v_x_507_, lean_object* v_x_508_){
_start:
{
size_t v_x_3720__boxed_509_; size_t v_x_3721__boxed_510_; lean_object* v_res_511_; 
v_x_3720__boxed_509_ = lean_unbox_usize(v_x_505_);
lean_dec(v_x_505_);
v_x_3721__boxed_510_ = lean_unbox_usize(v_x_506_);
lean_dec(v_x_506_);
v_res_511_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0(v_00_u03b2_503_, v_x_504_, v_x_3720__boxed_509_, v_x_3721__boxed_510_, v_x_507_, v_x_508_);
return v_res_511_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4(lean_object* v_00_u03b2_512_, lean_object* v_x_513_, size_t v_x_514_, lean_object* v_x_515_){
_start:
{
uint8_t v___x_516_; 
v___x_516_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___redArg(v_x_513_, v_x_514_, v_x_515_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4___boxed(lean_object* v_00_u03b2_517_, lean_object* v_x_518_, lean_object* v_x_519_, lean_object* v_x_520_){
_start:
{
size_t v_x_3737__boxed_521_; uint8_t v_res_522_; lean_object* v_r_523_; 
v_x_3737__boxed_521_ = lean_unbox_usize(v_x_519_);
lean_dec(v_x_519_);
v_res_522_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4(v_00_u03b2_517_, v_x_518_, v_x_3737__boxed_521_, v_x_520_);
lean_dec_ref(v_x_520_);
lean_dec_ref(v_x_518_);
v_r_523_ = lean_box(v_res_522_);
return v_r_523_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_524_, lean_object* v_n_525_, lean_object* v_k_526_, lean_object* v_v_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1___redArg(v_n_525_, v_k_526_, v_v_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_529_, size_t v_depth_530_, lean_object* v_keys_531_, lean_object* v_vals_532_, lean_object* v_heq_533_, lean_object* v_i_534_, lean_object* v_entries_535_){
_start:
{
lean_object* v___x_536_; 
v___x_536_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___redArg(v_depth_530_, v_keys_531_, v_vals_532_, v_i_534_, v_entries_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_537_, lean_object* v_depth_538_, lean_object* v_keys_539_, lean_object* v_vals_540_, lean_object* v_heq_541_, lean_object* v_i_542_, lean_object* v_entries_543_){
_start:
{
size_t v_depth_boxed_544_; lean_object* v_res_545_; 
v_depth_boxed_544_ = lean_unbox_usize(v_depth_538_);
lean_dec(v_depth_538_);
v_res_545_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__2(v_00_u03b2_537_, v_depth_boxed_544_, v_keys_539_, v_vals_540_, v_heq_541_, v_i_542_, v_entries_543_);
lean_dec_ref(v_vals_540_);
lean_dec_ref(v_keys_539_);
return v_res_545_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_546_, lean_object* v_keys_547_, lean_object* v_vals_548_, lean_object* v_heq_549_, lean_object* v_k_550_, uint8_t v_miss_551_, size_t v_i_552_){
_start:
{
uint8_t v___x_553_; 
v___x_553_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___redArg(v_keys_547_, v_k_550_, v_miss_551_, v_i_552_);
return v___x_553_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b2_554_, lean_object* v_keys_555_, lean_object* v_vals_556_, lean_object* v_heq_557_, lean_object* v_k_558_, lean_object* v_miss_559_, lean_object* v_i_560_){
_start:
{
uint8_t v_miss_boxed_561_; size_t v_i_boxed_562_; uint8_t v_res_563_; lean_object* v_r_564_; 
v_miss_boxed_561_ = lean_unbox(v_miss_559_);
v_i_boxed_562_ = lean_unbox_usize(v_i_560_);
lean_dec(v_i_560_);
v_res_563_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__2_spec__4_spec__7(v_00_u03b2_554_, v_keys_555_, v_vals_556_, v_heq_557_, v_k_558_, v_miss_boxed_561_, v_i_boxed_562_);
lean_dec_ref(v_k_558_);
lean_dec_ref(v_vals_556_);
lean_dec_ref(v_keys_555_);
v_r_564_ = lean_box(v_res_563_);
return v_r_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_565_, lean_object* v_x_566_, lean_object* v_x_567_, lean_object* v_x_568_, lean_object* v_x_569_){
_start:
{
lean_object* v___x_570_; 
v___x_570_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst_spec__0_spec__0_spec__1_spec__5___redArg(v_x_566_, v_x_567_, v_x_568_, v_x_569_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__0(lean_object* v_inst_571_, lean_object* v_declName_572_, lean_object* v___x_573_, lean_object* v_type_574_, lean_object* v_inst_575_, lean_object* v_____r_576_){
_start:
{
lean_object* v_canonExpr_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; 
v_canonExpr_577_ = lean_ctor_get(v_inst_571_, 0);
lean_inc(v_canonExpr_577_);
lean_dec_ref(v_inst_571_);
v___x_578_ = l_Lean_mkConst(v_declName_572_, v___x_573_);
v___x_579_ = l_Lean_mkAppB(v___x_578_, v_type_574_, v_inst_575_);
v___x_580_ = lean_apply_1(v_canonExpr_577_, v___x_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__1(lean_object* v_inst_581_, lean_object* v_declName_582_, lean_object* v___x_583_, lean_object* v_type_584_, lean_object* v_expectedInst_585_, lean_object* v_inst_586_, lean_object* v_toBind_587_, lean_object* v_inst_588_){
_start:
{
lean_object* v___f_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
lean_inc_ref(v_inst_588_);
lean_inc(v_declName_582_);
v___f_589_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_589_, 0, v_inst_581_);
lean_closure_set(v___f_589_, 1, v_declName_582_);
lean_closure_set(v___f_589_, 2, v___x_583_);
lean_closure_set(v___f_589_, 3, v_type_584_);
lean_closure_set(v___f_589_, 4, v_inst_588_);
v___x_590_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_590_, 0, v_declName_582_);
lean_closure_set(v___x_590_, 1, v_inst_588_);
lean_closure_set(v___x_590_, 2, v_expectedInst_585_);
v___x_591_ = lean_apply_2(v_inst_586_, lean_box(0), v___x_590_);
v___x_592_ = lean_apply_4(v_toBind_587_, lean_box(0), lean_box(0), v___x_591_, v___f_589_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(lean_object* v_inst_593_, lean_object* v_inst_594_, lean_object* v_inst_595_, lean_object* v_inst_596_, lean_object* v_type_597_, lean_object* v_u_598_, lean_object* v_instDeclName_599_, lean_object* v_declName_600_, lean_object* v_expectedInst_601_){
_start:
{
lean_object* v_toBind_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___f_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v_toBind_602_ = lean_ctor_get(v_inst_595_, 1);
lean_inc_n(v_toBind_602_, 2);
v___x_603_ = lean_box(0);
v___x_604_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_604_, 0, v_u_598_);
lean_ctor_set(v___x_604_, 1, v___x_603_);
lean_inc_ref(v_type_597_);
lean_inc_ref(v___x_604_);
lean_inc_ref(v_inst_596_);
v___f_605_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg___lam__1), 8, 7);
lean_closure_set(v___f_605_, 0, v_inst_596_);
lean_closure_set(v___f_605_, 1, v_declName_600_);
lean_closure_set(v___f_605_, 2, v___x_604_);
lean_closure_set(v___f_605_, 3, v_type_597_);
lean_closure_set(v___f_605_, 4, v_expectedInst_601_);
lean_closure_set(v___f_605_, 5, v_inst_593_);
lean_closure_set(v___f_605_, 6, v_toBind_602_);
v___x_606_ = l_Lean_mkConst(v_instDeclName_599_, v___x_604_);
v___x_607_ = l_Lean_Expr_app___override(v___x_606_, v_type_597_);
v___x_608_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_595_, v_inst_594_, v_inst_596_, v___x_607_);
v___x_609_ = lean_apply_4(v_toBind_602_, lean_box(0), lean_box(0), v___x_608_, v___f_605_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn(lean_object* v_m_610_, lean_object* v_inst_611_, lean_object* v_inst_612_, lean_object* v_inst_613_, lean_object* v_inst_614_, lean_object* v_type_615_, lean_object* v_u_616_, lean_object* v_instDeclName_617_, lean_object* v_declName_618_, lean_object* v_expectedInst_619_){
_start:
{
lean_object* v___x_620_; 
v___x_620_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_611_, v_inst_612_, v_inst_613_, v_inst_614_, v_type_615_, v_u_616_, v_instDeclName_617_, v_declName_618_, v_expectedInst_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__0(lean_object* v_inst_621_, lean_object* v_declName_622_, lean_object* v___x_623_, lean_object* v_type_624_, lean_object* v_inst_625_, lean_object* v_____r_626_){
_start:
{
lean_object* v_canonExpr_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v_canonExpr_627_ = lean_ctor_get(v_inst_621_, 0);
lean_inc(v_canonExpr_627_);
lean_dec_ref(v_inst_621_);
v___x_628_ = l_Lean_mkConst(v_declName_622_, v___x_623_);
lean_inc_ref_n(v_type_624_, 2);
v___x_629_ = l_Lean_mkApp4(v___x_628_, v_type_624_, v_type_624_, v_type_624_, v_inst_625_);
v___x_630_ = lean_apply_1(v_canonExpr_627_, v___x_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__1(lean_object* v_inst_631_, lean_object* v_declName_632_, lean_object* v___x_633_, lean_object* v_type_634_, lean_object* v_expectedInst_635_, lean_object* v_inst_636_, lean_object* v_toBind_637_, lean_object* v_inst_638_){
_start:
{
lean_object* v___f_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
lean_inc_ref(v_inst_638_);
lean_inc(v_declName_632_);
v___f_639_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_639_, 0, v_inst_631_);
lean_closure_set(v___f_639_, 1, v_declName_632_);
lean_closure_set(v___f_639_, 2, v___x_633_);
lean_closure_set(v___f_639_, 3, v_type_634_);
lean_closure_set(v___f_639_, 4, v_inst_638_);
v___x_640_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_640_, 0, v_declName_632_);
lean_closure_set(v___x_640_, 1, v_inst_638_);
lean_closure_set(v___x_640_, 2, v_expectedInst_635_);
v___x_641_ = lean_apply_2(v_inst_636_, lean_box(0), v___x_640_);
v___x_642_ = lean_apply_4(v_toBind_637_, lean_box(0), lean_box(0), v___x_641_, v___f_639_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(lean_object* v_inst_643_, lean_object* v_inst_644_, lean_object* v_inst_645_, lean_object* v_inst_646_, lean_object* v_type_647_, lean_object* v_u_648_, lean_object* v_instDeclName_649_, lean_object* v_declName_650_, lean_object* v_expectedInst_651_){
_start:
{
lean_object* v_toBind_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___f_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v_toBind_652_ = lean_ctor_get(v_inst_645_, 1);
lean_inc_n(v_toBind_652_, 2);
v___x_653_ = lean_box(0);
lean_inc_n(v_u_648_, 2);
v___x_654_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_654_, 0, v_u_648_);
lean_ctor_set(v___x_654_, 1, v___x_653_);
v___x_655_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_655_, 0, v_u_648_);
lean_ctor_set(v___x_655_, 1, v___x_654_);
v___x_656_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_656_, 0, v_u_648_);
lean_ctor_set(v___x_656_, 1, v___x_655_);
lean_inc_ref_n(v_type_647_, 3);
lean_inc_ref(v___x_656_);
lean_inc_ref(v_inst_646_);
v___f_657_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg___lam__1), 8, 7);
lean_closure_set(v___f_657_, 0, v_inst_646_);
lean_closure_set(v___f_657_, 1, v_declName_650_);
lean_closure_set(v___f_657_, 2, v___x_656_);
lean_closure_set(v___f_657_, 3, v_type_647_);
lean_closure_set(v___f_657_, 4, v_expectedInst_651_);
lean_closure_set(v___f_657_, 5, v_inst_643_);
lean_closure_set(v___f_657_, 6, v_toBind_652_);
v___x_658_ = l_Lean_mkConst(v_instDeclName_649_, v___x_656_);
v___x_659_ = l_Lean_mkApp3(v___x_658_, v_type_647_, v_type_647_, v_type_647_);
v___x_660_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_645_, v_inst_644_, v_inst_646_, v___x_659_);
v___x_661_ = lean_apply_4(v_toBind_652_, lean_box(0), lean_box(0), v___x_660_, v___f_657_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn(lean_object* v_m_662_, lean_object* v_inst_663_, lean_object* v_inst_664_, lean_object* v_inst_665_, lean_object* v_inst_666_, lean_object* v_type_667_, lean_object* v_u_668_, lean_object* v_instDeclName_669_, lean_object* v_declName_670_, lean_object* v_expectedInst_671_){
_start:
{
lean_object* v___x_672_; 
v___x_672_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_663_, v_inst_664_, v_inst_665_, v_inst_666_, v_type_667_, v_u_668_, v_instDeclName_669_, v_declName_670_, v_expectedInst_671_);
return v___x_672_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__0(lean_object* v_inst_673_, lean_object* v___x_674_, lean_object* v___x_675_, lean_object* v_type_676_, lean_object* v___x_677_, lean_object* v_inst_678_, lean_object* v_____r_679_){
_start:
{
lean_object* v_canonExpr_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v_canonExpr_680_ = lean_ctor_get(v_inst_673_, 0);
lean_inc(v_canonExpr_680_);
lean_dec_ref(v_inst_673_);
v___x_681_ = l_Lean_mkConst(v___x_674_, v___x_675_);
lean_inc_ref(v_type_676_);
v___x_682_ = l_Lean_mkApp4(v___x_681_, v_type_676_, v___x_677_, v_type_676_, v_inst_678_);
v___x_683_ = lean_apply_1(v_canonExpr_680_, v___x_682_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1(lean_object* v___x_693_, lean_object* v_type_694_, lean_object* v_semiringInst_695_, lean_object* v___x_696_, lean_object* v_inst_697_, lean_object* v___x_698_, lean_object* v___x_699_, lean_object* v_inst_700_, lean_object* v_toBind_701_, lean_object* v_inst_702_){
_start:
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v_inst_x27_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___f_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_703_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__3));
v___x_704_ = l_Lean_mkConst(v___x_703_, v___x_693_);
lean_inc_ref(v_type_694_);
v_inst_x27_705_ = l_Lean_mkAppB(v___x_704_, v_type_694_, v_semiringInst_695_);
v___x_706_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4));
v___x_707_ = l_Lean_Name_mkStr2(v___x_696_, v___x_706_);
lean_inc_ref(v_inst_702_);
lean_inc(v___x_707_);
v___f_708_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__0), 7, 6);
lean_closure_set(v___f_708_, 0, v_inst_697_);
lean_closure_set(v___f_708_, 1, v___x_707_);
lean_closure_set(v___f_708_, 2, v___x_698_);
lean_closure_set(v___f_708_, 3, v_type_694_);
lean_closure_set(v___f_708_, 4, v___x_699_);
lean_closure_set(v___f_708_, 5, v_inst_702_);
v___x_709_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_709_, 0, v___x_707_);
lean_closure_set(v___x_709_, 1, v_inst_702_);
lean_closure_set(v___x_709_, 2, v_inst_x27_705_);
v___x_710_ = lean_apply_2(v_inst_700_, lean_box(0), v___x_709_);
v___x_711_ = lean_apply_4(v_toBind_701_, lean_box(0), lean_box(0), v___x_710_, v___f_708_);
return v___x_711_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2(void){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_715_ = lean_unsigned_to_nat(0u);
v___x_716_ = l_Lean_Level_ofNat(v___x_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(lean_object* v_inst_717_, lean_object* v_inst_718_, lean_object* v_inst_719_, lean_object* v_inst_720_, lean_object* v_u_721_, lean_object* v_type_722_, lean_object* v_semiringInst_723_){
_start:
{
lean_object* v_toBind_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___f_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v_toBind_724_ = lean_ctor_get(v_inst_719_, 1);
lean_inc_n(v_toBind_724_, 2);
v___x_725_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0));
v___x_726_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1));
v___x_727_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_728_ = lean_box(0);
lean_inc(v_u_721_);
v___x_729_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_729_, 0, v_u_721_);
lean_ctor_set(v___x_729_, 1, v___x_728_);
lean_inc_ref(v___x_729_);
v___x_730_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_730_, 0, v___x_727_);
lean_ctor_set(v___x_730_, 1, v___x_729_);
v___x_731_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_731_, 0, v_u_721_);
lean_ctor_set(v___x_731_, 1, v___x_730_);
lean_inc_ref(v___x_731_);
v___x_732_ = l_Lean_mkConst(v___x_726_, v___x_731_);
v___x_733_ = l_Lean_Nat_mkType;
lean_inc_ref(v_inst_720_);
lean_inc_ref_n(v_type_722_, 2);
v___f_734_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1), 10, 9);
lean_closure_set(v___f_734_, 0, v___x_729_);
lean_closure_set(v___f_734_, 1, v_type_722_);
lean_closure_set(v___f_734_, 2, v_semiringInst_723_);
lean_closure_set(v___f_734_, 3, v___x_725_);
lean_closure_set(v___f_734_, 4, v_inst_720_);
lean_closure_set(v___f_734_, 5, v___x_731_);
lean_closure_set(v___f_734_, 6, v___x_733_);
lean_closure_set(v___f_734_, 7, v_inst_717_);
lean_closure_set(v___f_734_, 8, v_toBind_724_);
v___x_735_ = l_Lean_mkApp3(v___x_732_, v_type_722_, v___x_733_, v_type_722_);
v___x_736_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_719_, v_inst_718_, v_inst_720_, v___x_735_);
v___x_737_ = lean_apply_4(v_toBind_724_, lean_box(0), lean_box(0), v___x_736_, v___f_734_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn(lean_object* v_m_738_, lean_object* v_inst_739_, lean_object* v_inst_740_, lean_object* v_inst_741_, lean_object* v_inst_742_, lean_object* v_u_743_, lean_object* v_type_744_, lean_object* v_semiringInst_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_739_, v_inst_740_, v_inst_741_, v_inst_742_, v_u_743_, v_type_744_, v_semiringInst_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__0(lean_object* v___x_747_, lean_object* v___x_748_, lean_object* v___x_749_, lean_object* v_type_750_, lean_object* v_canonExpr_751_, lean_object* v_inst_752_){
_start:
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_753_ = l_Lean_Name_mkStr2(v___x_747_, v___x_748_);
v___x_754_ = l_Lean_mkConst(v___x_753_, v___x_749_);
v___x_755_ = l_Lean_mkAppB(v___x_754_, v_type_750_, v_inst_752_);
v___x_756_ = lean_apply_1(v_canonExpr_751_, v___x_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1(lean_object* v___f_757_, lean_object* v_inst_758_){
_start:
{
lean_object* v___x_759_; 
v___x_759_ = lean_apply_1(v___f_757_, v_inst_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3(lean_object* v_toPure_760_, lean_object* v_val_761_, lean_object* v_toBind_762_, lean_object* v___f_763_, lean_object* v_____r_764_){
_start:
{
lean_object* v___x_765_; lean_object* v___x_766_; 
v___x_765_ = lean_apply_2(v_toPure_760_, lean_box(0), v_val_761_);
v___x_766_ = lean_apply_4(v_toBind_762_, lean_box(0), lean_box(0), v___x_765_, v___f_763_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__2(lean_object* v_toPure_767_, lean_object* v_inst_x27_768_, lean_object* v_toBind_769_, lean_object* v___f_770_, lean_object* v___f_771_, lean_object* v___x_772_, lean_object* v___x_773_, lean_object* v_inst_774_, lean_object* v_____do__lift_775_){
_start:
{
if (!lean_is_scalar(v_____do__lift_775_))
{
lean_object* v_val_778_; lean_object* v___f_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
lean_dec(v___f_770_);
v_val_778_ = lean_ctor_get(v_____do__lift_775_, 0);
lean_inc_n(v_val_778_, 2);
lean_dec_ref_known(v_____do__lift_775_, 1);
lean_inc(v_toBind_769_);
v___f_779_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_779_, 0, v_toPure_767_);
lean_closure_set(v___f_779_, 1, v_val_778_);
lean_closure_set(v___f_779_, 2, v_toBind_769_);
lean_closure_set(v___f_779_, 3, v___f_771_);
v___x_780_ = l_Lean_Name_mkStr2(v___x_772_, v___x_773_);
v___x_781_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_781_, 0, v___x_780_);
lean_closure_set(v___x_781_, 1, v_val_778_);
lean_closure_set(v___x_781_, 2, v_inst_x27_768_);
v___x_782_ = lean_apply_2(v_inst_774_, lean_box(0), v___x_781_);
v___x_783_ = lean_apply_4(v_toBind_769_, lean_box(0), lean_box(0), v___x_782_, v___f_779_);
return v___x_783_;
}
else
{
lean_object* v___x_776_; lean_object* v___x_777_; 
lean_dec(v_inst_774_);
lean_dec_ref(v___x_773_);
lean_dec_ref(v___x_772_);
lean_dec(v___f_771_);
v___x_776_ = lean_apply_2(v_toPure_767_, lean_box(0), v_inst_x27_768_);
v___x_777_ = lean_apply_4(v_toBind_769_, lean_box(0), lean_box(0), v___x_776_, v___f_770_);
return v___x_777_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(lean_object* v_inst_793_, lean_object* v_inst_794_, lean_object* v_inst_795_, lean_object* v_u_796_, lean_object* v_type_797_, lean_object* v_semiringInst_798_){
_start:
{
lean_object* v_toApplicative_799_; lean_object* v_toBind_800_; lean_object* v_canonExpr_801_; lean_object* v_synthInstance_x3f_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_824_; 
v_toApplicative_799_ = lean_ctor_get(v_inst_794_, 0);
lean_inc_ref(v_toApplicative_799_);
v_toBind_800_ = lean_ctor_get(v_inst_794_, 1);
lean_inc(v_toBind_800_);
lean_dec_ref(v_inst_794_);
v_canonExpr_801_ = lean_ctor_get(v_inst_795_, 0);
v_synthInstance_x3f_802_ = lean_ctor_get(v_inst_795_, 1);
v_isSharedCheck_824_ = !lean_is_exclusive(v_inst_795_);
if (v_isSharedCheck_824_ == 0)
{
v___x_804_ = v_inst_795_;
v_isShared_805_ = v_isSharedCheck_824_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_synthInstance_x3f_802_);
lean_inc(v_canonExpr_801_);
lean_dec(v_inst_795_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_824_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v_toPure_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_811_; 
v_toPure_806_ = lean_ctor_get(v_toApplicative_799_, 1);
lean_inc(v_toPure_806_);
lean_dec_ref(v_toApplicative_799_);
v___x_807_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__0));
v___x_808_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__1));
v___x_809_ = lean_box(0);
if (v_isShared_805_ == 0)
{
lean_ctor_set_tag(v___x_804_, 1);
lean_ctor_set(v___x_804_, 1, v___x_809_);
lean_ctor_set(v___x_804_, 0, v_u_796_);
v___x_811_ = v___x_804_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_823_; 
v_reuseFailAlloc_823_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_823_, 0, v_u_796_);
lean_ctor_set(v_reuseFailAlloc_823_, 1, v___x_809_);
v___x_811_ = v_reuseFailAlloc_823_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
lean_object* v___x_812_; lean_object* v_inst_x27_813_; lean_object* v___x_814_; lean_object* v___f_815_; lean_object* v___f_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v_instType_819_; lean_object* v___x_820_; lean_object* v___f_821_; lean_object* v___x_822_; 
lean_inc_ref_n(v___x_811_, 2);
v___x_812_ = l_Lean_mkConst(v___x_808_, v___x_811_);
lean_inc_ref_n(v_type_797_, 2);
v_inst_x27_813_ = l_Lean_mkAppB(v___x_812_, v_type_797_, v_semiringInst_798_);
v___x_814_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__2));
v___f_815_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_815_, 0, v___x_814_);
lean_closure_set(v___f_815_, 1, v___x_807_);
lean_closure_set(v___f_815_, 2, v___x_811_);
lean_closure_set(v___f_815_, 3, v_type_797_);
lean_closure_set(v___f_815_, 4, v_canonExpr_801_);
v___f_816_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_816_, 0, v___f_815_);
v___x_817_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___closed__3));
v___x_818_ = l_Lean_mkConst(v___x_817_, v___x_811_);
v_instType_819_ = l_Lean_Expr_app___override(v___x_818_, v_type_797_);
v___x_820_ = lean_apply_1(v_synthInstance_x3f_802_, v_instType_819_);
lean_inc_ref(v___f_816_);
lean_inc(v_toBind_800_);
v___f_821_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__2), 9, 8);
lean_closure_set(v___f_821_, 0, v_toPure_806_);
lean_closure_set(v___f_821_, 1, v_inst_x27_813_);
lean_closure_set(v___f_821_, 2, v_toBind_800_);
lean_closure_set(v___f_821_, 3, v___f_816_);
lean_closure_set(v___f_821_, 4, v___f_816_);
lean_closure_set(v___f_821_, 5, v___x_814_);
lean_closure_set(v___f_821_, 6, v___x_807_);
lean_closure_set(v___f_821_, 7, v_inst_793_);
v___x_822_ = lean_apply_4(v_toBind_800_, lean_box(0), lean_box(0), v___x_820_, v___f_821_);
return v___x_822_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn(lean_object* v_m_825_, lean_object* v_inst_826_, lean_object* v_inst_827_, lean_object* v_inst_828_, lean_object* v_u_829_, lean_object* v_type_830_, lean_object* v_semiringInst_831_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_826_, v_inst_827_, v_inst_828_, v_u_829_, v_type_830_, v_semiringInst_831_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0(lean_object* v___x_834_, lean_object* v___x_835_, lean_object* v_scalar_836_, lean_object* v_type_837_, lean_object* v_canonExpr_838_, lean_object* v_inst_839_){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_840_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0));
v___x_841_ = l_Lean_Name_mkStr2(v___x_834_, v___x_840_);
v___x_842_ = l_Lean_mkConst(v___x_841_, v___x_835_);
lean_inc_ref(v_type_837_);
v___x_843_ = l_Lean_mkApp4(v___x_842_, v_scalar_836_, v_type_837_, v_type_837_, v_inst_839_);
v___x_844_ = lean_apply_1(v_canonExpr_838_, v___x_843_);
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__4(lean_object* v_toPure_845_, lean_object* v_inst_x27_846_, lean_object* v_toBind_847_, lean_object* v___f_848_, lean_object* v___f_849_, lean_object* v___x_850_, lean_object* v_inst_851_, lean_object* v_____do__lift_852_){
_start:
{
if (!lean_is_scalar(v_____do__lift_852_))
{
lean_object* v_val_855_; lean_object* v___f_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
lean_dec(v___f_848_);
v_val_855_ = lean_ctor_get(v_____do__lift_852_, 0);
lean_inc_n(v_val_855_, 2);
lean_dec_ref_known(v_____do__lift_852_, 1);
lean_inc(v_toBind_847_);
v___f_856_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_856_, 0, v_toPure_845_);
lean_closure_set(v___f_856_, 1, v_val_855_);
lean_closure_set(v___f_856_, 2, v_toBind_847_);
lean_closure_set(v___f_856_, 3, v___f_849_);
v___x_857_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0___closed__0));
v___x_858_ = l_Lean_Name_mkStr2(v___x_850_, v___x_857_);
v___x_859_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_859_, 0, v___x_858_);
lean_closure_set(v___x_859_, 1, v_val_855_);
lean_closure_set(v___x_859_, 2, v_inst_x27_846_);
v___x_860_ = lean_apply_2(v_inst_851_, lean_box(0), v___x_859_);
v___x_861_ = lean_apply_4(v_toBind_847_, lean_box(0), lean_box(0), v___x_860_, v___f_856_);
return v___x_861_;
}
else
{
lean_object* v___x_853_; lean_object* v___x_854_; 
lean_dec(v_inst_851_);
lean_dec_ref(v___x_850_);
lean_dec(v___f_849_);
v___x_853_ = lean_apply_2(v_toPure_845_, lean_box(0), v_inst_x27_846_);
v___x_854_ = lean_apply_4(v_toBind_847_, lean_box(0), lean_box(0), v___x_853_, v___f_848_);
return v___x_854_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(lean_object* v_inst_868_, lean_object* v_inst_869_, lean_object* v_inst_870_, lean_object* v_u_871_, lean_object* v_type_872_, lean_object* v_scalar_873_, lean_object* v_expectedSMulInst_874_){
_start:
{
lean_object* v_toApplicative_875_; lean_object* v_toBind_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_909_; 
v_toApplicative_875_ = lean_ctor_get(v_inst_869_, 0);
v_toBind_876_ = lean_ctor_get(v_inst_869_, 1);
v_isSharedCheck_909_ = !lean_is_exclusive(v_inst_869_);
if (v_isSharedCheck_909_ == 0)
{
v___x_878_ = v_inst_869_;
v_isShared_879_ = v_isSharedCheck_909_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_toBind_876_);
lean_inc(v_toApplicative_875_);
lean_dec(v_inst_869_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_909_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
lean_object* v_canonExpr_880_; lean_object* v_synthInstance_x3f_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_908_; 
v_canonExpr_880_ = lean_ctor_get(v_inst_870_, 0);
v_synthInstance_x3f_881_ = lean_ctor_get(v_inst_870_, 1);
v_isSharedCheck_908_ = !lean_is_exclusive(v_inst_870_);
if (v_isSharedCheck_908_ == 0)
{
v___x_883_ = v_inst_870_;
v_isShared_884_ = v_isSharedCheck_908_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_synthInstance_x3f_881_);
lean_inc(v_canonExpr_880_);
lean_dec(v_inst_870_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_908_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_889_; 
v___x_885_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__1));
v___x_886_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_887_ = lean_box(0);
lean_inc(v_u_871_);
if (v_isShared_884_ == 0)
{
lean_ctor_set_tag(v___x_883_, 1);
lean_ctor_set(v___x_883_, 1, v___x_887_);
lean_ctor_set(v___x_883_, 0, v_u_871_);
v___x_889_ = v___x_883_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v_u_871_);
lean_ctor_set(v_reuseFailAlloc_907_, 1, v___x_887_);
v___x_889_ = v_reuseFailAlloc_907_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
lean_object* v___x_891_; 
lean_inc_ref(v___x_889_);
if (v_isShared_879_ == 0)
{
lean_ctor_set_tag(v___x_878_, 1);
lean_ctor_set(v___x_878_, 1, v___x_889_);
lean_ctor_set(v___x_878_, 0, v___x_886_);
v___x_891_ = v___x_878_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_906_; 
v_reuseFailAlloc_906_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_906_, 0, v___x_886_);
lean_ctor_set(v_reuseFailAlloc_906_, 1, v___x_889_);
v___x_891_ = v_reuseFailAlloc_906_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
lean_object* v___x_892_; lean_object* v_inst_x27_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v_toPure_900_; lean_object* v___f_901_; lean_object* v___f_902_; lean_object* v___x_903_; lean_object* v___f_904_; lean_object* v___x_905_; 
v___x_892_ = l_Lean_mkConst(v___x_885_, v___x_891_);
lean_inc_ref_n(v_type_872_, 3);
lean_inc_ref_n(v_scalar_873_, 2);
v_inst_x27_893_ = l_Lean_mkApp3(v___x_892_, v_scalar_873_, v_type_872_, v_expectedSMulInst_874_);
v___x_894_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__2));
v___x_895_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___closed__3));
v___x_896_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_896_, 0, v_u_871_);
lean_ctor_set(v___x_896_, 1, v___x_889_);
v___x_897_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_886_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
lean_inc_ref(v___x_897_);
v___x_898_ = l_Lean_mkConst(v___x_895_, v___x_897_);
v___x_899_ = l_Lean_mkApp3(v___x_898_, v_scalar_873_, v_type_872_, v_type_872_);
v_toPure_900_ = lean_ctor_get(v_toApplicative_875_, 1);
lean_inc(v_toPure_900_);
lean_dec_ref(v_toApplicative_875_);
v___f_901_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__0), 6, 5);
lean_closure_set(v___f_901_, 0, v___x_894_);
lean_closure_set(v___f_901_, 1, v___x_897_);
lean_closure_set(v___f_901_, 2, v_scalar_873_);
lean_closure_set(v___f_901_, 3, v_type_872_);
lean_closure_set(v___f_901_, 4, v_canonExpr_880_);
v___f_902_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_902_, 0, v___f_901_);
v___x_903_ = lean_apply_1(v_synthInstance_x3f_881_, v___x_899_);
lean_inc_ref(v___f_902_);
lean_inc(v_toBind_876_);
v___f_904_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg___lam__4), 8, 7);
lean_closure_set(v___f_904_, 0, v_toPure_900_);
lean_closure_set(v___f_904_, 1, v_inst_x27_893_);
lean_closure_set(v___f_904_, 2, v_toBind_876_);
lean_closure_set(v___f_904_, 3, v___f_902_);
lean_closure_set(v___f_904_, 4, v___f_902_);
lean_closure_set(v___f_904_, 5, v___x_894_);
lean_closure_set(v___f_904_, 6, v_inst_868_);
v___x_905_ = lean_apply_4(v_toBind_876_, lean_box(0), lean_box(0), v___x_903_, v___f_904_);
return v___x_905_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn(lean_object* v_m_910_, lean_object* v_inst_911_, lean_object* v_inst_912_, lean_object* v_inst_913_, lean_object* v_u_914_, lean_object* v_type_915_, lean_object* v_scalar_916_, lean_object* v_expectedSMulInst_917_){
_start:
{
lean_object* v___x_918_; 
v___x_918_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_911_, v_inst_912_, v_inst_913_, v_u_914_, v_type_915_, v_scalar_916_, v_expectedSMulInst_917_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0(lean_object* v_subFn_919_, lean_object* v_negFn_920_, lean_object* v___x_921_, lean_object* v_type_922_, lean_object* v_u_923_, uint8_t v_integers_924_, lean_object* v_inst_925_, lean_object* v_addFn_926_, lean_object* v_natSMulFn_927_, lean_object* v_zeroNum_928_, lean_object* v_zeroFn_929_, lean_object* v_toPure_930_, lean_object* v_intSMulFn_931_){
_start:
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_932_, 0, v_subFn_919_);
v___x_933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_933_, 0, v_negFn_920_);
v___x_934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_934_, 0, v_intSMulFn_931_);
v___x_935_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v___x_935_, 0, v___x_921_);
lean_ctor_set(v___x_935_, 1, v_type_922_);
lean_ctor_set(v___x_935_, 2, v_u_923_);
lean_ctor_set(v___x_935_, 3, v_inst_925_);
lean_ctor_set(v___x_935_, 4, v_addFn_926_);
lean_ctor_set(v___x_935_, 5, v_natSMulFn_927_);
lean_ctor_set(v___x_935_, 6, v_zeroNum_928_);
lean_ctor_set(v___x_935_, 7, v_zeroFn_929_);
lean_ctor_set(v___x_935_, 8, v___x_932_);
lean_ctor_set(v___x_935_, 9, v___x_933_);
lean_ctor_set(v___x_935_, 10, v___x_934_);
lean_ctor_set_uint8(v___x_935_, sizeof(void*)*11, v_integers_924_);
v___x_936_ = lean_apply_2(v_toPure_930_, lean_box(0), v___x_935_);
return v___x_936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0___boxed(lean_object* v_subFn_937_, lean_object* v_negFn_938_, lean_object* v___x_939_, lean_object* v_type_940_, lean_object* v_u_941_, lean_object* v_integers_942_, lean_object* v_inst_943_, lean_object* v_addFn_944_, lean_object* v_natSMulFn_945_, lean_object* v_zeroNum_946_, lean_object* v_zeroFn_947_, lean_object* v_toPure_948_, lean_object* v_intSMulFn_949_){
_start:
{
uint8_t v_integers_boxed_950_; lean_object* v_res_951_; 
v_integers_boxed_950_ = lean_unbox(v_integers_942_);
v_res_951_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0(v_subFn_937_, v_negFn_938_, v___x_939_, v_type_940_, v_u_941_, v_integers_boxed_950_, v_inst_943_, v_addFn_944_, v_natSMulFn_945_, v_zeroNum_946_, v_zeroFn_947_, v_toPure_948_, v_intSMulFn_949_);
return v_res_951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1(lean_object* v_subFn_953_, lean_object* v___x_954_, lean_object* v_type_955_, lean_object* v_u_956_, uint8_t v_integers_957_, lean_object* v_inst_958_, lean_object* v_addFn_959_, lean_object* v_natSMulFn_960_, lean_object* v_zeroNum_961_, lean_object* v_zeroFn_962_, lean_object* v_toPure_963_, lean_object* v___x_964_, lean_object* v___x_965_, lean_object* v___x_966_, lean_object* v___x_967_, lean_object* v_inst_968_, lean_object* v_inst_969_, lean_object* v_inst_970_, lean_object* v_toBind_971_, lean_object* v_negFn_972_){
_start:
{
lean_object* v___x_973_; lean_object* v___f_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_973_ = lean_box(v_integers_957_);
lean_inc_ref(v_inst_958_);
lean_inc(v_u_956_);
lean_inc_ref_n(v_type_955_, 2);
v___f_974_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__0___boxed), 13, 12);
lean_closure_set(v___f_974_, 0, v_subFn_953_);
lean_closure_set(v___f_974_, 1, v_negFn_972_);
lean_closure_set(v___f_974_, 2, v___x_954_);
lean_closure_set(v___f_974_, 3, v_type_955_);
lean_closure_set(v___f_974_, 4, v_u_956_);
lean_closure_set(v___f_974_, 5, v___x_973_);
lean_closure_set(v___f_974_, 6, v_inst_958_);
lean_closure_set(v___f_974_, 7, v_addFn_959_);
lean_closure_set(v___f_974_, 8, v_natSMulFn_960_);
lean_closure_set(v___f_974_, 9, v_zeroNum_961_);
lean_closure_set(v___f_974_, 10, v_zeroFn_962_);
lean_closure_set(v___f_974_, 11, v_toPure_963_);
v___x_975_ = l_Lean_Int_mkType;
v___x_976_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___closed__0));
v___x_977_ = l_Lean_Name_mkStr4(v___x_964_, v___x_965_, v___x_966_, v___x_976_);
v___x_978_ = l_Lean_mkConst(v___x_977_, v___x_967_);
v___x_979_ = l_Lean_mkAppB(v___x_978_, v_type_955_, v_inst_958_);
v___x_980_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_968_, v_inst_969_, v_inst_970_, v_u_956_, v_type_955_, v___x_975_, v___x_979_);
v___x_981_ = lean_apply_4(v_toBind_971_, lean_box(0), lean_box(0), v___x_980_, v___f_974_);
return v___x_981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___boxed(lean_object** _args){
lean_object* v_subFn_982_ = _args[0];
lean_object* v___x_983_ = _args[1];
lean_object* v_type_984_ = _args[2];
lean_object* v_u_985_ = _args[3];
lean_object* v_integers_986_ = _args[4];
lean_object* v_inst_987_ = _args[5];
lean_object* v_addFn_988_ = _args[6];
lean_object* v_natSMulFn_989_ = _args[7];
lean_object* v_zeroNum_990_ = _args[8];
lean_object* v_zeroFn_991_ = _args[9];
lean_object* v_toPure_992_ = _args[10];
lean_object* v___x_993_ = _args[11];
lean_object* v___x_994_ = _args[12];
lean_object* v___x_995_ = _args[13];
lean_object* v___x_996_ = _args[14];
lean_object* v_inst_997_ = _args[15];
lean_object* v_inst_998_ = _args[16];
lean_object* v_inst_999_ = _args[17];
lean_object* v_toBind_1000_ = _args[18];
lean_object* v_negFn_1001_ = _args[19];
_start:
{
uint8_t v_integers_boxed_1002_; lean_object* v_res_1003_; 
v_integers_boxed_1002_ = lean_unbox(v_integers_986_);
v_res_1003_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1(v_subFn_982_, v___x_983_, v_type_984_, v_u_985_, v_integers_boxed_1002_, v_inst_987_, v_addFn_988_, v_natSMulFn_989_, v_zeroNum_990_, v_zeroFn_991_, v_toPure_992_, v___x_993_, v___x_994_, v___x_995_, v___x_996_, v_inst_997_, v_inst_998_, v_inst_999_, v_toBind_1000_, v_negFn_1001_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2(lean_object* v___x_1012_, lean_object* v_type_1013_, lean_object* v_u_1014_, uint8_t v_integers_1015_, lean_object* v_inst_1016_, lean_object* v_addFn_1017_, lean_object* v_natSMulFn_1018_, lean_object* v_zeroNum_1019_, lean_object* v_zeroFn_1020_, lean_object* v_toPure_1021_, lean_object* v___x_1022_, lean_object* v___x_1023_, lean_object* v___x_1024_, lean_object* v___x_1025_, lean_object* v_inst_1026_, lean_object* v_inst_1027_, lean_object* v_inst_1028_, lean_object* v_toBind_1029_, lean_object* v___x_1030_, lean_object* v_group_1031_, lean_object* v_inst_1032_, lean_object* v_subFn_1033_){
_start:
{
lean_object* v___x_1034_; lean_object* v___f_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1034_ = lean_box(v_integers_1015_);
lean_inc(v_toBind_1029_);
lean_inc_ref(v_inst_1028_);
lean_inc_ref(v_inst_1027_);
lean_inc(v_inst_1026_);
lean_inc(v___x_1025_);
lean_inc_ref(v___x_1023_);
lean_inc_ref(v___x_1022_);
lean_inc(v_u_1014_);
lean_inc_ref_n(v_type_1013_, 2);
v___f_1035_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__1___boxed), 20, 19);
lean_closure_set(v___f_1035_, 0, v_subFn_1033_);
lean_closure_set(v___f_1035_, 1, v___x_1012_);
lean_closure_set(v___f_1035_, 2, v_type_1013_);
lean_closure_set(v___f_1035_, 3, v_u_1014_);
lean_closure_set(v___f_1035_, 4, v___x_1034_);
lean_closure_set(v___f_1035_, 5, v_inst_1016_);
lean_closure_set(v___f_1035_, 6, v_addFn_1017_);
lean_closure_set(v___f_1035_, 7, v_natSMulFn_1018_);
lean_closure_set(v___f_1035_, 8, v_zeroNum_1019_);
lean_closure_set(v___f_1035_, 9, v_zeroFn_1020_);
lean_closure_set(v___f_1035_, 10, v_toPure_1021_);
lean_closure_set(v___f_1035_, 11, v___x_1022_);
lean_closure_set(v___f_1035_, 12, v___x_1023_);
lean_closure_set(v___f_1035_, 13, v___x_1024_);
lean_closure_set(v___f_1035_, 14, v___x_1025_);
lean_closure_set(v___f_1035_, 15, v_inst_1026_);
lean_closure_set(v___f_1035_, 16, v_inst_1027_);
lean_closure_set(v___f_1035_, 17, v_inst_1028_);
lean_closure_set(v___f_1035_, 18, v_toBind_1029_);
v___x_1036_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1));
v___x_1037_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3));
v___x_1038_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__4));
v___x_1039_ = l_Lean_Name_mkStr4(v___x_1022_, v___x_1023_, v___x_1030_, v___x_1038_);
v___x_1040_ = l_Lean_mkConst(v___x_1039_, v___x_1025_);
v___x_1041_ = l_Lean_mkAppB(v___x_1040_, v_type_1013_, v_group_1031_);
v___x_1042_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_1026_, v_inst_1032_, v_inst_1027_, v_inst_1028_, v_type_1013_, v_u_1014_, v___x_1036_, v___x_1037_, v___x_1041_);
v___x_1043_ = lean_apply_4(v_toBind_1029_, lean_box(0), lean_box(0), v___x_1042_, v___f_1035_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_1044_ = _args[0];
lean_object* v_type_1045_ = _args[1];
lean_object* v_u_1046_ = _args[2];
lean_object* v_integers_1047_ = _args[3];
lean_object* v_inst_1048_ = _args[4];
lean_object* v_addFn_1049_ = _args[5];
lean_object* v_natSMulFn_1050_ = _args[6];
lean_object* v_zeroNum_1051_ = _args[7];
lean_object* v_zeroFn_1052_ = _args[8];
lean_object* v_toPure_1053_ = _args[9];
lean_object* v___x_1054_ = _args[10];
lean_object* v___x_1055_ = _args[11];
lean_object* v___x_1056_ = _args[12];
lean_object* v___x_1057_ = _args[13];
lean_object* v_inst_1058_ = _args[14];
lean_object* v_inst_1059_ = _args[15];
lean_object* v_inst_1060_ = _args[16];
lean_object* v_toBind_1061_ = _args[17];
lean_object* v___x_1062_ = _args[18];
lean_object* v_group_1063_ = _args[19];
lean_object* v_inst_1064_ = _args[20];
lean_object* v_subFn_1065_ = _args[21];
_start:
{
uint8_t v_integers_boxed_1066_; lean_object* v_res_1067_; 
v_integers_boxed_1066_ = lean_unbox(v_integers_1047_);
v_res_1067_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2(v___x_1044_, v_type_1045_, v_u_1046_, v_integers_boxed_1066_, v_inst_1048_, v_addFn_1049_, v_natSMulFn_1050_, v_zeroNum_1051_, v_zeroFn_1052_, v_toPure_1053_, v___x_1054_, v___x_1055_, v___x_1056_, v___x_1057_, v_inst_1058_, v_inst_1059_, v_inst_1060_, v_toBind_1061_, v___x_1062_, v_group_1063_, v_inst_1064_, v_subFn_1065_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3(lean_object* v___x_1082_, lean_object* v_type_1083_, lean_object* v_u_1084_, uint8_t v_integers_1085_, lean_object* v_inst_1086_, lean_object* v_addFn_1087_, lean_object* v_natSMulFn_1088_, lean_object* v_zeroFn_1089_, lean_object* v_toPure_1090_, lean_object* v___x_1091_, lean_object* v___x_1092_, lean_object* v___x_1093_, lean_object* v_inst_1094_, lean_object* v_inst_1095_, lean_object* v_inst_1096_, lean_object* v_toBind_1097_, lean_object* v_inst_1098_, lean_object* v_zeroNum_1099_){
_start:
{
lean_object* v___x_1100_; lean_object* v_mod_1101_; 
v___x_1100_ = lean_box(0);
lean_inc_ref(v_zeroFn_1089_);
lean_inc_ref(v_zeroNum_1099_);
lean_inc_ref(v_natSMulFn_1088_);
lean_inc_ref(v_addFn_1087_);
lean_inc_ref(v_inst_1086_);
lean_inc(v_u_1084_);
lean_inc_ref(v_type_1083_);
lean_inc(v___x_1082_);
v_mod_1101_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v_mod_1101_, 0, v___x_1082_);
lean_ctor_set(v_mod_1101_, 1, v_type_1083_);
lean_ctor_set(v_mod_1101_, 2, v_u_1084_);
lean_ctor_set(v_mod_1101_, 3, v_inst_1086_);
lean_ctor_set(v_mod_1101_, 4, v_addFn_1087_);
lean_ctor_set(v_mod_1101_, 5, v_natSMulFn_1088_);
lean_ctor_set(v_mod_1101_, 6, v_zeroNum_1099_);
lean_ctor_set(v_mod_1101_, 7, v_zeroFn_1089_);
lean_ctor_set(v_mod_1101_, 8, v___x_1100_);
lean_ctor_set(v_mod_1101_, 9, v___x_1100_);
lean_ctor_set(v_mod_1101_, 10, v___x_1100_);
lean_ctor_set_uint8(v_mod_1101_, sizeof(void*)*11, v_integers_1085_);
if (v_integers_1085_ == 0)
{
lean_object* v___x_1102_; 
lean_dec_ref(v_zeroNum_1099_);
lean_dec_ref(v_inst_1098_);
lean_dec(v_toBind_1097_);
lean_dec_ref(v_inst_1096_);
lean_dec_ref(v_inst_1095_);
lean_dec(v_inst_1094_);
lean_dec(v___x_1093_);
lean_dec_ref(v___x_1092_);
lean_dec_ref(v___x_1091_);
lean_dec_ref(v_zeroFn_1089_);
lean_dec_ref(v_natSMulFn_1088_);
lean_dec_ref(v_addFn_1087_);
lean_dec_ref(v_inst_1086_);
lean_dec(v_u_1084_);
lean_dec_ref(v_type_1083_);
lean_dec(v___x_1082_);
v___x_1102_ = lean_apply_2(v_toPure_1090_, lean_box(0), v_mod_1101_);
return v___x_1102_;
}
else
{
lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v_group_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___f_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; 
lean_dec_ref_known(v_mod_1101_, 11);
v___x_1103_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__0));
v___x_1104_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__1));
lean_inc_ref_n(v___x_1092_, 2);
lean_inc_ref_n(v___x_1091_, 2);
v___x_1105_ = l_Lean_Name_mkStr4(v___x_1091_, v___x_1092_, v___x_1103_, v___x_1104_);
lean_inc_n(v___x_1093_, 3);
v___x_1106_ = l_Lean_mkConst(v___x_1105_, v___x_1093_);
lean_inc_ref(v_inst_1086_);
lean_inc_ref_n(v_type_1083_, 4);
v_group_1107_ = l_Lean_mkAppB(v___x_1106_, v_type_1083_, v_inst_1086_);
v___x_1108_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3));
v___x_1109_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5));
v___x_1110_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7));
v___x_1111_ = l_Lean_mkConst(v___x_1110_, v___x_1093_);
v___x_1112_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__8));
v___x_1113_ = lean_box(v_integers_1085_);
lean_inc_ref(v_inst_1098_);
lean_inc_ref(v_group_1107_);
lean_inc(v_toBind_1097_);
lean_inc_ref(v_inst_1096_);
lean_inc_ref(v_inst_1095_);
lean_inc(v_inst_1094_);
lean_inc(v_u_1084_);
v___f_1114_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___boxed), 22, 21);
lean_closure_set(v___f_1114_, 0, v___x_1082_);
lean_closure_set(v___f_1114_, 1, v_type_1083_);
lean_closure_set(v___f_1114_, 2, v_u_1084_);
lean_closure_set(v___f_1114_, 3, v___x_1113_);
lean_closure_set(v___f_1114_, 4, v_inst_1086_);
lean_closure_set(v___f_1114_, 5, v_addFn_1087_);
lean_closure_set(v___f_1114_, 6, v_natSMulFn_1088_);
lean_closure_set(v___f_1114_, 7, v_zeroNum_1099_);
lean_closure_set(v___f_1114_, 8, v_zeroFn_1089_);
lean_closure_set(v___f_1114_, 9, v_toPure_1090_);
lean_closure_set(v___f_1114_, 10, v___x_1091_);
lean_closure_set(v___f_1114_, 11, v___x_1092_);
lean_closure_set(v___f_1114_, 12, v___x_1103_);
lean_closure_set(v___f_1114_, 13, v___x_1093_);
lean_closure_set(v___f_1114_, 14, v_inst_1094_);
lean_closure_set(v___f_1114_, 15, v_inst_1095_);
lean_closure_set(v___f_1114_, 16, v_inst_1096_);
lean_closure_set(v___f_1114_, 17, v_toBind_1097_);
lean_closure_set(v___f_1114_, 18, v___x_1112_);
lean_closure_set(v___f_1114_, 19, v_group_1107_);
lean_closure_set(v___f_1114_, 20, v_inst_1098_);
v___x_1115_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__9));
v___x_1116_ = l_Lean_Name_mkStr4(v___x_1091_, v___x_1092_, v___x_1112_, v___x_1115_);
v___x_1117_ = l_Lean_mkConst(v___x_1116_, v___x_1093_);
v___x_1118_ = l_Lean_mkAppB(v___x_1117_, v_type_1083_, v_group_1107_);
v___x_1119_ = l_Lean_mkAppB(v___x_1111_, v_type_1083_, v___x_1118_);
v___x_1120_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1094_, v_inst_1098_, v_inst_1095_, v_inst_1096_, v_type_1083_, v_u_1084_, v___x_1108_, v___x_1109_, v___x_1119_);
v___x_1121_ = lean_apply_4(v_toBind_1097_, lean_box(0), lean_box(0), v___x_1120_, v___f_1114_);
return v___x_1121_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_1122_ = _args[0];
lean_object* v_type_1123_ = _args[1];
lean_object* v_u_1124_ = _args[2];
lean_object* v_integers_1125_ = _args[3];
lean_object* v_inst_1126_ = _args[4];
lean_object* v_addFn_1127_ = _args[5];
lean_object* v_natSMulFn_1128_ = _args[6];
lean_object* v_zeroFn_1129_ = _args[7];
lean_object* v_toPure_1130_ = _args[8];
lean_object* v___x_1131_ = _args[9];
lean_object* v___x_1132_ = _args[10];
lean_object* v___x_1133_ = _args[11];
lean_object* v_inst_1134_ = _args[12];
lean_object* v_inst_1135_ = _args[13];
lean_object* v_inst_1136_ = _args[14];
lean_object* v_toBind_1137_ = _args[15];
lean_object* v_inst_1138_ = _args[16];
lean_object* v_zeroNum_1139_ = _args[17];
_start:
{
uint8_t v_integers_boxed_1140_; lean_object* v_res_1141_; 
v_integers_boxed_1140_ = lean_unbox(v_integers_1125_);
v_res_1141_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3(v___x_1122_, v_type_1123_, v_u_1124_, v_integers_boxed_1140_, v_inst_1126_, v_addFn_1127_, v_natSMulFn_1128_, v_zeroFn_1129_, v_toPure_1130_, v___x_1131_, v___x_1132_, v___x_1133_, v_inst_1134_, v_inst_1135_, v_inst_1136_, v_toBind_1137_, v_inst_1138_, v_zeroNum_1139_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4(lean_object* v___x_1143_, lean_object* v___x_1144_, lean_object* v_type_1145_, lean_object* v___x_1146_, lean_object* v_canonExpr_1147_, lean_object* v_toBind_1148_, lean_object* v___f_1149_, lean_object* v_ofNatInst_1150_){
_start:
{
lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1151_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0));
v___x_1152_ = l_Lean_Name_mkStr2(v___x_1143_, v___x_1151_);
v___x_1153_ = l_Lean_mkConst(v___x_1152_, v___x_1144_);
v___x_1154_ = l_Lean_mkApp3(v___x_1153_, v_type_1145_, v___x_1146_, v_ofNatInst_1150_);
v___x_1155_ = lean_apply_1(v_canonExpr_1147_, v___x_1154_);
v___x_1156_ = lean_apply_4(v_toBind_1148_, lean_box(0), lean_box(0), v___x_1155_, v___f_1149_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__5(lean_object* v___f_1157_, lean_object* v_ofNatInst_1158_){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = lean_apply_1(v___f_1157_, v_ofNatInst_1158_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__8(lean_object* v_toPure_1160_, lean_object* v_ofNatInst_x27_1161_, lean_object* v_toBind_1162_, lean_object* v___f_1163_, lean_object* v___f_1164_, lean_object* v___x_1165_, lean_object* v_inst_1166_, lean_object* v_____do__lift_1167_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1167_))
{
lean_object* v_val_1170_; lean_object* v___f_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
lean_dec(v___f_1163_);
v_val_1170_ = lean_ctor_get(v_____do__lift_1167_, 0);
lean_inc_n(v_val_1170_, 2);
lean_dec_ref_known(v_____do__lift_1167_, 1);
lean_inc(v_toBind_1162_);
v___f_1171_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1171_, 0, v_toPure_1160_);
lean_closure_set(v___f_1171_, 1, v_val_1170_);
lean_closure_set(v___f_1171_, 2, v_toBind_1162_);
lean_closure_set(v___f_1171_, 3, v___f_1164_);
v___x_1172_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4___closed__0));
v___x_1173_ = l_Lean_Name_mkStr2(v___x_1165_, v___x_1172_);
v___x_1174_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_1174_, 0, v___x_1173_);
lean_closure_set(v___x_1174_, 1, v_val_1170_);
lean_closure_set(v___x_1174_, 2, v_ofNatInst_x27_1161_);
v___x_1175_ = lean_apply_2(v_inst_1166_, lean_box(0), v___x_1174_);
v___x_1176_ = lean_apply_4(v_toBind_1162_, lean_box(0), lean_box(0), v___x_1175_, v___f_1171_);
return v___x_1176_;
}
else
{
lean_object* v___x_1168_; lean_object* v___x_1169_; 
lean_dec(v_inst_1166_);
lean_dec_ref(v___x_1165_);
lean_dec(v___f_1164_);
v___x_1168_ = lean_apply_2(v_toPure_1160_, lean_box(0), v_ofNatInst_x27_1161_);
v___x_1169_ = lean_apply_4(v_toBind_1162_, lean_box(0), lean_box(0), v___x_1168_, v___f_1163_);
return v___x_1169_;
}
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3(void){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___x_1181_ = lean_unsigned_to_nat(0u);
v___x_1182_ = l_Lean_mkRawNatLit(v___x_1181_);
return v___x_1182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6(lean_object* v___x_1183_, lean_object* v___x_1184_, lean_object* v_type_1185_, lean_object* v_zeroInst_1186_, lean_object* v_u_1187_, uint8_t v_integers_1188_, lean_object* v_inst_1189_, lean_object* v_addFn_1190_, lean_object* v_natSMulFn_1191_, lean_object* v_toPure_1192_, lean_object* v___x_1193_, lean_object* v___x_1194_, lean_object* v_inst_1195_, lean_object* v_inst_1196_, lean_object* v_inst_1197_, lean_object* v_toBind_1198_, lean_object* v_inst_1199_, lean_object* v_canonExpr_1200_, lean_object* v_synthInstance_x3f_1201_, lean_object* v_zeroFn_1202_){
_start:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v_ofNatInst_x27_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___f_1212_; lean_object* v___x_1213_; lean_object* v___f_1214_; lean_object* v___f_1215_; lean_object* v___f_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1203_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__0));
v___x_1204_ = l_Lean_Name_mkStr2(v___x_1183_, v___x_1203_);
lean_inc_n(v___x_1184_, 3);
v___x_1205_ = l_Lean_mkConst(v___x_1204_, v___x_1184_);
lean_inc_ref_n(v_type_1185_, 3);
v_ofNatInst_x27_1206_ = l_Lean_mkAppB(v___x_1205_, v_type_1185_, v_zeroInst_1186_);
v___x_1207_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__1));
v___x_1208_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__2));
v___x_1209_ = l_Lean_mkConst(v___x_1208_, v___x_1184_);
v___x_1210_ = lean_unsigned_to_nat(0u);
v___x_1211_ = lean_box(v_integers_1188_);
lean_inc_n(v_toBind_1198_, 3);
lean_inc(v_inst_1195_);
lean_inc(v_toPure_1192_);
v___f_1212_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_1212_, 0, v___x_1210_);
lean_closure_set(v___f_1212_, 1, v_type_1185_);
lean_closure_set(v___f_1212_, 2, v_u_1187_);
lean_closure_set(v___f_1212_, 3, v___x_1211_);
lean_closure_set(v___f_1212_, 4, v_inst_1189_);
lean_closure_set(v___f_1212_, 5, v_addFn_1190_);
lean_closure_set(v___f_1212_, 6, v_natSMulFn_1191_);
lean_closure_set(v___f_1212_, 7, v_zeroFn_1202_);
lean_closure_set(v___f_1212_, 8, v_toPure_1192_);
lean_closure_set(v___f_1212_, 9, v___x_1193_);
lean_closure_set(v___f_1212_, 10, v___x_1194_);
lean_closure_set(v___f_1212_, 11, v___x_1184_);
lean_closure_set(v___f_1212_, 12, v_inst_1195_);
lean_closure_set(v___f_1212_, 13, v_inst_1196_);
lean_closure_set(v___f_1212_, 14, v_inst_1197_);
lean_closure_set(v___f_1212_, 15, v_toBind_1198_);
lean_closure_set(v___f_1212_, 16, v_inst_1199_);
v___x_1213_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3, &l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3_once, _init_l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___closed__3);
v___f_1214_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__4), 8, 7);
lean_closure_set(v___f_1214_, 0, v___x_1207_);
lean_closure_set(v___f_1214_, 1, v___x_1184_);
lean_closure_set(v___f_1214_, 2, v_type_1185_);
lean_closure_set(v___f_1214_, 3, v___x_1213_);
lean_closure_set(v___f_1214_, 4, v_canonExpr_1200_);
lean_closure_set(v___f_1214_, 5, v_toBind_1198_);
lean_closure_set(v___f_1214_, 6, v___f_1212_);
v___f_1215_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1215_, 0, v___f_1214_);
lean_inc_ref(v___f_1215_);
v___f_1216_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__8), 8, 7);
lean_closure_set(v___f_1216_, 0, v_toPure_1192_);
lean_closure_set(v___f_1216_, 1, v_ofNatInst_x27_1206_);
lean_closure_set(v___f_1216_, 2, v_toBind_1198_);
lean_closure_set(v___f_1216_, 3, v___f_1215_);
lean_closure_set(v___f_1216_, 4, v___f_1215_);
lean_closure_set(v___f_1216_, 5, v___x_1207_);
lean_closure_set(v___f_1216_, 6, v_inst_1195_);
v___x_1217_ = l_Lean_mkAppB(v___x_1209_, v_type_1185_, v___x_1213_);
v___x_1218_ = lean_apply_1(v_synthInstance_x3f_1201_, v___x_1217_);
v___x_1219_ = lean_apply_4(v_toBind_1198_, lean_box(0), lean_box(0), v___x_1218_, v___f_1216_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___boxed(lean_object** _args){
lean_object* v___x_1220_ = _args[0];
lean_object* v___x_1221_ = _args[1];
lean_object* v_type_1222_ = _args[2];
lean_object* v_zeroInst_1223_ = _args[3];
lean_object* v_u_1224_ = _args[4];
lean_object* v_integers_1225_ = _args[5];
lean_object* v_inst_1226_ = _args[6];
lean_object* v_addFn_1227_ = _args[7];
lean_object* v_natSMulFn_1228_ = _args[8];
lean_object* v_toPure_1229_ = _args[9];
lean_object* v___x_1230_ = _args[10];
lean_object* v___x_1231_ = _args[11];
lean_object* v_inst_1232_ = _args[12];
lean_object* v_inst_1233_ = _args[13];
lean_object* v_inst_1234_ = _args[14];
lean_object* v_toBind_1235_ = _args[15];
lean_object* v_inst_1236_ = _args[16];
lean_object* v_canonExpr_1237_ = _args[17];
lean_object* v_synthInstance_x3f_1238_ = _args[18];
lean_object* v_zeroFn_1239_ = _args[19];
_start:
{
uint8_t v_integers_boxed_1240_; lean_object* v_res_1241_; 
v_integers_boxed_1240_ = lean_unbox(v_integers_1225_);
v_res_1241_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6(v___x_1220_, v___x_1221_, v_type_1222_, v_zeroInst_1223_, v_u_1224_, v_integers_boxed_1240_, v_inst_1226_, v_addFn_1227_, v_natSMulFn_1228_, v_toPure_1229_, v___x_1230_, v___x_1231_, v_inst_1232_, v_inst_1233_, v_inst_1234_, v_toBind_1235_, v_inst_1236_, v_canonExpr_1237_, v_synthInstance_x3f_1238_, v_zeroFn_1239_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7(lean_object* v___x_1243_, lean_object* v___x_1244_, lean_object* v_type_1245_, lean_object* v_u_1246_, uint8_t v_integers_1247_, lean_object* v_inst_1248_, lean_object* v_addFn_1249_, lean_object* v_natSMulFn_1250_, lean_object* v_toPure_1251_, lean_object* v___x_1252_, lean_object* v___x_1253_, lean_object* v_inst_1254_, lean_object* v_inst_1255_, lean_object* v_inst_1256_, lean_object* v_toBind_1257_, lean_object* v_inst_1258_, lean_object* v_canonExpr_1259_, lean_object* v_synthInstance_x3f_1260_, lean_object* v_zeroInst_1261_){
_start:
{
lean_object* v___x_1262_; lean_object* v___f_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1262_ = lean_box(v_integers_1247_);
lean_inc(v_canonExpr_1259_);
lean_inc(v_toBind_1257_);
lean_inc_ref(v_zeroInst_1261_);
lean_inc_ref(v_type_1245_);
lean_inc(v___x_1244_);
lean_inc_ref(v___x_1243_);
v___f_1263_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__6___boxed), 20, 19);
lean_closure_set(v___f_1263_, 0, v___x_1243_);
lean_closure_set(v___f_1263_, 1, v___x_1244_);
lean_closure_set(v___f_1263_, 2, v_type_1245_);
lean_closure_set(v___f_1263_, 3, v_zeroInst_1261_);
lean_closure_set(v___f_1263_, 4, v_u_1246_);
lean_closure_set(v___f_1263_, 5, v___x_1262_);
lean_closure_set(v___f_1263_, 6, v_inst_1248_);
lean_closure_set(v___f_1263_, 7, v_addFn_1249_);
lean_closure_set(v___f_1263_, 8, v_natSMulFn_1250_);
lean_closure_set(v___f_1263_, 9, v_toPure_1251_);
lean_closure_set(v___f_1263_, 10, v___x_1252_);
lean_closure_set(v___f_1263_, 11, v___x_1253_);
lean_closure_set(v___f_1263_, 12, v_inst_1254_);
lean_closure_set(v___f_1263_, 13, v_inst_1255_);
lean_closure_set(v___f_1263_, 14, v_inst_1256_);
lean_closure_set(v___f_1263_, 15, v_toBind_1257_);
lean_closure_set(v___f_1263_, 16, v_inst_1258_);
lean_closure_set(v___f_1263_, 17, v_canonExpr_1259_);
lean_closure_set(v___f_1263_, 18, v_synthInstance_x3f_1260_);
v___x_1264_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0));
v___x_1265_ = l_Lean_Name_mkStr2(v___x_1243_, v___x_1264_);
v___x_1266_ = l_Lean_mkConst(v___x_1265_, v___x_1244_);
v___x_1267_ = l_Lean_mkAppB(v___x_1266_, v_type_1245_, v_zeroInst_1261_);
v___x_1268_ = lean_apply_1(v_canonExpr_1259_, v___x_1267_);
v___x_1269_ = lean_apply_4(v_toBind_1257_, lean_box(0), lean_box(0), v___x_1268_, v___f_1263_);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___boxed(lean_object** _args){
lean_object* v___x_1270_ = _args[0];
lean_object* v___x_1271_ = _args[1];
lean_object* v_type_1272_ = _args[2];
lean_object* v_u_1273_ = _args[3];
lean_object* v_integers_1274_ = _args[4];
lean_object* v_inst_1275_ = _args[5];
lean_object* v_addFn_1276_ = _args[6];
lean_object* v_natSMulFn_1277_ = _args[7];
lean_object* v_toPure_1278_ = _args[8];
lean_object* v___x_1279_ = _args[9];
lean_object* v___x_1280_ = _args[10];
lean_object* v_inst_1281_ = _args[11];
lean_object* v_inst_1282_ = _args[12];
lean_object* v_inst_1283_ = _args[13];
lean_object* v_toBind_1284_ = _args[14];
lean_object* v_inst_1285_ = _args[15];
lean_object* v_canonExpr_1286_ = _args[16];
lean_object* v_synthInstance_x3f_1287_ = _args[17];
lean_object* v_zeroInst_1288_ = _args[18];
_start:
{
uint8_t v_integers_boxed_1289_; lean_object* v_res_1290_; 
v_integers_boxed_1289_ = lean_unbox(v_integers_1274_);
v_res_1290_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7(v___x_1270_, v___x_1271_, v_type_1272_, v_u_1273_, v_integers_boxed_1289_, v_inst_1275_, v_addFn_1276_, v_natSMulFn_1277_, v_toPure_1278_, v___x_1279_, v___x_1280_, v_inst_1281_, v_inst_1282_, v_inst_1283_, v_toBind_1284_, v_inst_1285_, v_canonExpr_1286_, v_synthInstance_x3f_1287_, v_zeroInst_1288_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__9(lean_object* v___f_1291_, lean_object* v_zeroInst_1292_){
_start:
{
lean_object* v___x_1293_; 
v___x_1293_ = lean_apply_1(v___f_1291_, v_zeroInst_1292_);
return v___x_1293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__12(lean_object* v_toPure_1294_, lean_object* v_zeroInst_x27_1295_, lean_object* v_toBind_1296_, lean_object* v___f_1297_, lean_object* v___f_1298_, lean_object* v___x_1299_, lean_object* v_inst_1300_, lean_object* v_____do__lift_1301_){
_start:
{
if (!lean_is_scalar(v_____do__lift_1301_))
{
lean_object* v_val_1304_; lean_object* v___f_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
lean_dec(v___f_1297_);
v_val_1304_ = lean_ctor_get(v_____do__lift_1301_, 0);
lean_inc_n(v_val_1304_, 2);
lean_dec_ref_known(v_____do__lift_1301_, 1);
lean_inc(v_toBind_1296_);
v___f_1305_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1305_, 0, v_toPure_1294_);
lean_closure_set(v___f_1305_, 1, v_val_1304_);
lean_closure_set(v___f_1305_, 2, v_toBind_1296_);
lean_closure_set(v___f_1305_, 3, v___f_1298_);
v___x_1306_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___closed__0));
v___x_1307_ = l_Lean_Name_mkStr2(v___x_1299_, v___x_1306_);
v___x_1308_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_1308_, 0, v___x_1307_);
lean_closure_set(v___x_1308_, 1, v_val_1304_);
lean_closure_set(v___x_1308_, 2, v_zeroInst_x27_1295_);
v___x_1309_ = lean_apply_2(v_inst_1300_, lean_box(0), v___x_1308_);
v___x_1310_ = lean_apply_4(v_toBind_1296_, lean_box(0), lean_box(0), v___x_1309_, v___f_1305_);
return v___x_1310_;
}
else
{
lean_object* v___x_1302_; lean_object* v___x_1303_; 
lean_dec(v_inst_1300_);
lean_dec_ref(v___x_1299_);
lean_dec(v___f_1298_);
v___x_1302_ = lean_apply_2(v_toPure_1294_, lean_box(0), v_zeroInst_x27_1295_);
v___x_1303_ = lean_apply_4(v_toBind_1296_, lean_box(0), lean_box(0), v___x_1302_, v___f_1297_);
return v___x_1303_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10(lean_object* v_inst_1315_, lean_object* v___x_1316_, lean_object* v___x_1317_, lean_object* v___x_1318_, lean_object* v___x_1319_, lean_object* v_type_1320_, lean_object* v_monoid_1321_, lean_object* v_u_1322_, uint8_t v_integers_1323_, lean_object* v_inst_1324_, lean_object* v_addFn_1325_, lean_object* v_toPure_1326_, lean_object* v_inst_1327_, lean_object* v_inst_1328_, lean_object* v_toBind_1329_, lean_object* v_inst_1330_, lean_object* v_natSMulFn_1331_){
_start:
{
lean_object* v_canonExpr_1332_; lean_object* v_synthInstance_x3f_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v_zeroInst_x27_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___f_1340_; lean_object* v___f_1341_; lean_object* v___f_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; 
v_canonExpr_1332_ = lean_ctor_get(v_inst_1315_, 0);
lean_inc(v_canonExpr_1332_);
v_synthInstance_x3f_1333_ = lean_ctor_get(v_inst_1315_, 1);
lean_inc_n(v_synthInstance_x3f_1333_, 2);
v___x_1334_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__0));
lean_inc_ref(v___x_1317_);
lean_inc_ref(v___x_1316_);
v___x_1335_ = l_Lean_Name_mkStr4(v___x_1316_, v___x_1317_, v___x_1318_, v___x_1334_);
lean_inc_n(v___x_1319_, 2);
v___x_1336_ = l_Lean_mkConst(v___x_1335_, v___x_1319_);
lean_inc_ref_n(v_type_1320_, 2);
v_zeroInst_x27_1337_ = l_Lean_mkAppB(v___x_1336_, v_type_1320_, v_monoid_1321_);
v___x_1338_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__1));
v___x_1339_ = lean_box(v_integers_1323_);
lean_inc_n(v_toBind_1329_, 2);
lean_inc(v_inst_1327_);
lean_inc(v_toPure_1326_);
v___f_1340_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__7___boxed), 19, 18);
lean_closure_set(v___f_1340_, 0, v___x_1338_);
lean_closure_set(v___f_1340_, 1, v___x_1319_);
lean_closure_set(v___f_1340_, 2, v_type_1320_);
lean_closure_set(v___f_1340_, 3, v_u_1322_);
lean_closure_set(v___f_1340_, 4, v___x_1339_);
lean_closure_set(v___f_1340_, 5, v_inst_1324_);
lean_closure_set(v___f_1340_, 6, v_addFn_1325_);
lean_closure_set(v___f_1340_, 7, v_natSMulFn_1331_);
lean_closure_set(v___f_1340_, 8, v_toPure_1326_);
lean_closure_set(v___f_1340_, 9, v___x_1316_);
lean_closure_set(v___f_1340_, 10, v___x_1317_);
lean_closure_set(v___f_1340_, 11, v_inst_1327_);
lean_closure_set(v___f_1340_, 12, v_inst_1328_);
lean_closure_set(v___f_1340_, 13, v_inst_1315_);
lean_closure_set(v___f_1340_, 14, v_toBind_1329_);
lean_closure_set(v___f_1340_, 15, v_inst_1330_);
lean_closure_set(v___f_1340_, 16, v_canonExpr_1332_);
lean_closure_set(v___f_1340_, 17, v_synthInstance_x3f_1333_);
v___f_1341_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__9), 2, 1);
lean_closure_set(v___f_1341_, 0, v___f_1340_);
lean_inc_ref(v___f_1341_);
v___f_1342_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__12), 8, 7);
lean_closure_set(v___f_1342_, 0, v_toPure_1326_);
lean_closure_set(v___f_1342_, 1, v_zeroInst_x27_1337_);
lean_closure_set(v___f_1342_, 2, v_toBind_1329_);
lean_closure_set(v___f_1342_, 3, v___f_1341_);
lean_closure_set(v___f_1342_, 4, v___f_1341_);
lean_closure_set(v___f_1342_, 5, v___x_1338_);
lean_closure_set(v___f_1342_, 6, v_inst_1327_);
v___x_1343_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___closed__2));
v___x_1344_ = l_Lean_mkConst(v___x_1343_, v___x_1319_);
v___x_1345_ = l_Lean_Expr_app___override(v___x_1344_, v_type_1320_);
v___x_1346_ = lean_apply_1(v_synthInstance_x3f_1333_, v___x_1345_);
v___x_1347_ = lean_apply_4(v_toBind_1329_, lean_box(0), lean_box(0), v___x_1346_, v___f_1342_);
return v___x_1347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_inst_1348_ = _args[0];
lean_object* v___x_1349_ = _args[1];
lean_object* v___x_1350_ = _args[2];
lean_object* v___x_1351_ = _args[3];
lean_object* v___x_1352_ = _args[4];
lean_object* v_type_1353_ = _args[5];
lean_object* v_monoid_1354_ = _args[6];
lean_object* v_u_1355_ = _args[7];
lean_object* v_integers_1356_ = _args[8];
lean_object* v_inst_1357_ = _args[9];
lean_object* v_addFn_1358_ = _args[10];
lean_object* v_toPure_1359_ = _args[11];
lean_object* v_inst_1360_ = _args[12];
lean_object* v_inst_1361_ = _args[13];
lean_object* v_toBind_1362_ = _args[14];
lean_object* v_inst_1363_ = _args[15];
lean_object* v_natSMulFn_1364_ = _args[16];
_start:
{
uint8_t v_integers_boxed_1365_; lean_object* v_res_1366_; 
v_integers_boxed_1365_ = lean_unbox(v_integers_1356_);
v_res_1366_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10(v_inst_1348_, v___x_1349_, v___x_1350_, v___x_1351_, v___x_1352_, v_type_1353_, v_monoid_1354_, v_u_1355_, v_integers_boxed_1365_, v_inst_1357_, v_addFn_1358_, v_toPure_1359_, v_inst_1360_, v_inst_1361_, v_toBind_1362_, v_inst_1363_, v_natSMulFn_1364_);
return v_res_1366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11(lean_object* v_inst_1368_, lean_object* v___x_1369_, lean_object* v___x_1370_, lean_object* v___x_1371_, lean_object* v___x_1372_, lean_object* v_type_1373_, lean_object* v_monoid_1374_, lean_object* v_u_1375_, uint8_t v_integers_1376_, lean_object* v_inst_1377_, lean_object* v_toPure_1378_, lean_object* v_inst_1379_, lean_object* v_inst_1380_, lean_object* v_toBind_1381_, lean_object* v_inst_1382_, lean_object* v___x_1383_, lean_object* v___y_1384_, lean_object* v_addFn_1385_){
_start:
{
lean_object* v___x_1386_; lean_object* v___f_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; 
v___x_1386_ = lean_box(v_integers_1376_);
lean_inc(v_toBind_1381_);
lean_inc_ref(v_inst_1380_);
lean_inc(v_inst_1379_);
lean_inc(v_u_1375_);
lean_inc_ref_n(v_type_1373_, 2);
lean_inc(v___x_1372_);
lean_inc_ref(v___x_1370_);
lean_inc_ref(v___x_1369_);
lean_inc_ref(v_inst_1368_);
v___f_1387_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_1387_, 0, v_inst_1368_);
lean_closure_set(v___f_1387_, 1, v___x_1369_);
lean_closure_set(v___f_1387_, 2, v___x_1370_);
lean_closure_set(v___f_1387_, 3, v___x_1371_);
lean_closure_set(v___f_1387_, 4, v___x_1372_);
lean_closure_set(v___f_1387_, 5, v_type_1373_);
lean_closure_set(v___f_1387_, 6, v_monoid_1374_);
lean_closure_set(v___f_1387_, 7, v_u_1375_);
lean_closure_set(v___f_1387_, 8, v___x_1386_);
lean_closure_set(v___f_1387_, 9, v_inst_1377_);
lean_closure_set(v___f_1387_, 10, v_addFn_1385_);
lean_closure_set(v___f_1387_, 11, v_toPure_1378_);
lean_closure_set(v___f_1387_, 12, v_inst_1379_);
lean_closure_set(v___f_1387_, 13, v_inst_1380_);
lean_closure_set(v___f_1387_, 14, v_toBind_1381_);
lean_closure_set(v___f_1387_, 15, v_inst_1382_);
v___x_1388_ = l_Lean_Nat_mkType;
v___x_1389_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___closed__0));
v___x_1390_ = l_Lean_Name_mkStr4(v___x_1369_, v___x_1370_, v___x_1383_, v___x_1389_);
v___x_1391_ = l_Lean_mkConst(v___x_1390_, v___x_1372_);
v___x_1392_ = l_Lean_mkAppB(v___x_1391_, v_type_1373_, v___y_1384_);
v___x_1393_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1379_, v_inst_1380_, v_inst_1368_, v_u_1375_, v_type_1373_, v___x_1388_, v___x_1392_);
v___x_1394_ = lean_apply_4(v_toBind_1381_, lean_box(0), lean_box(0), v___x_1393_, v___f_1387_);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_inst_1395_ = _args[0];
lean_object* v___x_1396_ = _args[1];
lean_object* v___x_1397_ = _args[2];
lean_object* v___x_1398_ = _args[3];
lean_object* v___x_1399_ = _args[4];
lean_object* v_type_1400_ = _args[5];
lean_object* v_monoid_1401_ = _args[6];
lean_object* v_u_1402_ = _args[7];
lean_object* v_integers_1403_ = _args[8];
lean_object* v_inst_1404_ = _args[9];
lean_object* v_toPure_1405_ = _args[10];
lean_object* v_inst_1406_ = _args[11];
lean_object* v_inst_1407_ = _args[12];
lean_object* v_toBind_1408_ = _args[13];
lean_object* v_inst_1409_ = _args[14];
lean_object* v___x_1410_ = _args[15];
lean_object* v___y_1411_ = _args[16];
lean_object* v_addFn_1412_ = _args[17];
_start:
{
uint8_t v_integers_boxed_1413_; lean_object* v_res_1414_; 
v_integers_boxed_1413_ = lean_unbox(v_integers_1403_);
v_res_1414_ = l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11(v_inst_1395_, v___x_1396_, v___x_1397_, v___x_1398_, v___x_1399_, v_type_1400_, v_monoid_1401_, v_u_1402_, v_integers_boxed_1413_, v_inst_1404_, v_toPure_1405_, v_inst_1406_, v_inst_1407_, v_toBind_1408_, v_inst_1409_, v___x_1410_, v___y_1411_, v_addFn_1412_);
return v_res_1414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg(lean_object* v_inst_1445_, lean_object* v_inst_1446_, lean_object* v_inst_1447_, lean_object* v_inst_1448_, lean_object* v_type_1449_, lean_object* v_u_1450_, lean_object* v_inst_1451_, uint8_t v_integers_1452_){
_start:
{
lean_object* v_toApplicative_1453_; lean_object* v_toBind_1454_; lean_object* v_toPure_1455_; lean_object* v___y_1457_; 
v_toApplicative_1453_ = lean_ctor_get(v_inst_1447_, 0);
v_toBind_1454_ = lean_ctor_get(v_inst_1447_, 1);
lean_inc(v_toBind_1454_);
v_toPure_1455_ = lean_ctor_get(v_toApplicative_1453_, 1);
if (v_integers_1452_ == 0)
{
lean_inc_ref(v_inst_1451_);
v___y_1457_ = v_inst_1451_;
goto v___jp_1456_;
}
else
{
lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1479_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__13));
v___x_1480_ = lean_box(0);
lean_inc(v_u_1450_);
v___x_1481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1481_, 0, v_u_1450_);
lean_ctor_set(v___x_1481_, 1, v___x_1480_);
v___x_1482_ = l_Lean_mkConst(v___x_1479_, v___x_1481_);
lean_inc_ref(v_inst_1451_);
lean_inc_ref(v_type_1449_);
v___x_1483_ = l_Lean_mkAppB(v___x_1482_, v_type_1449_, v_inst_1451_);
v___y_1457_ = v___x_1483_;
goto v___jp_1456_;
}
v___jp_1456_:
{
lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v_monoid_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___f_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1458_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn___closed__1_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2_));
v___x_1459_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__0));
v___x_1460_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__0));
v___x_1461_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__2));
v___x_1462_ = lean_box(0);
lean_inc_n(v_u_1450_, 2);
v___x_1463_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1463_, 0, v_u_1450_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
lean_inc_ref_n(v___x_1463_, 3);
v___x_1464_ = l_Lean_mkConst(v___x_1461_, v___x_1463_);
lean_inc_ref(v___y_1457_);
lean_inc_ref_n(v_type_1449_, 4);
v_monoid_1465_ = l_Lean_mkAppB(v___x_1464_, v_type_1449_, v___y_1457_);
v___x_1466_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_1467_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_1468_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_1469_ = l_Lean_mkConst(v___x_1468_, v___x_1463_);
v___x_1470_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__9));
v___x_1471_ = lean_box(v_integers_1452_);
lean_inc_ref(v_inst_1446_);
lean_inc(v_toBind_1454_);
lean_inc_ref(v_inst_1447_);
lean_inc(v_inst_1445_);
lean_inc(v_toPure_1455_);
lean_inc_ref(v_monoid_1465_);
lean_inc_ref(v_inst_1448_);
v___f_1472_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__11___boxed), 18, 17);
lean_closure_set(v___f_1472_, 0, v_inst_1448_);
lean_closure_set(v___f_1472_, 1, v___x_1458_);
lean_closure_set(v___f_1472_, 2, v___x_1459_);
lean_closure_set(v___f_1472_, 3, v___x_1470_);
lean_closure_set(v___f_1472_, 4, v___x_1463_);
lean_closure_set(v___f_1472_, 5, v_type_1449_);
lean_closure_set(v___f_1472_, 6, v_monoid_1465_);
lean_closure_set(v___f_1472_, 7, v_u_1450_);
lean_closure_set(v___f_1472_, 8, v___x_1471_);
lean_closure_set(v___f_1472_, 9, v_inst_1451_);
lean_closure_set(v___f_1472_, 10, v_toPure_1455_);
lean_closure_set(v___f_1472_, 11, v_inst_1445_);
lean_closure_set(v___f_1472_, 12, v_inst_1447_);
lean_closure_set(v___f_1472_, 13, v_toBind_1454_);
lean_closure_set(v___f_1472_, 14, v_inst_1446_);
lean_closure_set(v___f_1472_, 15, v___x_1460_);
lean_closure_set(v___f_1472_, 16, v___y_1457_);
v___x_1473_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__11));
v___x_1474_ = l_Lean_mkConst(v___x_1473_, v___x_1463_);
v___x_1475_ = l_Lean_mkAppB(v___x_1474_, v_type_1449_, v_monoid_1465_);
v___x_1476_ = l_Lean_mkAppB(v___x_1469_, v_type_1449_, v___x_1475_);
v___x_1477_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1445_, v_inst_1446_, v_inst_1447_, v_inst_1448_, v_type_1449_, v_u_1450_, v___x_1466_, v___x_1467_, v___x_1476_);
v___x_1478_ = lean_apply_4(v_toBind_1454_, lean_box(0), lean_box(0), v___x_1477_, v___f_1472_);
return v___x_1478_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___redArg___boxed(lean_object* v_inst_1484_, lean_object* v_inst_1485_, lean_object* v_inst_1486_, lean_object* v_inst_1487_, lean_object* v_type_1488_, lean_object* v_u_1489_, lean_object* v_inst_1490_, lean_object* v_integers_1491_){
_start:
{
uint8_t v_integers_boxed_1492_; lean_object* v_res_1493_; 
v_integers_boxed_1492_ = lean_unbox(v_integers_1491_);
v_res_1493_ = l_Lean_Meta_Sym_Arith_mkModule___redArg(v_inst_1484_, v_inst_1485_, v_inst_1486_, v_inst_1487_, v_type_1488_, v_u_1489_, v_inst_1490_, v_integers_boxed_1492_);
return v_res_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule(lean_object* v_m_1494_, lean_object* v_inst_1495_, lean_object* v_inst_1496_, lean_object* v_inst_1497_, lean_object* v_inst_1498_, lean_object* v_type_1499_, lean_object* v_u_1500_, lean_object* v_inst_1501_, uint8_t v_integers_1502_){
_start:
{
lean_object* v___x_1503_; 
v___x_1503_ = l_Lean_Meta_Sym_Arith_mkModule___redArg(v_inst_1495_, v_inst_1496_, v_inst_1497_, v_inst_1498_, v_type_1499_, v_u_1500_, v_inst_1501_, v_integers_1502_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___boxed(lean_object* v_m_1504_, lean_object* v_inst_1505_, lean_object* v_inst_1506_, lean_object* v_inst_1507_, lean_object* v_inst_1508_, lean_object* v_type_1509_, lean_object* v_u_1510_, lean_object* v_inst_1511_, lean_object* v_integers_1512_){
_start:
{
uint8_t v_integers_boxed_1513_; lean_object* v_res_1514_; 
v_integers_boxed_1513_ = lean_unbox(v_integers_1512_);
v_res_1514_ = l_Lean_Meta_Sym_Arith_mkModule(v_m_1504_, v_inst_1505_, v_inst_1506_, v_inst_1507_, v_inst_1508_, v_type_1509_, v_u_1510_, v_inst_1511_, v_integers_boxed_1513_);
return v_res_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__0(lean_object* v_fn_1515_, lean_object* v_s_1516_){
_start:
{
lean_object* v_id_1517_; lean_object* v_type_1518_; lean_object* v_u_1519_; lean_object* v_ringInst_1520_; lean_object* v_semiringInst_1521_; lean_object* v_charInst_x3f_1522_; uint8_t v_symbolicChar_1523_; lean_object* v_addFn_x3f_1524_; lean_object* v_mulFn_x3f_1525_; lean_object* v_subFn_x3f_1526_; lean_object* v_negFn_x3f_1527_; lean_object* v_powFn_x3f_1528_; lean_object* v_intCastFn_x3f_1529_; lean_object* v_natCastFn_x3f_1530_; lean_object* v_intSMulFn_x3f_1531_; lean_object* v_one_x3f_1532_; lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1540_; 
v_id_1517_ = lean_ctor_get(v_s_1516_, 0);
v_type_1518_ = lean_ctor_get(v_s_1516_, 1);
v_u_1519_ = lean_ctor_get(v_s_1516_, 2);
v_ringInst_1520_ = lean_ctor_get(v_s_1516_, 3);
v_semiringInst_1521_ = lean_ctor_get(v_s_1516_, 4);
v_charInst_x3f_1522_ = lean_ctor_get(v_s_1516_, 5);
v_symbolicChar_1523_ = lean_ctor_get_uint8(v_s_1516_, sizeof(void*)*16);
v_addFn_x3f_1524_ = lean_ctor_get(v_s_1516_, 6);
v_mulFn_x3f_1525_ = lean_ctor_get(v_s_1516_, 7);
v_subFn_x3f_1526_ = lean_ctor_get(v_s_1516_, 8);
v_negFn_x3f_1527_ = lean_ctor_get(v_s_1516_, 9);
v_powFn_x3f_1528_ = lean_ctor_get(v_s_1516_, 10);
v_intCastFn_x3f_1529_ = lean_ctor_get(v_s_1516_, 11);
v_natCastFn_x3f_1530_ = lean_ctor_get(v_s_1516_, 12);
v_intSMulFn_x3f_1531_ = lean_ctor_get(v_s_1516_, 14);
v_one_x3f_1532_ = lean_ctor_get(v_s_1516_, 15);
v_isSharedCheck_1540_ = !lean_is_exclusive(v_s_1516_);
if (v_isSharedCheck_1540_ == 0)
{
lean_object* v_unused_1541_; 
v_unused_1541_ = lean_ctor_get(v_s_1516_, 13);
lean_dec(v_unused_1541_);
v___x_1534_ = v_s_1516_;
v_isShared_1535_ = v_isSharedCheck_1540_;
goto v_resetjp_1533_;
}
else
{
lean_inc(v_one_x3f_1532_);
lean_inc(v_intSMulFn_x3f_1531_);
lean_inc(v_natCastFn_x3f_1530_);
lean_inc(v_intCastFn_x3f_1529_);
lean_inc(v_powFn_x3f_1528_);
lean_inc(v_negFn_x3f_1527_);
lean_inc(v_subFn_x3f_1526_);
lean_inc(v_mulFn_x3f_1525_);
lean_inc(v_addFn_x3f_1524_);
lean_inc(v_charInst_x3f_1522_);
lean_inc(v_semiringInst_1521_);
lean_inc(v_ringInst_1520_);
lean_inc(v_u_1519_);
lean_inc(v_type_1518_);
lean_inc(v_id_1517_);
lean_dec(v_s_1516_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1540_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v___x_1536_; lean_object* v___x_1538_; 
v___x_1536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1536_, 0, v_fn_1515_);
if (v_isShared_1535_ == 0)
{
lean_ctor_set(v___x_1534_, 13, v___x_1536_);
v___x_1538_ = v___x_1534_;
goto v_reusejp_1537_;
}
else
{
lean_object* v_reuseFailAlloc_1539_; 
v_reuseFailAlloc_1539_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1539_, 0, v_id_1517_);
lean_ctor_set(v_reuseFailAlloc_1539_, 1, v_type_1518_);
lean_ctor_set(v_reuseFailAlloc_1539_, 2, v_u_1519_);
lean_ctor_set(v_reuseFailAlloc_1539_, 3, v_ringInst_1520_);
lean_ctor_set(v_reuseFailAlloc_1539_, 4, v_semiringInst_1521_);
lean_ctor_set(v_reuseFailAlloc_1539_, 5, v_charInst_x3f_1522_);
lean_ctor_set(v_reuseFailAlloc_1539_, 6, v_addFn_x3f_1524_);
lean_ctor_set(v_reuseFailAlloc_1539_, 7, v_mulFn_x3f_1525_);
lean_ctor_set(v_reuseFailAlloc_1539_, 8, v_subFn_x3f_1526_);
lean_ctor_set(v_reuseFailAlloc_1539_, 9, v_negFn_x3f_1527_);
lean_ctor_set(v_reuseFailAlloc_1539_, 10, v_powFn_x3f_1528_);
lean_ctor_set(v_reuseFailAlloc_1539_, 11, v_intCastFn_x3f_1529_);
lean_ctor_set(v_reuseFailAlloc_1539_, 12, v_natCastFn_x3f_1530_);
lean_ctor_set(v_reuseFailAlloc_1539_, 13, v___x_1536_);
lean_ctor_set(v_reuseFailAlloc_1539_, 14, v_intSMulFn_x3f_1531_);
lean_ctor_set(v_reuseFailAlloc_1539_, 15, v_one_x3f_1532_);
lean_ctor_set_uint8(v_reuseFailAlloc_1539_, sizeof(void*)*16, v_symbolicChar_1523_);
v___x_1538_ = v_reuseFailAlloc_1539_;
goto v_reusejp_1537_;
}
v_reusejp_1537_:
{
return v___x_1538_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1(lean_object* v_toPure_1542_, lean_object* v_fn_1543_, lean_object* v_____r_1544_){
_start:
{
lean_object* v___x_1545_; 
v___x_1545_ = lean_apply_2(v_toPure_1542_, lean_box(0), v_fn_1543_);
return v___x_1545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__2(lean_object* v_toPure_1546_, lean_object* v_modifyRing_1547_, lean_object* v_toBind_1548_, lean_object* v_fn_1549_){
_start:
{
lean_object* v___f_1550_; lean_object* v___f_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
lean_inc_ref(v_fn_1549_);
v___f_1550_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1550_, 0, v_fn_1549_);
v___f_1551_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1551_, 0, v_toPure_1546_);
lean_closure_set(v___f_1551_, 1, v_fn_1549_);
v___x_1552_ = lean_apply_1(v_modifyRing_1547_, v___f_1550_);
v___x_1553_ = lean_apply_4(v_toBind_1548_, lean_box(0), lean_box(0), v___x_1552_, v___f_1551_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3(lean_object* v_toPure_1559_, lean_object* v_inst_1560_, lean_object* v_inst_1561_, lean_object* v_inst_1562_, lean_object* v_toBind_1563_, lean_object* v___f_1564_, lean_object* v_ring_1565_){
_start:
{
lean_object* v_natSMulFn_x3f_1566_; 
v_natSMulFn_x3f_1566_ = lean_ctor_get(v_ring_1565_, 13);
if (lean_obj_tag(v_natSMulFn_x3f_1566_) == 1)
{
lean_object* v_val_1567_; lean_object* v___x_1568_; 
lean_inc_ref(v_natSMulFn_x3f_1566_);
lean_dec_ref(v_ring_1565_);
lean_dec(v___f_1564_);
lean_dec(v_toBind_1563_);
lean_dec_ref(v_inst_1562_);
lean_dec_ref(v_inst_1561_);
lean_dec(v_inst_1560_);
v_val_1567_ = lean_ctor_get(v_natSMulFn_x3f_1566_, 0);
lean_inc(v_val_1567_);
lean_dec_ref_known(v_natSMulFn_x3f_1566_, 1);
v___x_1568_ = lean_apply_2(v_toPure_1559_, lean_box(0), v_val_1567_);
return v___x_1568_;
}
else
{
lean_object* v_type_1569_; lean_object* v_u_1570_; lean_object* v_semiringInst_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; 
lean_dec(v_toPure_1559_);
v_type_1569_ = lean_ctor_get(v_ring_1565_, 1);
lean_inc_ref_n(v_type_1569_, 2);
v_u_1570_ = lean_ctor_get(v_ring_1565_, 2);
lean_inc_n(v_u_1570_, 2);
v_semiringInst_1571_ = lean_ctor_get(v_ring_1565_, 4);
lean_inc_ref(v_semiringInst_1571_);
lean_dec_ref(v_ring_1565_);
v___x_1572_ = l_Lean_Nat_mkType;
v___x_1573_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0));
v___x_1574_ = lean_box(0);
v___x_1575_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1575_, 0, v_u_1570_);
lean_ctor_set(v___x_1575_, 1, v___x_1574_);
v___x_1576_ = l_Lean_mkConst(v___x_1573_, v___x_1575_);
v___x_1577_ = l_Lean_mkAppB(v___x_1576_, v_type_1569_, v_semiringInst_1571_);
v___x_1578_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1560_, v_inst_1561_, v_inst_1562_, v_u_1570_, v_type_1569_, v___x_1572_, v___x_1577_);
v___x_1579_ = lean_apply_4(v_toBind_1563_, lean_box(0), lean_box(0), v___x_1578_, v___f_1564_);
return v___x_1579_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg(lean_object* v_inst_1580_, lean_object* v_inst_1581_, lean_object* v_inst_1582_, lean_object* v_inst_1583_){
_start:
{
lean_object* v_toApplicative_1584_; lean_object* v_toBind_1585_; lean_object* v_getRing_1586_; lean_object* v_modifyRing_1587_; lean_object* v_toPure_1588_; lean_object* v___f_1589_; lean_object* v___f_1590_; lean_object* v___x_1591_; 
v_toApplicative_1584_ = lean_ctor_get(v_inst_1581_, 0);
v_toBind_1585_ = lean_ctor_get(v_inst_1581_, 1);
lean_inc_n(v_toBind_1585_, 3);
v_getRing_1586_ = lean_ctor_get(v_inst_1583_, 0);
lean_inc(v_getRing_1586_);
v_modifyRing_1587_ = lean_ctor_get(v_inst_1583_, 1);
lean_inc(v_modifyRing_1587_);
lean_dec_ref(v_inst_1583_);
v_toPure_1588_ = lean_ctor_get(v_toApplicative_1584_, 1);
lean_inc_n(v_toPure_1588_, 2);
v___f_1589_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1589_, 0, v_toPure_1588_);
lean_closure_set(v___f_1589_, 1, v_modifyRing_1587_);
lean_closure_set(v___f_1589_, 2, v_toBind_1585_);
v___f_1590_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3), 7, 6);
lean_closure_set(v___f_1590_, 0, v_toPure_1588_);
lean_closure_set(v___f_1590_, 1, v_inst_1580_);
lean_closure_set(v___f_1590_, 2, v_inst_1581_);
lean_closure_set(v___f_1590_, 3, v_inst_1582_);
lean_closure_set(v___f_1590_, 4, v_toBind_1585_);
lean_closure_set(v___f_1590_, 5, v___f_1589_);
v___x_1591_ = lean_apply_4(v_toBind_1585_, lean_box(0), lean_box(0), v_getRing_1586_, v___f_1590_);
return v___x_1591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn(lean_object* v_m_1592_, lean_object* v_inst_1593_, lean_object* v_inst_1594_, lean_object* v_inst_1595_, lean_object* v_inst_1596_){
_start:
{
lean_object* v___x_1597_; 
v___x_1597_ = l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg(v_inst_1593_, v_inst_1594_, v_inst_1595_, v_inst_1596_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__0(lean_object* v_fn_1598_, lean_object* v_s_1599_){
_start:
{
lean_object* v_id_1600_; lean_object* v_type_1601_; lean_object* v_u_1602_; lean_object* v_ringInst_1603_; lean_object* v_semiringInst_1604_; lean_object* v_charInst_x3f_1605_; uint8_t v_symbolicChar_1606_; lean_object* v_addFn_x3f_1607_; lean_object* v_mulFn_x3f_1608_; lean_object* v_subFn_x3f_1609_; lean_object* v_negFn_x3f_1610_; lean_object* v_powFn_x3f_1611_; lean_object* v_intCastFn_x3f_1612_; lean_object* v_natCastFn_x3f_1613_; lean_object* v_natSMulFn_x3f_1614_; lean_object* v_one_x3f_1615_; lean_object* v___x_1617_; uint8_t v_isShared_1618_; uint8_t v_isSharedCheck_1623_; 
v_id_1600_ = lean_ctor_get(v_s_1599_, 0);
v_type_1601_ = lean_ctor_get(v_s_1599_, 1);
v_u_1602_ = lean_ctor_get(v_s_1599_, 2);
v_ringInst_1603_ = lean_ctor_get(v_s_1599_, 3);
v_semiringInst_1604_ = lean_ctor_get(v_s_1599_, 4);
v_charInst_x3f_1605_ = lean_ctor_get(v_s_1599_, 5);
v_symbolicChar_1606_ = lean_ctor_get_uint8(v_s_1599_, sizeof(void*)*16);
v_addFn_x3f_1607_ = lean_ctor_get(v_s_1599_, 6);
v_mulFn_x3f_1608_ = lean_ctor_get(v_s_1599_, 7);
v_subFn_x3f_1609_ = lean_ctor_get(v_s_1599_, 8);
v_negFn_x3f_1610_ = lean_ctor_get(v_s_1599_, 9);
v_powFn_x3f_1611_ = lean_ctor_get(v_s_1599_, 10);
v_intCastFn_x3f_1612_ = lean_ctor_get(v_s_1599_, 11);
v_natCastFn_x3f_1613_ = lean_ctor_get(v_s_1599_, 12);
v_natSMulFn_x3f_1614_ = lean_ctor_get(v_s_1599_, 13);
v_one_x3f_1615_ = lean_ctor_get(v_s_1599_, 15);
v_isSharedCheck_1623_ = !lean_is_exclusive(v_s_1599_);
if (v_isSharedCheck_1623_ == 0)
{
lean_object* v_unused_1624_; 
v_unused_1624_ = lean_ctor_get(v_s_1599_, 14);
lean_dec(v_unused_1624_);
v___x_1617_ = v_s_1599_;
v_isShared_1618_ = v_isSharedCheck_1623_;
goto v_resetjp_1616_;
}
else
{
lean_inc(v_one_x3f_1615_);
lean_inc(v_natSMulFn_x3f_1614_);
lean_inc(v_natCastFn_x3f_1613_);
lean_inc(v_intCastFn_x3f_1612_);
lean_inc(v_powFn_x3f_1611_);
lean_inc(v_negFn_x3f_1610_);
lean_inc(v_subFn_x3f_1609_);
lean_inc(v_mulFn_x3f_1608_);
lean_inc(v_addFn_x3f_1607_);
lean_inc(v_charInst_x3f_1605_);
lean_inc(v_semiringInst_1604_);
lean_inc(v_ringInst_1603_);
lean_inc(v_u_1602_);
lean_inc(v_type_1601_);
lean_inc(v_id_1600_);
lean_dec(v_s_1599_);
v___x_1617_ = lean_box(0);
v_isShared_1618_ = v_isSharedCheck_1623_;
goto v_resetjp_1616_;
}
v_resetjp_1616_:
{
lean_object* v___x_1619_; lean_object* v___x_1621_; 
v___x_1619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1619_, 0, v_fn_1598_);
if (v_isShared_1618_ == 0)
{
lean_ctor_set(v___x_1617_, 14, v___x_1619_);
v___x_1621_ = v___x_1617_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v_id_1600_);
lean_ctor_set(v_reuseFailAlloc_1622_, 1, v_type_1601_);
lean_ctor_set(v_reuseFailAlloc_1622_, 2, v_u_1602_);
lean_ctor_set(v_reuseFailAlloc_1622_, 3, v_ringInst_1603_);
lean_ctor_set(v_reuseFailAlloc_1622_, 4, v_semiringInst_1604_);
lean_ctor_set(v_reuseFailAlloc_1622_, 5, v_charInst_x3f_1605_);
lean_ctor_set(v_reuseFailAlloc_1622_, 6, v_addFn_x3f_1607_);
lean_ctor_set(v_reuseFailAlloc_1622_, 7, v_mulFn_x3f_1608_);
lean_ctor_set(v_reuseFailAlloc_1622_, 8, v_subFn_x3f_1609_);
lean_ctor_set(v_reuseFailAlloc_1622_, 9, v_negFn_x3f_1610_);
lean_ctor_set(v_reuseFailAlloc_1622_, 10, v_powFn_x3f_1611_);
lean_ctor_set(v_reuseFailAlloc_1622_, 11, v_intCastFn_x3f_1612_);
lean_ctor_set(v_reuseFailAlloc_1622_, 12, v_natCastFn_x3f_1613_);
lean_ctor_set(v_reuseFailAlloc_1622_, 13, v_natSMulFn_x3f_1614_);
lean_ctor_set(v_reuseFailAlloc_1622_, 14, v___x_1619_);
lean_ctor_set(v_reuseFailAlloc_1622_, 15, v_one_x3f_1615_);
lean_ctor_set_uint8(v_reuseFailAlloc_1622_, sizeof(void*)*16, v_symbolicChar_1606_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
return v___x_1621_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__2(lean_object* v_toPure_1625_, lean_object* v_modifyRing_1626_, lean_object* v_toBind_1627_, lean_object* v_fn_1628_){
_start:
{
lean_object* v___f_1629_; lean_object* v___f_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
lean_inc_ref(v_fn_1628_);
v___f_1629_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1629_, 0, v_fn_1628_);
v___f_1630_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1630_, 0, v_toPure_1625_);
lean_closure_set(v___f_1630_, 1, v_fn_1628_);
v___x_1631_ = lean_apply_1(v_modifyRing_1626_, v___f_1629_);
v___x_1632_ = lean_apply_4(v_toBind_1627_, lean_box(0), lean_box(0), v___x_1631_, v___f_1630_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1(lean_object* v_toPure_1639_, lean_object* v_inst_1640_, lean_object* v_inst_1641_, lean_object* v_inst_1642_, lean_object* v_toBind_1643_, lean_object* v___f_1644_, lean_object* v_ring_1645_){
_start:
{
lean_object* v_intSMulFn_x3f_1646_; 
v_intSMulFn_x3f_1646_ = lean_ctor_get(v_ring_1645_, 14);
if (lean_obj_tag(v_intSMulFn_x3f_1646_) == 1)
{
lean_object* v_val_1647_; lean_object* v___x_1648_; 
lean_inc_ref(v_intSMulFn_x3f_1646_);
lean_dec_ref(v_ring_1645_);
lean_dec(v___f_1644_);
lean_dec(v_toBind_1643_);
lean_dec_ref(v_inst_1642_);
lean_dec_ref(v_inst_1641_);
lean_dec(v_inst_1640_);
v_val_1647_ = lean_ctor_get(v_intSMulFn_x3f_1646_, 0);
lean_inc(v_val_1647_);
lean_dec_ref_known(v_intSMulFn_x3f_1646_, 1);
v___x_1648_ = lean_apply_2(v_toPure_1639_, lean_box(0), v_val_1647_);
return v___x_1648_;
}
else
{
lean_object* v_type_1649_; lean_object* v_u_1650_; lean_object* v_ringInst_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
lean_dec(v_toPure_1639_);
v_type_1649_ = lean_ctor_get(v_ring_1645_, 1);
lean_inc_ref_n(v_type_1649_, 2);
v_u_1650_ = lean_ctor_get(v_ring_1645_, 2);
lean_inc_n(v_u_1650_, 2);
v_ringInst_1651_ = lean_ctor_get(v_ring_1645_, 3);
lean_inc_ref(v_ringInst_1651_);
lean_dec_ref(v_ring_1645_);
v___x_1652_ = l_Lean_Int_mkType;
v___x_1653_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1___closed__1));
v___x_1654_ = lean_box(0);
v___x_1655_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1655_, 0, v_u_1650_);
lean_ctor_set(v___x_1655_, 1, v___x_1654_);
v___x_1656_ = l_Lean_mkConst(v___x_1653_, v___x_1655_);
v___x_1657_ = l_Lean_mkAppB(v___x_1656_, v_type_1649_, v_ringInst_1651_);
v___x_1658_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_1640_, v_inst_1641_, v_inst_1642_, v_u_1650_, v_type_1649_, v___x_1652_, v___x_1657_);
v___x_1659_ = lean_apply_4(v_toBind_1643_, lean_box(0), lean_box(0), v___x_1658_, v___f_1644_);
return v___x_1659_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg(lean_object* v_inst_1660_, lean_object* v_inst_1661_, lean_object* v_inst_1662_, lean_object* v_inst_1663_){
_start:
{
lean_object* v_toApplicative_1664_; lean_object* v_toBind_1665_; lean_object* v_getRing_1666_; lean_object* v_modifyRing_1667_; lean_object* v_toPure_1668_; lean_object* v___f_1669_; lean_object* v___f_1670_; lean_object* v___x_1671_; 
v_toApplicative_1664_ = lean_ctor_get(v_inst_1661_, 0);
v_toBind_1665_ = lean_ctor_get(v_inst_1661_, 1);
lean_inc_n(v_toBind_1665_, 3);
v_getRing_1666_ = lean_ctor_get(v_inst_1663_, 0);
lean_inc(v_getRing_1666_);
v_modifyRing_1667_ = lean_ctor_get(v_inst_1663_, 1);
lean_inc(v_modifyRing_1667_);
lean_dec_ref(v_inst_1663_);
v_toPure_1668_ = lean_ctor_get(v_toApplicative_1664_, 1);
lean_inc_n(v_toPure_1668_, 2);
v___f_1669_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1669_, 0, v_toPure_1668_);
lean_closure_set(v___f_1669_, 1, v_modifyRing_1667_);
lean_closure_set(v___f_1669_, 2, v_toBind_1665_);
v___f_1670_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg___lam__1), 7, 6);
lean_closure_set(v___f_1670_, 0, v_toPure_1668_);
lean_closure_set(v___f_1670_, 1, v_inst_1660_);
lean_closure_set(v___f_1670_, 2, v_inst_1661_);
lean_closure_set(v___f_1670_, 3, v_inst_1662_);
lean_closure_set(v___f_1670_, 4, v_toBind_1665_);
lean_closure_set(v___f_1670_, 5, v___f_1669_);
v___x_1671_ = lean_apply_4(v_toBind_1665_, lean_box(0), lean_box(0), v_getRing_1666_, v___f_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntSMulFn(lean_object* v_m_1672_, lean_object* v_inst_1673_, lean_object* v_inst_1674_, lean_object* v_inst_1675_, lean_object* v_inst_1676_){
_start:
{
lean_object* v___x_1677_; 
v___x_1677_ = l_Lean_Meta_Sym_Arith_getIntSMulFn___redArg(v_inst_1673_, v_inst_1674_, v_inst_1675_, v_inst_1676_);
return v___x_1677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__0(lean_object* v_addFn_1678_, lean_object* v_s_1679_){
_start:
{
lean_object* v_id_1680_; lean_object* v_type_1681_; lean_object* v_u_1682_; lean_object* v_ringInst_1683_; lean_object* v_semiringInst_1684_; lean_object* v_charInst_x3f_1685_; uint8_t v_symbolicChar_1686_; lean_object* v_mulFn_x3f_1687_; lean_object* v_subFn_x3f_1688_; lean_object* v_negFn_x3f_1689_; lean_object* v_powFn_x3f_1690_; lean_object* v_intCastFn_x3f_1691_; lean_object* v_natCastFn_x3f_1692_; lean_object* v_natSMulFn_x3f_1693_; lean_object* v_intSMulFn_x3f_1694_; lean_object* v_one_x3f_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1703_; 
v_id_1680_ = lean_ctor_get(v_s_1679_, 0);
v_type_1681_ = lean_ctor_get(v_s_1679_, 1);
v_u_1682_ = lean_ctor_get(v_s_1679_, 2);
v_ringInst_1683_ = lean_ctor_get(v_s_1679_, 3);
v_semiringInst_1684_ = lean_ctor_get(v_s_1679_, 4);
v_charInst_x3f_1685_ = lean_ctor_get(v_s_1679_, 5);
v_symbolicChar_1686_ = lean_ctor_get_uint8(v_s_1679_, sizeof(void*)*16);
v_mulFn_x3f_1687_ = lean_ctor_get(v_s_1679_, 7);
v_subFn_x3f_1688_ = lean_ctor_get(v_s_1679_, 8);
v_negFn_x3f_1689_ = lean_ctor_get(v_s_1679_, 9);
v_powFn_x3f_1690_ = lean_ctor_get(v_s_1679_, 10);
v_intCastFn_x3f_1691_ = lean_ctor_get(v_s_1679_, 11);
v_natCastFn_x3f_1692_ = lean_ctor_get(v_s_1679_, 12);
v_natSMulFn_x3f_1693_ = lean_ctor_get(v_s_1679_, 13);
v_intSMulFn_x3f_1694_ = lean_ctor_get(v_s_1679_, 14);
v_one_x3f_1695_ = lean_ctor_get(v_s_1679_, 15);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_s_1679_);
if (v_isSharedCheck_1703_ == 0)
{
lean_object* v_unused_1704_; 
v_unused_1704_ = lean_ctor_get(v_s_1679_, 6);
lean_dec(v_unused_1704_);
v___x_1697_ = v_s_1679_;
v_isShared_1698_ = v_isSharedCheck_1703_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_one_x3f_1695_);
lean_inc(v_intSMulFn_x3f_1694_);
lean_inc(v_natSMulFn_x3f_1693_);
lean_inc(v_natCastFn_x3f_1692_);
lean_inc(v_intCastFn_x3f_1691_);
lean_inc(v_powFn_x3f_1690_);
lean_inc(v_negFn_x3f_1689_);
lean_inc(v_subFn_x3f_1688_);
lean_inc(v_mulFn_x3f_1687_);
lean_inc(v_charInst_x3f_1685_);
lean_inc(v_semiringInst_1684_);
lean_inc(v_ringInst_1683_);
lean_inc(v_u_1682_);
lean_inc(v_type_1681_);
lean_inc(v_id_1680_);
lean_dec(v_s_1679_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1703_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1699_; lean_object* v___x_1701_; 
v___x_1699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1699_, 0, v_addFn_1678_);
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 6, v___x_1699_);
v___x_1701_ = v___x_1697_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_id_1680_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_type_1681_);
lean_ctor_set(v_reuseFailAlloc_1702_, 2, v_u_1682_);
lean_ctor_set(v_reuseFailAlloc_1702_, 3, v_ringInst_1683_);
lean_ctor_set(v_reuseFailAlloc_1702_, 4, v_semiringInst_1684_);
lean_ctor_set(v_reuseFailAlloc_1702_, 5, v_charInst_x3f_1685_);
lean_ctor_set(v_reuseFailAlloc_1702_, 6, v___x_1699_);
lean_ctor_set(v_reuseFailAlloc_1702_, 7, v_mulFn_x3f_1687_);
lean_ctor_set(v_reuseFailAlloc_1702_, 8, v_subFn_x3f_1688_);
lean_ctor_set(v_reuseFailAlloc_1702_, 9, v_negFn_x3f_1689_);
lean_ctor_set(v_reuseFailAlloc_1702_, 10, v_powFn_x3f_1690_);
lean_ctor_set(v_reuseFailAlloc_1702_, 11, v_intCastFn_x3f_1691_);
lean_ctor_set(v_reuseFailAlloc_1702_, 12, v_natCastFn_x3f_1692_);
lean_ctor_set(v_reuseFailAlloc_1702_, 13, v_natSMulFn_x3f_1693_);
lean_ctor_set(v_reuseFailAlloc_1702_, 14, v_intSMulFn_x3f_1694_);
lean_ctor_set(v_reuseFailAlloc_1702_, 15, v_one_x3f_1695_);
lean_ctor_set_uint8(v_reuseFailAlloc_1702_, sizeof(void*)*16, v_symbolicChar_1686_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1(lean_object* v_toPure_1705_, lean_object* v_addFn_1706_, lean_object* v_____r_1707_){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = lean_apply_2(v_toPure_1705_, lean_box(0), v_addFn_1706_);
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__2(lean_object* v_toPure_1709_, lean_object* v_modifyRing_1710_, lean_object* v_toBind_1711_, lean_object* v_addFn_1712_){
_start:
{
lean_object* v___f_1713_; lean_object* v___f_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; 
lean_inc_ref(v_addFn_1712_);
v___f_1713_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1713_, 0, v_addFn_1712_);
v___f_1714_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1714_, 0, v_toPure_1709_);
lean_closure_set(v___f_1714_, 1, v_addFn_1712_);
v___x_1715_ = lean_apply_1(v_modifyRing_1710_, v___f_1713_);
v___x_1716_ = lean_apply_4(v_toBind_1711_, lean_box(0), lean_box(0), v___x_1715_, v___f_1714_);
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3(lean_object* v_toPure_1722_, lean_object* v_inst_1723_, lean_object* v_inst_1724_, lean_object* v_inst_1725_, lean_object* v_inst_1726_, lean_object* v_toBind_1727_, lean_object* v___f_1728_, lean_object* v_ring_1729_){
_start:
{
lean_object* v_addFn_x3f_1730_; 
v_addFn_x3f_1730_ = lean_ctor_get(v_ring_1729_, 6);
if (lean_obj_tag(v_addFn_x3f_1730_) == 1)
{
lean_object* v_val_1731_; lean_object* v___x_1732_; 
lean_inc_ref(v_addFn_x3f_1730_);
lean_dec_ref(v_ring_1729_);
lean_dec(v___f_1728_);
lean_dec(v_toBind_1727_);
lean_dec_ref(v_inst_1726_);
lean_dec_ref(v_inst_1725_);
lean_dec_ref(v_inst_1724_);
lean_dec(v_inst_1723_);
v_val_1731_ = lean_ctor_get(v_addFn_x3f_1730_, 0);
lean_inc(v_val_1731_);
lean_dec_ref_known(v_addFn_x3f_1730_, 1);
v___x_1732_ = lean_apply_2(v_toPure_1722_, lean_box(0), v_val_1731_);
return v___x_1732_;
}
else
{
lean_object* v_type_1733_; lean_object* v_u_1734_; lean_object* v_semiringInst_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v_expectedInst_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; 
lean_dec(v_toPure_1722_);
v_type_1733_ = lean_ctor_get(v_ring_1729_, 1);
lean_inc_ref_n(v_type_1733_, 3);
v_u_1734_ = lean_ctor_get(v_ring_1729_, 2);
lean_inc_n(v_u_1734_, 2);
v_semiringInst_1735_ = lean_ctor_get(v_ring_1729_, 4);
lean_inc_ref(v_semiringInst_1735_);
lean_dec_ref(v_ring_1729_);
v___x_1736_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_1737_ = lean_box(0);
v___x_1738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1738_, 0, v_u_1734_);
lean_ctor_set(v___x_1738_, 1, v___x_1737_);
lean_inc_ref(v___x_1738_);
v___x_1739_ = l_Lean_mkConst(v___x_1736_, v___x_1738_);
v___x_1740_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0));
v___x_1741_ = l_Lean_mkConst(v___x_1740_, v___x_1738_);
v___x_1742_ = l_Lean_mkAppB(v___x_1741_, v_type_1733_, v_semiringInst_1735_);
v_expectedInst_1743_ = l_Lean_mkAppB(v___x_1739_, v_type_1733_, v___x_1742_);
v___x_1744_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_1745_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_1746_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1723_, v_inst_1724_, v_inst_1725_, v_inst_1726_, v_type_1733_, v_u_1734_, v___x_1744_, v___x_1745_, v_expectedInst_1743_);
v___x_1747_ = lean_apply_4(v_toBind_1727_, lean_box(0), lean_box(0), v___x_1746_, v___f_1728_);
return v___x_1747_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn___redArg(lean_object* v_inst_1748_, lean_object* v_inst_1749_, lean_object* v_inst_1750_, lean_object* v_inst_1751_, lean_object* v_inst_1752_){
_start:
{
lean_object* v_toApplicative_1753_; lean_object* v_toBind_1754_; lean_object* v_getRing_1755_; lean_object* v_modifyRing_1756_; lean_object* v_toPure_1757_; lean_object* v___f_1758_; lean_object* v___f_1759_; lean_object* v___x_1760_; 
v_toApplicative_1753_ = lean_ctor_get(v_inst_1750_, 0);
v_toBind_1754_ = lean_ctor_get(v_inst_1750_, 1);
lean_inc_n(v_toBind_1754_, 3);
v_getRing_1755_ = lean_ctor_get(v_inst_1752_, 0);
lean_inc(v_getRing_1755_);
v_modifyRing_1756_ = lean_ctor_get(v_inst_1752_, 1);
lean_inc(v_modifyRing_1756_);
lean_dec_ref(v_inst_1752_);
v_toPure_1757_ = lean_ctor_get(v_toApplicative_1753_, 1);
lean_inc_n(v_toPure_1757_, 2);
v___f_1758_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1758_, 0, v_toPure_1757_);
lean_closure_set(v___f_1758_, 1, v_modifyRing_1756_);
lean_closure_set(v___f_1758_, 2, v_toBind_1754_);
v___f_1759_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1759_, 0, v_toPure_1757_);
lean_closure_set(v___f_1759_, 1, v_inst_1748_);
lean_closure_set(v___f_1759_, 2, v_inst_1749_);
lean_closure_set(v___f_1759_, 3, v_inst_1750_);
lean_closure_set(v___f_1759_, 4, v_inst_1751_);
lean_closure_set(v___f_1759_, 5, v_toBind_1754_);
lean_closure_set(v___f_1759_, 6, v___f_1758_);
v___x_1760_ = lean_apply_4(v_toBind_1754_, lean_box(0), lean_box(0), v_getRing_1755_, v___f_1759_);
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn(lean_object* v_m_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_, lean_object* v_inst_1764_, lean_object* v_inst_1765_, lean_object* v_inst_1766_){
_start:
{
lean_object* v___x_1767_; 
v___x_1767_ = l_Lean_Meta_Sym_Arith_getAddFn___redArg(v_inst_1762_, v_inst_1763_, v_inst_1764_, v_inst_1765_, v_inst_1766_);
return v___x_1767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__0(lean_object* v_mulFn_1768_, lean_object* v_s_1769_){
_start:
{
lean_object* v_id_1770_; lean_object* v_type_1771_; lean_object* v_u_1772_; lean_object* v_ringInst_1773_; lean_object* v_semiringInst_1774_; lean_object* v_charInst_x3f_1775_; uint8_t v_symbolicChar_1776_; lean_object* v_addFn_x3f_1777_; lean_object* v_subFn_x3f_1778_; lean_object* v_negFn_x3f_1779_; lean_object* v_powFn_x3f_1780_; lean_object* v_intCastFn_x3f_1781_; lean_object* v_natCastFn_x3f_1782_; lean_object* v_natSMulFn_x3f_1783_; lean_object* v_intSMulFn_x3f_1784_; lean_object* v_one_x3f_1785_; lean_object* v___x_1787_; uint8_t v_isShared_1788_; uint8_t v_isSharedCheck_1793_; 
v_id_1770_ = lean_ctor_get(v_s_1769_, 0);
v_type_1771_ = lean_ctor_get(v_s_1769_, 1);
v_u_1772_ = lean_ctor_get(v_s_1769_, 2);
v_ringInst_1773_ = lean_ctor_get(v_s_1769_, 3);
v_semiringInst_1774_ = lean_ctor_get(v_s_1769_, 4);
v_charInst_x3f_1775_ = lean_ctor_get(v_s_1769_, 5);
v_symbolicChar_1776_ = lean_ctor_get_uint8(v_s_1769_, sizeof(void*)*16);
v_addFn_x3f_1777_ = lean_ctor_get(v_s_1769_, 6);
v_subFn_x3f_1778_ = lean_ctor_get(v_s_1769_, 8);
v_negFn_x3f_1779_ = lean_ctor_get(v_s_1769_, 9);
v_powFn_x3f_1780_ = lean_ctor_get(v_s_1769_, 10);
v_intCastFn_x3f_1781_ = lean_ctor_get(v_s_1769_, 11);
v_natCastFn_x3f_1782_ = lean_ctor_get(v_s_1769_, 12);
v_natSMulFn_x3f_1783_ = lean_ctor_get(v_s_1769_, 13);
v_intSMulFn_x3f_1784_ = lean_ctor_get(v_s_1769_, 14);
v_one_x3f_1785_ = lean_ctor_get(v_s_1769_, 15);
v_isSharedCheck_1793_ = !lean_is_exclusive(v_s_1769_);
if (v_isSharedCheck_1793_ == 0)
{
lean_object* v_unused_1794_; 
v_unused_1794_ = lean_ctor_get(v_s_1769_, 7);
lean_dec(v_unused_1794_);
v___x_1787_ = v_s_1769_;
v_isShared_1788_ = v_isSharedCheck_1793_;
goto v_resetjp_1786_;
}
else
{
lean_inc(v_one_x3f_1785_);
lean_inc(v_intSMulFn_x3f_1784_);
lean_inc(v_natSMulFn_x3f_1783_);
lean_inc(v_natCastFn_x3f_1782_);
lean_inc(v_intCastFn_x3f_1781_);
lean_inc(v_powFn_x3f_1780_);
lean_inc(v_negFn_x3f_1779_);
lean_inc(v_subFn_x3f_1778_);
lean_inc(v_addFn_x3f_1777_);
lean_inc(v_charInst_x3f_1775_);
lean_inc(v_semiringInst_1774_);
lean_inc(v_ringInst_1773_);
lean_inc(v_u_1772_);
lean_inc(v_type_1771_);
lean_inc(v_id_1770_);
lean_dec(v_s_1769_);
v___x_1787_ = lean_box(0);
v_isShared_1788_ = v_isSharedCheck_1793_;
goto v_resetjp_1786_;
}
v_resetjp_1786_:
{
lean_object* v___x_1789_; lean_object* v___x_1791_; 
v___x_1789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1789_, 0, v_mulFn_1768_);
if (v_isShared_1788_ == 0)
{
lean_ctor_set(v___x_1787_, 7, v___x_1789_);
v___x_1791_ = v___x_1787_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v_id_1770_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v_type_1771_);
lean_ctor_set(v_reuseFailAlloc_1792_, 2, v_u_1772_);
lean_ctor_set(v_reuseFailAlloc_1792_, 3, v_ringInst_1773_);
lean_ctor_set(v_reuseFailAlloc_1792_, 4, v_semiringInst_1774_);
lean_ctor_set(v_reuseFailAlloc_1792_, 5, v_charInst_x3f_1775_);
lean_ctor_set(v_reuseFailAlloc_1792_, 6, v_addFn_x3f_1777_);
lean_ctor_set(v_reuseFailAlloc_1792_, 7, v___x_1789_);
lean_ctor_set(v_reuseFailAlloc_1792_, 8, v_subFn_x3f_1778_);
lean_ctor_set(v_reuseFailAlloc_1792_, 9, v_negFn_x3f_1779_);
lean_ctor_set(v_reuseFailAlloc_1792_, 10, v_powFn_x3f_1780_);
lean_ctor_set(v_reuseFailAlloc_1792_, 11, v_intCastFn_x3f_1781_);
lean_ctor_set(v_reuseFailAlloc_1792_, 12, v_natCastFn_x3f_1782_);
lean_ctor_set(v_reuseFailAlloc_1792_, 13, v_natSMulFn_x3f_1783_);
lean_ctor_set(v_reuseFailAlloc_1792_, 14, v_intSMulFn_x3f_1784_);
lean_ctor_set(v_reuseFailAlloc_1792_, 15, v_one_x3f_1785_);
lean_ctor_set_uint8(v_reuseFailAlloc_1792_, sizeof(void*)*16, v_symbolicChar_1776_);
v___x_1791_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
return v___x_1791_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1(lean_object* v_toPure_1795_, lean_object* v_mulFn_1796_, lean_object* v_____r_1797_){
_start:
{
lean_object* v___x_1798_; 
v___x_1798_ = lean_apply_2(v_toPure_1795_, lean_box(0), v_mulFn_1796_);
return v___x_1798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__2(lean_object* v_toPure_1799_, lean_object* v_modifyRing_1800_, lean_object* v_toBind_1801_, lean_object* v_mulFn_1802_){
_start:
{
lean_object* v___f_1803_; lean_object* v___f_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; 
lean_inc_ref(v_mulFn_1802_);
v___f_1803_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1803_, 0, v_mulFn_1802_);
v___f_1804_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1804_, 0, v_toPure_1799_);
lean_closure_set(v___f_1804_, 1, v_mulFn_1802_);
v___x_1805_ = lean_apply_1(v_modifyRing_1800_, v___f_1803_);
v___x_1806_ = lean_apply_4(v_toBind_1801_, lean_box(0), lean_box(0), v___x_1805_, v___f_1804_);
return v___x_1806_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3(lean_object* v_toPure_1823_, lean_object* v_inst_1824_, lean_object* v_inst_1825_, lean_object* v_inst_1826_, lean_object* v_inst_1827_, lean_object* v_toBind_1828_, lean_object* v___f_1829_, lean_object* v_ring_1830_){
_start:
{
lean_object* v_mulFn_x3f_1831_; 
v_mulFn_x3f_1831_ = lean_ctor_get(v_ring_1830_, 7);
if (lean_obj_tag(v_mulFn_x3f_1831_) == 1)
{
lean_object* v_val_1832_; lean_object* v___x_1833_; 
lean_inc_ref(v_mulFn_x3f_1831_);
lean_dec_ref(v_ring_1830_);
lean_dec(v___f_1829_);
lean_dec(v_toBind_1828_);
lean_dec_ref(v_inst_1827_);
lean_dec_ref(v_inst_1826_);
lean_dec_ref(v_inst_1825_);
lean_dec(v_inst_1824_);
v_val_1832_ = lean_ctor_get(v_mulFn_x3f_1831_, 0);
lean_inc(v_val_1832_);
lean_dec_ref_known(v_mulFn_x3f_1831_, 1);
v___x_1833_ = lean_apply_2(v_toPure_1823_, lean_box(0), v_val_1832_);
return v___x_1833_;
}
else
{
lean_object* v_type_1834_; lean_object* v_u_1835_; lean_object* v_semiringInst_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v_expectedInst_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; 
lean_dec(v_toPure_1823_);
v_type_1834_ = lean_ctor_get(v_ring_1830_, 1);
lean_inc_ref_n(v_type_1834_, 3);
v_u_1835_ = lean_ctor_get(v_ring_1830_, 2);
lean_inc_n(v_u_1835_, 2);
v_semiringInst_1836_ = lean_ctor_get(v_ring_1830_, 4);
lean_inc_ref(v_semiringInst_1836_);
lean_dec_ref(v_ring_1830_);
v___x_1837_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1));
v___x_1838_ = lean_box(0);
v___x_1839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1839_, 0, v_u_1835_);
lean_ctor_set(v___x_1839_, 1, v___x_1838_);
lean_inc_ref(v___x_1839_);
v___x_1840_ = l_Lean_mkConst(v___x_1837_, v___x_1839_);
v___x_1841_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3));
v___x_1842_ = l_Lean_mkConst(v___x_1841_, v___x_1839_);
v___x_1843_ = l_Lean_mkAppB(v___x_1842_, v_type_1834_, v_semiringInst_1836_);
v_expectedInst_1844_ = l_Lean_mkAppB(v___x_1840_, v_type_1834_, v___x_1843_);
v___x_1845_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5));
v___x_1846_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7));
v___x_1847_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1824_, v_inst_1825_, v_inst_1826_, v_inst_1827_, v_type_1834_, v_u_1835_, v___x_1845_, v___x_1846_, v_expectedInst_1844_);
v___x_1848_ = lean_apply_4(v_toBind_1828_, lean_box(0), lean_box(0), v___x_1847_, v___f_1829_);
return v___x_1848_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn___redArg(lean_object* v_inst_1849_, lean_object* v_inst_1850_, lean_object* v_inst_1851_, lean_object* v_inst_1852_, lean_object* v_inst_1853_){
_start:
{
lean_object* v_toApplicative_1854_; lean_object* v_toBind_1855_; lean_object* v_getRing_1856_; lean_object* v_modifyRing_1857_; lean_object* v_toPure_1858_; lean_object* v___f_1859_; lean_object* v___f_1860_; lean_object* v___x_1861_; 
v_toApplicative_1854_ = lean_ctor_get(v_inst_1851_, 0);
v_toBind_1855_ = lean_ctor_get(v_inst_1851_, 1);
lean_inc_n(v_toBind_1855_, 3);
v_getRing_1856_ = lean_ctor_get(v_inst_1853_, 0);
lean_inc(v_getRing_1856_);
v_modifyRing_1857_ = lean_ctor_get(v_inst_1853_, 1);
lean_inc(v_modifyRing_1857_);
lean_dec_ref(v_inst_1853_);
v_toPure_1858_ = lean_ctor_get(v_toApplicative_1854_, 1);
lean_inc_n(v_toPure_1858_, 2);
v___f_1859_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1859_, 0, v_toPure_1858_);
lean_closure_set(v___f_1859_, 1, v_modifyRing_1857_);
lean_closure_set(v___f_1859_, 2, v_toBind_1855_);
v___f_1860_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1860_, 0, v_toPure_1858_);
lean_closure_set(v___f_1860_, 1, v_inst_1849_);
lean_closure_set(v___f_1860_, 2, v_inst_1850_);
lean_closure_set(v___f_1860_, 3, v_inst_1851_);
lean_closure_set(v___f_1860_, 4, v_inst_1852_);
lean_closure_set(v___f_1860_, 5, v_toBind_1855_);
lean_closure_set(v___f_1860_, 6, v___f_1859_);
v___x_1861_ = lean_apply_4(v_toBind_1855_, lean_box(0), lean_box(0), v_getRing_1856_, v___f_1860_);
return v___x_1861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn(lean_object* v_m_1862_, lean_object* v_inst_1863_, lean_object* v_inst_1864_, lean_object* v_inst_1865_, lean_object* v_inst_1866_, lean_object* v_inst_1867_){
_start:
{
lean_object* v___x_1868_; 
v___x_1868_ = l_Lean_Meta_Sym_Arith_getMulFn___redArg(v_inst_1863_, v_inst_1864_, v_inst_1865_, v_inst_1866_, v_inst_1867_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__0(lean_object* v_subFn_1869_, lean_object* v_s_1870_){
_start:
{
lean_object* v_id_1871_; lean_object* v_type_1872_; lean_object* v_u_1873_; lean_object* v_ringInst_1874_; lean_object* v_semiringInst_1875_; lean_object* v_charInst_x3f_1876_; uint8_t v_symbolicChar_1877_; lean_object* v_addFn_x3f_1878_; lean_object* v_mulFn_x3f_1879_; lean_object* v_negFn_x3f_1880_; lean_object* v_powFn_x3f_1881_; lean_object* v_intCastFn_x3f_1882_; lean_object* v_natCastFn_x3f_1883_; lean_object* v_natSMulFn_x3f_1884_; lean_object* v_intSMulFn_x3f_1885_; lean_object* v_one_x3f_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1894_; 
v_id_1871_ = lean_ctor_get(v_s_1870_, 0);
v_type_1872_ = lean_ctor_get(v_s_1870_, 1);
v_u_1873_ = lean_ctor_get(v_s_1870_, 2);
v_ringInst_1874_ = lean_ctor_get(v_s_1870_, 3);
v_semiringInst_1875_ = lean_ctor_get(v_s_1870_, 4);
v_charInst_x3f_1876_ = lean_ctor_get(v_s_1870_, 5);
v_symbolicChar_1877_ = lean_ctor_get_uint8(v_s_1870_, sizeof(void*)*16);
v_addFn_x3f_1878_ = lean_ctor_get(v_s_1870_, 6);
v_mulFn_x3f_1879_ = lean_ctor_get(v_s_1870_, 7);
v_negFn_x3f_1880_ = lean_ctor_get(v_s_1870_, 9);
v_powFn_x3f_1881_ = lean_ctor_get(v_s_1870_, 10);
v_intCastFn_x3f_1882_ = lean_ctor_get(v_s_1870_, 11);
v_natCastFn_x3f_1883_ = lean_ctor_get(v_s_1870_, 12);
v_natSMulFn_x3f_1884_ = lean_ctor_get(v_s_1870_, 13);
v_intSMulFn_x3f_1885_ = lean_ctor_get(v_s_1870_, 14);
v_one_x3f_1886_ = lean_ctor_get(v_s_1870_, 15);
v_isSharedCheck_1894_ = !lean_is_exclusive(v_s_1870_);
if (v_isSharedCheck_1894_ == 0)
{
lean_object* v_unused_1895_; 
v_unused_1895_ = lean_ctor_get(v_s_1870_, 8);
lean_dec(v_unused_1895_);
v___x_1888_ = v_s_1870_;
v_isShared_1889_ = v_isSharedCheck_1894_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_one_x3f_1886_);
lean_inc(v_intSMulFn_x3f_1885_);
lean_inc(v_natSMulFn_x3f_1884_);
lean_inc(v_natCastFn_x3f_1883_);
lean_inc(v_intCastFn_x3f_1882_);
lean_inc(v_powFn_x3f_1881_);
lean_inc(v_negFn_x3f_1880_);
lean_inc(v_mulFn_x3f_1879_);
lean_inc(v_addFn_x3f_1878_);
lean_inc(v_charInst_x3f_1876_);
lean_inc(v_semiringInst_1875_);
lean_inc(v_ringInst_1874_);
lean_inc(v_u_1873_);
lean_inc(v_type_1872_);
lean_inc(v_id_1871_);
lean_dec(v_s_1870_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1894_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___x_1890_; lean_object* v___x_1892_; 
v___x_1890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1890_, 0, v_subFn_1869_);
if (v_isShared_1889_ == 0)
{
lean_ctor_set(v___x_1888_, 8, v___x_1890_);
v___x_1892_ = v___x_1888_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v_id_1871_);
lean_ctor_set(v_reuseFailAlloc_1893_, 1, v_type_1872_);
lean_ctor_set(v_reuseFailAlloc_1893_, 2, v_u_1873_);
lean_ctor_set(v_reuseFailAlloc_1893_, 3, v_ringInst_1874_);
lean_ctor_set(v_reuseFailAlloc_1893_, 4, v_semiringInst_1875_);
lean_ctor_set(v_reuseFailAlloc_1893_, 5, v_charInst_x3f_1876_);
lean_ctor_set(v_reuseFailAlloc_1893_, 6, v_addFn_x3f_1878_);
lean_ctor_set(v_reuseFailAlloc_1893_, 7, v_mulFn_x3f_1879_);
lean_ctor_set(v_reuseFailAlloc_1893_, 8, v___x_1890_);
lean_ctor_set(v_reuseFailAlloc_1893_, 9, v_negFn_x3f_1880_);
lean_ctor_set(v_reuseFailAlloc_1893_, 10, v_powFn_x3f_1881_);
lean_ctor_set(v_reuseFailAlloc_1893_, 11, v_intCastFn_x3f_1882_);
lean_ctor_set(v_reuseFailAlloc_1893_, 12, v_natCastFn_x3f_1883_);
lean_ctor_set(v_reuseFailAlloc_1893_, 13, v_natSMulFn_x3f_1884_);
lean_ctor_set(v_reuseFailAlloc_1893_, 14, v_intSMulFn_x3f_1885_);
lean_ctor_set(v_reuseFailAlloc_1893_, 15, v_one_x3f_1886_);
lean_ctor_set_uint8(v_reuseFailAlloc_1893_, sizeof(void*)*16, v_symbolicChar_1877_);
v___x_1892_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
return v___x_1892_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__1(lean_object* v_toPure_1896_, lean_object* v_subFn_1897_, lean_object* v_____r_1898_){
_start:
{
lean_object* v___x_1899_; 
v___x_1899_ = lean_apply_2(v_toPure_1896_, lean_box(0), v_subFn_1897_);
return v___x_1899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__2(lean_object* v_toPure_1900_, lean_object* v_modifyRing_1901_, lean_object* v_toBind_1902_, lean_object* v_subFn_1903_){
_start:
{
lean_object* v___f_1904_; lean_object* v___f_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
lean_inc_ref(v_subFn_1903_);
v___f_1904_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1904_, 0, v_subFn_1903_);
v___f_1905_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1905_, 0, v_toPure_1900_);
lean_closure_set(v___f_1905_, 1, v_subFn_1903_);
v___x_1906_ = lean_apply_1(v_modifyRing_1901_, v___f_1904_);
v___x_1907_ = lean_apply_4(v_toBind_1902_, lean_box(0), lean_box(0), v___x_1906_, v___f_1905_);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3(lean_object* v_toPure_1913_, lean_object* v_inst_1914_, lean_object* v_inst_1915_, lean_object* v_inst_1916_, lean_object* v_inst_1917_, lean_object* v_toBind_1918_, lean_object* v___f_1919_, lean_object* v_ring_1920_){
_start:
{
lean_object* v_subFn_x3f_1921_; 
v_subFn_x3f_1921_ = lean_ctor_get(v_ring_1920_, 8);
if (lean_obj_tag(v_subFn_x3f_1921_) == 1)
{
lean_object* v_val_1922_; lean_object* v___x_1923_; 
lean_inc_ref(v_subFn_x3f_1921_);
lean_dec_ref(v_ring_1920_);
lean_dec(v___f_1919_);
lean_dec(v_toBind_1918_);
lean_dec_ref(v_inst_1917_);
lean_dec_ref(v_inst_1916_);
lean_dec_ref(v_inst_1915_);
lean_dec(v_inst_1914_);
v_val_1922_ = lean_ctor_get(v_subFn_x3f_1921_, 0);
lean_inc(v_val_1922_);
lean_dec_ref_known(v_subFn_x3f_1921_, 1);
v___x_1923_ = lean_apply_2(v_toPure_1913_, lean_box(0), v_val_1922_);
return v___x_1923_;
}
else
{
lean_object* v_type_1924_; lean_object* v_u_1925_; lean_object* v_ringInst_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v_expectedInst_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; 
lean_dec(v_toPure_1913_);
v_type_1924_ = lean_ctor_get(v_ring_1920_, 1);
lean_inc_ref_n(v_type_1924_, 3);
v_u_1925_ = lean_ctor_get(v_ring_1920_, 2);
lean_inc_n(v_u_1925_, 2);
v_ringInst_1926_ = lean_ctor_get(v_ring_1920_, 3);
lean_inc_ref(v_ringInst_1926_);
lean_dec_ref(v_ring_1920_);
v___x_1927_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__7));
v___x_1928_ = lean_box(0);
v___x_1929_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1929_, 0, v_u_1925_);
lean_ctor_set(v___x_1929_, 1, v___x_1928_);
lean_inc_ref(v___x_1929_);
v___x_1930_ = l_Lean_mkConst(v___x_1927_, v___x_1929_);
v___x_1931_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3___closed__0));
v___x_1932_ = l_Lean_mkConst(v___x_1931_, v___x_1929_);
v___x_1933_ = l_Lean_mkAppB(v___x_1932_, v_type_1924_, v_ringInst_1926_);
v_expectedInst_1934_ = l_Lean_mkAppB(v___x_1930_, v_type_1924_, v___x_1933_);
v___x_1935_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__3));
v___x_1936_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__3___closed__5));
v___x_1937_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_1914_, v_inst_1915_, v_inst_1916_, v_inst_1917_, v_type_1924_, v_u_1925_, v___x_1935_, v___x_1936_, v_expectedInst_1934_);
v___x_1938_ = lean_apply_4(v_toBind_1918_, lean_box(0), lean_box(0), v___x_1937_, v___f_1919_);
return v___x_1938_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn___redArg(lean_object* v_inst_1939_, lean_object* v_inst_1940_, lean_object* v_inst_1941_, lean_object* v_inst_1942_, lean_object* v_inst_1943_){
_start:
{
lean_object* v_toApplicative_1944_; lean_object* v_toBind_1945_; lean_object* v_getRing_1946_; lean_object* v_modifyRing_1947_; lean_object* v_toPure_1948_; lean_object* v___f_1949_; lean_object* v___f_1950_; lean_object* v___x_1951_; 
v_toApplicative_1944_ = lean_ctor_get(v_inst_1941_, 0);
v_toBind_1945_ = lean_ctor_get(v_inst_1941_, 1);
lean_inc_n(v_toBind_1945_, 3);
v_getRing_1946_ = lean_ctor_get(v_inst_1943_, 0);
lean_inc(v_getRing_1946_);
v_modifyRing_1947_ = lean_ctor_get(v_inst_1943_, 1);
lean_inc(v_modifyRing_1947_);
lean_dec_ref(v_inst_1943_);
v_toPure_1948_ = lean_ctor_get(v_toApplicative_1944_, 1);
lean_inc_n(v_toPure_1948_, 2);
v___f_1949_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1949_, 0, v_toPure_1948_);
lean_closure_set(v___f_1949_, 1, v_modifyRing_1947_);
lean_closure_set(v___f_1949_, 2, v_toBind_1945_);
v___f_1950_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getSubFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_1950_, 0, v_toPure_1948_);
lean_closure_set(v___f_1950_, 1, v_inst_1939_);
lean_closure_set(v___f_1950_, 2, v_inst_1940_);
lean_closure_set(v___f_1950_, 3, v_inst_1941_);
lean_closure_set(v___f_1950_, 4, v_inst_1942_);
lean_closure_set(v___f_1950_, 5, v_toBind_1945_);
lean_closure_set(v___f_1950_, 6, v___f_1949_);
v___x_1951_ = lean_apply_4(v_toBind_1945_, lean_box(0), lean_box(0), v_getRing_1946_, v___f_1950_);
return v___x_1951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getSubFn(lean_object* v_m_1952_, lean_object* v_inst_1953_, lean_object* v_inst_1954_, lean_object* v_inst_1955_, lean_object* v_inst_1956_, lean_object* v_inst_1957_){
_start:
{
lean_object* v___x_1958_; 
v___x_1958_ = l_Lean_Meta_Sym_Arith_getSubFn___redArg(v_inst_1953_, v_inst_1954_, v_inst_1955_, v_inst_1956_, v_inst_1957_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__0(lean_object* v_negFn_1959_, lean_object* v_s_1960_){
_start:
{
lean_object* v_id_1961_; lean_object* v_type_1962_; lean_object* v_u_1963_; lean_object* v_ringInst_1964_; lean_object* v_semiringInst_1965_; lean_object* v_charInst_x3f_1966_; uint8_t v_symbolicChar_1967_; lean_object* v_addFn_x3f_1968_; lean_object* v_mulFn_x3f_1969_; lean_object* v_subFn_x3f_1970_; lean_object* v_powFn_x3f_1971_; lean_object* v_intCastFn_x3f_1972_; lean_object* v_natCastFn_x3f_1973_; lean_object* v_natSMulFn_x3f_1974_; lean_object* v_intSMulFn_x3f_1975_; lean_object* v_one_x3f_1976_; lean_object* v___x_1978_; uint8_t v_isShared_1979_; uint8_t v_isSharedCheck_1984_; 
v_id_1961_ = lean_ctor_get(v_s_1960_, 0);
v_type_1962_ = lean_ctor_get(v_s_1960_, 1);
v_u_1963_ = lean_ctor_get(v_s_1960_, 2);
v_ringInst_1964_ = lean_ctor_get(v_s_1960_, 3);
v_semiringInst_1965_ = lean_ctor_get(v_s_1960_, 4);
v_charInst_x3f_1966_ = lean_ctor_get(v_s_1960_, 5);
v_symbolicChar_1967_ = lean_ctor_get_uint8(v_s_1960_, sizeof(void*)*16);
v_addFn_x3f_1968_ = lean_ctor_get(v_s_1960_, 6);
v_mulFn_x3f_1969_ = lean_ctor_get(v_s_1960_, 7);
v_subFn_x3f_1970_ = lean_ctor_get(v_s_1960_, 8);
v_powFn_x3f_1971_ = lean_ctor_get(v_s_1960_, 10);
v_intCastFn_x3f_1972_ = lean_ctor_get(v_s_1960_, 11);
v_natCastFn_x3f_1973_ = lean_ctor_get(v_s_1960_, 12);
v_natSMulFn_x3f_1974_ = lean_ctor_get(v_s_1960_, 13);
v_intSMulFn_x3f_1975_ = lean_ctor_get(v_s_1960_, 14);
v_one_x3f_1976_ = lean_ctor_get(v_s_1960_, 15);
v_isSharedCheck_1984_ = !lean_is_exclusive(v_s_1960_);
if (v_isSharedCheck_1984_ == 0)
{
lean_object* v_unused_1985_; 
v_unused_1985_ = lean_ctor_get(v_s_1960_, 9);
lean_dec(v_unused_1985_);
v___x_1978_ = v_s_1960_;
v_isShared_1979_ = v_isSharedCheck_1984_;
goto v_resetjp_1977_;
}
else
{
lean_inc(v_one_x3f_1976_);
lean_inc(v_intSMulFn_x3f_1975_);
lean_inc(v_natSMulFn_x3f_1974_);
lean_inc(v_natCastFn_x3f_1973_);
lean_inc(v_intCastFn_x3f_1972_);
lean_inc(v_powFn_x3f_1971_);
lean_inc(v_subFn_x3f_1970_);
lean_inc(v_mulFn_x3f_1969_);
lean_inc(v_addFn_x3f_1968_);
lean_inc(v_charInst_x3f_1966_);
lean_inc(v_semiringInst_1965_);
lean_inc(v_ringInst_1964_);
lean_inc(v_u_1963_);
lean_inc(v_type_1962_);
lean_inc(v_id_1961_);
lean_dec(v_s_1960_);
v___x_1978_ = lean_box(0);
v_isShared_1979_ = v_isSharedCheck_1984_;
goto v_resetjp_1977_;
}
v_resetjp_1977_:
{
lean_object* v___x_1980_; lean_object* v___x_1982_; 
v___x_1980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1980_, 0, v_negFn_1959_);
if (v_isShared_1979_ == 0)
{
lean_ctor_set(v___x_1978_, 9, v___x_1980_);
v___x_1982_ = v___x_1978_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v_id_1961_);
lean_ctor_set(v_reuseFailAlloc_1983_, 1, v_type_1962_);
lean_ctor_set(v_reuseFailAlloc_1983_, 2, v_u_1963_);
lean_ctor_set(v_reuseFailAlloc_1983_, 3, v_ringInst_1964_);
lean_ctor_set(v_reuseFailAlloc_1983_, 4, v_semiringInst_1965_);
lean_ctor_set(v_reuseFailAlloc_1983_, 5, v_charInst_x3f_1966_);
lean_ctor_set(v_reuseFailAlloc_1983_, 6, v_addFn_x3f_1968_);
lean_ctor_set(v_reuseFailAlloc_1983_, 7, v_mulFn_x3f_1969_);
lean_ctor_set(v_reuseFailAlloc_1983_, 8, v_subFn_x3f_1970_);
lean_ctor_set(v_reuseFailAlloc_1983_, 9, v___x_1980_);
lean_ctor_set(v_reuseFailAlloc_1983_, 10, v_powFn_x3f_1971_);
lean_ctor_set(v_reuseFailAlloc_1983_, 11, v_intCastFn_x3f_1972_);
lean_ctor_set(v_reuseFailAlloc_1983_, 12, v_natCastFn_x3f_1973_);
lean_ctor_set(v_reuseFailAlloc_1983_, 13, v_natSMulFn_x3f_1974_);
lean_ctor_set(v_reuseFailAlloc_1983_, 14, v_intSMulFn_x3f_1975_);
lean_ctor_set(v_reuseFailAlloc_1983_, 15, v_one_x3f_1976_);
lean_ctor_set_uint8(v_reuseFailAlloc_1983_, sizeof(void*)*16, v_symbolicChar_1967_);
v___x_1982_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
return v___x_1982_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__1(lean_object* v_toPure_1986_, lean_object* v_negFn_1987_, lean_object* v_____r_1988_){
_start:
{
lean_object* v___x_1989_; 
v___x_1989_ = lean_apply_2(v_toPure_1986_, lean_box(0), v_negFn_1987_);
return v___x_1989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__2(lean_object* v_toPure_1990_, lean_object* v_modifyRing_1991_, lean_object* v_toBind_1992_, lean_object* v_negFn_1993_){
_start:
{
lean_object* v___f_1994_; lean_object* v___f_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; 
lean_inc_ref(v_negFn_1993_);
v___f_1994_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1994_, 0, v_negFn_1993_);
v___f_1995_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1995_, 0, v_toPure_1990_);
lean_closure_set(v___f_1995_, 1, v_negFn_1993_);
v___x_1996_ = lean_apply_1(v_modifyRing_1991_, v___f_1994_);
v___x_1997_ = lean_apply_4(v_toBind_1992_, lean_box(0), lean_box(0), v___x_1996_, v___f_1995_);
return v___x_1997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3(lean_object* v_toPure_2003_, lean_object* v_inst_2004_, lean_object* v_inst_2005_, lean_object* v_inst_2006_, lean_object* v_inst_2007_, lean_object* v_toBind_2008_, lean_object* v___f_2009_, lean_object* v_ring_2010_){
_start:
{
lean_object* v_negFn_x3f_2011_; 
v_negFn_x3f_2011_ = lean_ctor_get(v_ring_2010_, 9);
if (lean_obj_tag(v_negFn_x3f_2011_) == 1)
{
lean_object* v_val_2012_; lean_object* v___x_2013_; 
lean_inc_ref(v_negFn_x3f_2011_);
lean_dec_ref(v_ring_2010_);
lean_dec(v___f_2009_);
lean_dec(v_toBind_2008_);
lean_dec_ref(v_inst_2007_);
lean_dec_ref(v_inst_2006_);
lean_dec_ref(v_inst_2005_);
lean_dec(v_inst_2004_);
v_val_2012_ = lean_ctor_get(v_negFn_x3f_2011_, 0);
lean_inc(v_val_2012_);
lean_dec_ref_known(v_negFn_x3f_2011_, 1);
v___x_2013_ = lean_apply_2(v_toPure_2003_, lean_box(0), v_val_2012_);
return v___x_2013_;
}
else
{
lean_object* v_type_2014_; lean_object* v_u_2015_; lean_object* v_ringInst_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v_expectedInst_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; 
lean_dec(v_toPure_2003_);
v_type_2014_ = lean_ctor_get(v_ring_2010_, 1);
lean_inc_ref_n(v_type_2014_, 2);
v_u_2015_ = lean_ctor_get(v_ring_2010_, 2);
lean_inc_n(v_u_2015_, 2);
v_ringInst_2016_ = lean_ctor_get(v_ring_2010_, 3);
lean_inc_ref(v_ringInst_2016_);
lean_dec_ref(v_ring_2010_);
v___x_2017_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3___closed__0));
v___x_2018_ = lean_box(0);
v___x_2019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2019_, 0, v_u_2015_);
lean_ctor_set(v___x_2019_, 1, v___x_2018_);
v___x_2020_ = l_Lean_mkConst(v___x_2017_, v___x_2019_);
v_expectedInst_2021_ = l_Lean_mkAppB(v___x_2020_, v_type_2014_, v_ringInst_2016_);
v___x_2022_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__1));
v___x_2023_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___lam__2___closed__3));
v___x_2024_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_2004_, v_inst_2005_, v_inst_2006_, v_inst_2007_, v_type_2014_, v_u_2015_, v___x_2022_, v___x_2023_, v_expectedInst_2021_);
v___x_2025_ = lean_apply_4(v_toBind_2008_, lean_box(0), lean_box(0), v___x_2024_, v___f_2009_);
return v___x_2025_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn___redArg(lean_object* v_inst_2026_, lean_object* v_inst_2027_, lean_object* v_inst_2028_, lean_object* v_inst_2029_, lean_object* v_inst_2030_){
_start:
{
lean_object* v_toApplicative_2031_; lean_object* v_toBind_2032_; lean_object* v_getRing_2033_; lean_object* v_modifyRing_2034_; lean_object* v_toPure_2035_; lean_object* v___f_2036_; lean_object* v___f_2037_; lean_object* v___x_2038_; 
v_toApplicative_2031_ = lean_ctor_get(v_inst_2028_, 0);
v_toBind_2032_ = lean_ctor_get(v_inst_2028_, 1);
lean_inc_n(v_toBind_2032_, 3);
v_getRing_2033_ = lean_ctor_get(v_inst_2030_, 0);
lean_inc(v_getRing_2033_);
v_modifyRing_2034_ = lean_ctor_get(v_inst_2030_, 1);
lean_inc(v_modifyRing_2034_);
lean_dec_ref(v_inst_2030_);
v_toPure_2035_ = lean_ctor_get(v_toApplicative_2031_, 1);
lean_inc_n(v_toPure_2035_, 2);
v___f_2036_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2036_, 0, v_toPure_2035_);
lean_closure_set(v___f_2036_, 1, v_modifyRing_2034_);
lean_closure_set(v___f_2036_, 2, v_toBind_2032_);
v___f_2037_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNegFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2037_, 0, v_toPure_2035_);
lean_closure_set(v___f_2037_, 1, v_inst_2026_);
lean_closure_set(v___f_2037_, 2, v_inst_2027_);
lean_closure_set(v___f_2037_, 3, v_inst_2028_);
lean_closure_set(v___f_2037_, 4, v_inst_2029_);
lean_closure_set(v___f_2037_, 5, v_toBind_2032_);
lean_closure_set(v___f_2037_, 6, v___f_2036_);
v___x_2038_ = lean_apply_4(v_toBind_2032_, lean_box(0), lean_box(0), v_getRing_2033_, v___f_2037_);
return v___x_2038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNegFn(lean_object* v_m_2039_, lean_object* v_inst_2040_, lean_object* v_inst_2041_, lean_object* v_inst_2042_, lean_object* v_inst_2043_, lean_object* v_inst_2044_){
_start:
{
lean_object* v___x_2045_; 
v___x_2045_ = l_Lean_Meta_Sym_Arith_getNegFn___redArg(v_inst_2040_, v_inst_2041_, v_inst_2042_, v_inst_2043_, v_inst_2044_);
return v___x_2045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__0(lean_object* v_powFn_2046_, lean_object* v_s_2047_){
_start:
{
lean_object* v_id_2048_; lean_object* v_type_2049_; lean_object* v_u_2050_; lean_object* v_ringInst_2051_; lean_object* v_semiringInst_2052_; lean_object* v_charInst_x3f_2053_; uint8_t v_symbolicChar_2054_; lean_object* v_addFn_x3f_2055_; lean_object* v_mulFn_x3f_2056_; lean_object* v_subFn_x3f_2057_; lean_object* v_negFn_x3f_2058_; lean_object* v_intCastFn_x3f_2059_; lean_object* v_natCastFn_x3f_2060_; lean_object* v_natSMulFn_x3f_2061_; lean_object* v_intSMulFn_x3f_2062_; lean_object* v_one_x3f_2063_; lean_object* v___x_2065_; uint8_t v_isShared_2066_; uint8_t v_isSharedCheck_2071_; 
v_id_2048_ = lean_ctor_get(v_s_2047_, 0);
v_type_2049_ = lean_ctor_get(v_s_2047_, 1);
v_u_2050_ = lean_ctor_get(v_s_2047_, 2);
v_ringInst_2051_ = lean_ctor_get(v_s_2047_, 3);
v_semiringInst_2052_ = lean_ctor_get(v_s_2047_, 4);
v_charInst_x3f_2053_ = lean_ctor_get(v_s_2047_, 5);
v_symbolicChar_2054_ = lean_ctor_get_uint8(v_s_2047_, sizeof(void*)*16);
v_addFn_x3f_2055_ = lean_ctor_get(v_s_2047_, 6);
v_mulFn_x3f_2056_ = lean_ctor_get(v_s_2047_, 7);
v_subFn_x3f_2057_ = lean_ctor_get(v_s_2047_, 8);
v_negFn_x3f_2058_ = lean_ctor_get(v_s_2047_, 9);
v_intCastFn_x3f_2059_ = lean_ctor_get(v_s_2047_, 11);
v_natCastFn_x3f_2060_ = lean_ctor_get(v_s_2047_, 12);
v_natSMulFn_x3f_2061_ = lean_ctor_get(v_s_2047_, 13);
v_intSMulFn_x3f_2062_ = lean_ctor_get(v_s_2047_, 14);
v_one_x3f_2063_ = lean_ctor_get(v_s_2047_, 15);
v_isSharedCheck_2071_ = !lean_is_exclusive(v_s_2047_);
if (v_isSharedCheck_2071_ == 0)
{
lean_object* v_unused_2072_; 
v_unused_2072_ = lean_ctor_get(v_s_2047_, 10);
lean_dec(v_unused_2072_);
v___x_2065_ = v_s_2047_;
v_isShared_2066_ = v_isSharedCheck_2071_;
goto v_resetjp_2064_;
}
else
{
lean_inc(v_one_x3f_2063_);
lean_inc(v_intSMulFn_x3f_2062_);
lean_inc(v_natSMulFn_x3f_2061_);
lean_inc(v_natCastFn_x3f_2060_);
lean_inc(v_intCastFn_x3f_2059_);
lean_inc(v_negFn_x3f_2058_);
lean_inc(v_subFn_x3f_2057_);
lean_inc(v_mulFn_x3f_2056_);
lean_inc(v_addFn_x3f_2055_);
lean_inc(v_charInst_x3f_2053_);
lean_inc(v_semiringInst_2052_);
lean_inc(v_ringInst_2051_);
lean_inc(v_u_2050_);
lean_inc(v_type_2049_);
lean_inc(v_id_2048_);
lean_dec(v_s_2047_);
v___x_2065_ = lean_box(0);
v_isShared_2066_ = v_isSharedCheck_2071_;
goto v_resetjp_2064_;
}
v_resetjp_2064_:
{
lean_object* v___x_2067_; lean_object* v___x_2069_; 
v___x_2067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2067_, 0, v_powFn_2046_);
if (v_isShared_2066_ == 0)
{
lean_ctor_set(v___x_2065_, 10, v___x_2067_);
v___x_2069_ = v___x_2065_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v_id_2048_);
lean_ctor_set(v_reuseFailAlloc_2070_, 1, v_type_2049_);
lean_ctor_set(v_reuseFailAlloc_2070_, 2, v_u_2050_);
lean_ctor_set(v_reuseFailAlloc_2070_, 3, v_ringInst_2051_);
lean_ctor_set(v_reuseFailAlloc_2070_, 4, v_semiringInst_2052_);
lean_ctor_set(v_reuseFailAlloc_2070_, 5, v_charInst_x3f_2053_);
lean_ctor_set(v_reuseFailAlloc_2070_, 6, v_addFn_x3f_2055_);
lean_ctor_set(v_reuseFailAlloc_2070_, 7, v_mulFn_x3f_2056_);
lean_ctor_set(v_reuseFailAlloc_2070_, 8, v_subFn_x3f_2057_);
lean_ctor_set(v_reuseFailAlloc_2070_, 9, v_negFn_x3f_2058_);
lean_ctor_set(v_reuseFailAlloc_2070_, 10, v___x_2067_);
lean_ctor_set(v_reuseFailAlloc_2070_, 11, v_intCastFn_x3f_2059_);
lean_ctor_set(v_reuseFailAlloc_2070_, 12, v_natCastFn_x3f_2060_);
lean_ctor_set(v_reuseFailAlloc_2070_, 13, v_natSMulFn_x3f_2061_);
lean_ctor_set(v_reuseFailAlloc_2070_, 14, v_intSMulFn_x3f_2062_);
lean_ctor_set(v_reuseFailAlloc_2070_, 15, v_one_x3f_2063_);
lean_ctor_set_uint8(v_reuseFailAlloc_2070_, sizeof(void*)*16, v_symbolicChar_2054_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1(lean_object* v_toPure_2073_, lean_object* v_powFn_2074_, lean_object* v_____r_2075_){
_start:
{
lean_object* v___x_2076_; 
v___x_2076_ = lean_apply_2(v_toPure_2073_, lean_box(0), v_powFn_2074_);
return v___x_2076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__2(lean_object* v_toPure_2077_, lean_object* v_modifyRing_2078_, lean_object* v_toBind_2079_, lean_object* v_powFn_2080_){
_start:
{
lean_object* v___f_2081_; lean_object* v___f_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; 
lean_inc_ref(v_powFn_2080_);
v___f_2081_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2081_, 0, v_powFn_2080_);
v___f_2082_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2082_, 0, v_toPure_2077_);
lean_closure_set(v___f_2082_, 1, v_powFn_2080_);
v___x_2083_ = lean_apply_1(v_modifyRing_2078_, v___f_2081_);
v___x_2084_ = lean_apply_4(v_toBind_2079_, lean_box(0), lean_box(0), v___x_2083_, v___f_2082_);
return v___x_2084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__3(lean_object* v_toPure_2085_, lean_object* v_inst_2086_, lean_object* v_inst_2087_, lean_object* v_inst_2088_, lean_object* v_inst_2089_, lean_object* v_toBind_2090_, lean_object* v___f_2091_, lean_object* v_ring_2092_){
_start:
{
lean_object* v_powFn_x3f_2093_; 
v_powFn_x3f_2093_ = lean_ctor_get(v_ring_2092_, 10);
if (lean_obj_tag(v_powFn_x3f_2093_) == 1)
{
lean_object* v_val_2094_; lean_object* v___x_2095_; 
lean_inc_ref(v_powFn_x3f_2093_);
lean_dec_ref(v_ring_2092_);
lean_dec(v___f_2091_);
lean_dec(v_toBind_2090_);
lean_dec_ref(v_inst_2089_);
lean_dec_ref(v_inst_2088_);
lean_dec_ref(v_inst_2087_);
lean_dec(v_inst_2086_);
v_val_2094_ = lean_ctor_get(v_powFn_x3f_2093_, 0);
lean_inc(v_val_2094_);
lean_dec_ref_known(v_powFn_x3f_2093_, 1);
v___x_2095_ = lean_apply_2(v_toPure_2085_, lean_box(0), v_val_2094_);
return v___x_2095_;
}
else
{
lean_object* v_type_2096_; lean_object* v_u_2097_; lean_object* v_semiringInst_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; 
lean_dec(v_toPure_2085_);
v_type_2096_ = lean_ctor_get(v_ring_2092_, 1);
lean_inc_ref(v_type_2096_);
v_u_2097_ = lean_ctor_get(v_ring_2092_, 2);
lean_inc(v_u_2097_);
v_semiringInst_2098_ = lean_ctor_get(v_ring_2092_, 4);
lean_inc_ref(v_semiringInst_2098_);
lean_dec_ref(v_ring_2092_);
v___x_2099_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_2086_, v_inst_2087_, v_inst_2088_, v_inst_2089_, v_u_2097_, v_type_2096_, v_semiringInst_2098_);
v___x_2100_ = lean_apply_4(v_toBind_2090_, lean_box(0), lean_box(0), v___x_2099_, v___f_2091_);
return v___x_2100_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn___redArg(lean_object* v_inst_2101_, lean_object* v_inst_2102_, lean_object* v_inst_2103_, lean_object* v_inst_2104_, lean_object* v_inst_2105_){
_start:
{
lean_object* v_toApplicative_2106_; lean_object* v_toBind_2107_; lean_object* v_getRing_2108_; lean_object* v_modifyRing_2109_; lean_object* v_toPure_2110_; lean_object* v___f_2111_; lean_object* v___f_2112_; lean_object* v___x_2113_; 
v_toApplicative_2106_ = lean_ctor_get(v_inst_2103_, 0);
v_toBind_2107_ = lean_ctor_get(v_inst_2103_, 1);
lean_inc_n(v_toBind_2107_, 3);
v_getRing_2108_ = lean_ctor_get(v_inst_2105_, 0);
lean_inc(v_getRing_2108_);
v_modifyRing_2109_ = lean_ctor_get(v_inst_2105_, 1);
lean_inc(v_modifyRing_2109_);
lean_dec_ref(v_inst_2105_);
v_toPure_2110_ = lean_ctor_get(v_toApplicative_2106_, 1);
lean_inc_n(v_toPure_2110_, 2);
v___f_2111_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2111_, 0, v_toPure_2110_);
lean_closure_set(v___f_2111_, 1, v_modifyRing_2109_);
lean_closure_set(v___f_2111_, 2, v_toBind_2107_);
v___f_2112_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2112_, 0, v_toPure_2110_);
lean_closure_set(v___f_2112_, 1, v_inst_2101_);
lean_closure_set(v___f_2112_, 2, v_inst_2102_);
lean_closure_set(v___f_2112_, 3, v_inst_2103_);
lean_closure_set(v___f_2112_, 4, v_inst_2104_);
lean_closure_set(v___f_2112_, 5, v_toBind_2107_);
lean_closure_set(v___f_2112_, 6, v___f_2111_);
v___x_2113_ = lean_apply_4(v_toBind_2107_, lean_box(0), lean_box(0), v_getRing_2108_, v___f_2112_);
return v___x_2113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn(lean_object* v_m_2114_, lean_object* v_inst_2115_, lean_object* v_inst_2116_, lean_object* v_inst_2117_, lean_object* v_inst_2118_, lean_object* v_inst_2119_){
_start:
{
lean_object* v___x_2120_; 
v___x_2120_ = l_Lean_Meta_Sym_Arith_getPowFn___redArg(v_inst_2115_, v_inst_2116_, v_inst_2117_, v_inst_2118_, v_inst_2119_);
return v___x_2120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__0(lean_object* v_intCastFn_2121_, lean_object* v_s_2122_){
_start:
{
lean_object* v_id_2123_; lean_object* v_type_2124_; lean_object* v_u_2125_; lean_object* v_ringInst_2126_; lean_object* v_semiringInst_2127_; lean_object* v_charInst_x3f_2128_; uint8_t v_symbolicChar_2129_; lean_object* v_addFn_x3f_2130_; lean_object* v_mulFn_x3f_2131_; lean_object* v_subFn_x3f_2132_; lean_object* v_negFn_x3f_2133_; lean_object* v_powFn_x3f_2134_; lean_object* v_natCastFn_x3f_2135_; lean_object* v_natSMulFn_x3f_2136_; lean_object* v_intSMulFn_x3f_2137_; lean_object* v_one_x3f_2138_; lean_object* v___x_2140_; uint8_t v_isShared_2141_; uint8_t v_isSharedCheck_2146_; 
v_id_2123_ = lean_ctor_get(v_s_2122_, 0);
v_type_2124_ = lean_ctor_get(v_s_2122_, 1);
v_u_2125_ = lean_ctor_get(v_s_2122_, 2);
v_ringInst_2126_ = lean_ctor_get(v_s_2122_, 3);
v_semiringInst_2127_ = lean_ctor_get(v_s_2122_, 4);
v_charInst_x3f_2128_ = lean_ctor_get(v_s_2122_, 5);
v_symbolicChar_2129_ = lean_ctor_get_uint8(v_s_2122_, sizeof(void*)*16);
v_addFn_x3f_2130_ = lean_ctor_get(v_s_2122_, 6);
v_mulFn_x3f_2131_ = lean_ctor_get(v_s_2122_, 7);
v_subFn_x3f_2132_ = lean_ctor_get(v_s_2122_, 8);
v_negFn_x3f_2133_ = lean_ctor_get(v_s_2122_, 9);
v_powFn_x3f_2134_ = lean_ctor_get(v_s_2122_, 10);
v_natCastFn_x3f_2135_ = lean_ctor_get(v_s_2122_, 12);
v_natSMulFn_x3f_2136_ = lean_ctor_get(v_s_2122_, 13);
v_intSMulFn_x3f_2137_ = lean_ctor_get(v_s_2122_, 14);
v_one_x3f_2138_ = lean_ctor_get(v_s_2122_, 15);
v_isSharedCheck_2146_ = !lean_is_exclusive(v_s_2122_);
if (v_isSharedCheck_2146_ == 0)
{
lean_object* v_unused_2147_; 
v_unused_2147_ = lean_ctor_get(v_s_2122_, 11);
lean_dec(v_unused_2147_);
v___x_2140_ = v_s_2122_;
v_isShared_2141_ = v_isSharedCheck_2146_;
goto v_resetjp_2139_;
}
else
{
lean_inc(v_one_x3f_2138_);
lean_inc(v_intSMulFn_x3f_2137_);
lean_inc(v_natSMulFn_x3f_2136_);
lean_inc(v_natCastFn_x3f_2135_);
lean_inc(v_powFn_x3f_2134_);
lean_inc(v_negFn_x3f_2133_);
lean_inc(v_subFn_x3f_2132_);
lean_inc(v_mulFn_x3f_2131_);
lean_inc(v_addFn_x3f_2130_);
lean_inc(v_charInst_x3f_2128_);
lean_inc(v_semiringInst_2127_);
lean_inc(v_ringInst_2126_);
lean_inc(v_u_2125_);
lean_inc(v_type_2124_);
lean_inc(v_id_2123_);
lean_dec(v_s_2122_);
v___x_2140_ = lean_box(0);
v_isShared_2141_ = v_isSharedCheck_2146_;
goto v_resetjp_2139_;
}
v_resetjp_2139_:
{
lean_object* v___x_2142_; lean_object* v___x_2144_; 
v___x_2142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2142_, 0, v_intCastFn_2121_);
if (v_isShared_2141_ == 0)
{
lean_ctor_set(v___x_2140_, 11, v___x_2142_);
v___x_2144_ = v___x_2140_;
goto v_reusejp_2143_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v_id_2123_);
lean_ctor_set(v_reuseFailAlloc_2145_, 1, v_type_2124_);
lean_ctor_set(v_reuseFailAlloc_2145_, 2, v_u_2125_);
lean_ctor_set(v_reuseFailAlloc_2145_, 3, v_ringInst_2126_);
lean_ctor_set(v_reuseFailAlloc_2145_, 4, v_semiringInst_2127_);
lean_ctor_set(v_reuseFailAlloc_2145_, 5, v_charInst_x3f_2128_);
lean_ctor_set(v_reuseFailAlloc_2145_, 6, v_addFn_x3f_2130_);
lean_ctor_set(v_reuseFailAlloc_2145_, 7, v_mulFn_x3f_2131_);
lean_ctor_set(v_reuseFailAlloc_2145_, 8, v_subFn_x3f_2132_);
lean_ctor_set(v_reuseFailAlloc_2145_, 9, v_negFn_x3f_2133_);
lean_ctor_set(v_reuseFailAlloc_2145_, 10, v_powFn_x3f_2134_);
lean_ctor_set(v_reuseFailAlloc_2145_, 11, v___x_2142_);
lean_ctor_set(v_reuseFailAlloc_2145_, 12, v_natCastFn_x3f_2135_);
lean_ctor_set(v_reuseFailAlloc_2145_, 13, v_natSMulFn_x3f_2136_);
lean_ctor_set(v_reuseFailAlloc_2145_, 14, v_intSMulFn_x3f_2137_);
lean_ctor_set(v_reuseFailAlloc_2145_, 15, v_one_x3f_2138_);
lean_ctor_set_uint8(v_reuseFailAlloc_2145_, sizeof(void*)*16, v_symbolicChar_2129_);
v___x_2144_ = v_reuseFailAlloc_2145_;
goto v_reusejp_2143_;
}
v_reusejp_2143_:
{
return v___x_2144_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__1(lean_object* v_toPure_2148_, lean_object* v_intCastFn_2149_, lean_object* v_____r_2150_){
_start:
{
lean_object* v___x_2151_; 
v___x_2151_ = lean_apply_2(v_toPure_2148_, lean_box(0), v_intCastFn_2149_);
return v___x_2151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__2(lean_object* v_toPure_2152_, lean_object* v_modifyRing_2153_, lean_object* v_toBind_2154_, lean_object* v_intCastFn_2155_){
_start:
{
lean_object* v___f_2156_; lean_object* v___f_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; 
lean_inc_ref(v_intCastFn_2155_);
v___f_2156_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2156_, 0, v_intCastFn_2155_);
v___f_2157_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2157_, 0, v_toPure_2152_);
lean_closure_set(v___f_2157_, 1, v_intCastFn_2155_);
v___x_2158_ = lean_apply_1(v_modifyRing_2153_, v___f_2156_);
v___x_2159_ = lean_apply_4(v_toBind_2154_, lean_box(0), lean_box(0), v___x_2158_, v___f_2157_);
return v___x_2159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__3(lean_object* v___x_2160_, lean_object* v___x_2161_, lean_object* v___x_2162_, lean_object* v_type_2163_, lean_object* v_canonExpr_2164_, lean_object* v_toBind_2165_, lean_object* v___f_2166_, lean_object* v_inst_2167_){
_start:
{
lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
v___x_2168_ = l_Lean_Name_mkStr2(v___x_2160_, v___x_2161_);
v___x_2169_ = l_Lean_mkConst(v___x_2168_, v___x_2162_);
v___x_2170_ = l_Lean_mkAppB(v___x_2169_, v_type_2163_, v_inst_2167_);
v___x_2171_ = lean_apply_1(v_canonExpr_2164_, v___x_2170_);
v___x_2172_ = lean_apply_4(v_toBind_2165_, lean_box(0), lean_box(0), v___x_2171_, v___f_2166_);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7(lean_object* v_toPure_2178_, lean_object* v_inst_x27_2179_, lean_object* v_toBind_2180_, lean_object* v___f_2181_, lean_object* v___f_2182_, lean_object* v_inst_2183_, lean_object* v_____do__lift_2184_){
_start:
{
if (!lean_is_scalar(v_____do__lift_2184_))
{
lean_object* v_val_2187_; lean_object* v___f_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; 
lean_dec(v___f_2181_);
v_val_2187_ = lean_ctor_get(v_____do__lift_2184_, 0);
lean_inc_n(v_val_2187_, 2);
lean_dec_ref_known(v_____do__lift_2184_, 1);
lean_inc(v_toBind_2180_);
v___f_2188_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_2188_, 0, v_toPure_2178_);
lean_closure_set(v___f_2188_, 1, v_val_2187_);
lean_closure_set(v___f_2188_, 2, v_toBind_2180_);
lean_closure_set(v___f_2188_, 3, v___f_2182_);
v___x_2189_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7___closed__2));
v___x_2190_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_2190_, 0, v___x_2189_);
lean_closure_set(v___x_2190_, 1, v_val_2187_);
lean_closure_set(v___x_2190_, 2, v_inst_x27_2179_);
v___x_2191_ = lean_apply_2(v_inst_2183_, lean_box(0), v___x_2190_);
v___x_2192_ = lean_apply_4(v_toBind_2180_, lean_box(0), lean_box(0), v___x_2191_, v___f_2188_);
return v___x_2192_;
}
else
{
lean_object* v___x_2185_; lean_object* v___x_2186_; 
lean_dec(v_inst_2183_);
lean_dec(v___f_2182_);
v___x_2185_ = lean_apply_2(v_toPure_2178_, lean_box(0), v_inst_x27_2179_);
v___x_2186_ = lean_apply_4(v_toBind_2180_, lean_box(0), lean_box(0), v___x_2185_, v___f_2181_);
return v___x_2186_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4(lean_object* v_toPure_2202_, lean_object* v_inst_2203_, lean_object* v_toBind_2204_, lean_object* v___f_2205_, lean_object* v_inst_2206_, lean_object* v_ring_2207_){
_start:
{
lean_object* v_intCastFn_x3f_2208_; 
v_intCastFn_x3f_2208_ = lean_ctor_get(v_ring_2207_, 11);
if (lean_obj_tag(v_intCastFn_x3f_2208_) == 1)
{
lean_object* v_val_2209_; lean_object* v___x_2210_; 
lean_inc_ref(v_intCastFn_x3f_2208_);
lean_dec_ref(v_ring_2207_);
lean_dec(v_inst_2206_);
lean_dec(v___f_2205_);
lean_dec(v_toBind_2204_);
lean_dec_ref(v_inst_2203_);
v_val_2209_ = lean_ctor_get(v_intCastFn_x3f_2208_, 0);
lean_inc(v_val_2209_);
lean_dec_ref_known(v_intCastFn_x3f_2208_, 1);
v___x_2210_ = lean_apply_2(v_toPure_2202_, lean_box(0), v_val_2209_);
return v___x_2210_;
}
else
{
lean_object* v_type_2211_; lean_object* v_u_2212_; lean_object* v_ringInst_2213_; lean_object* v_canonExpr_2214_; lean_object* v_synthInstance_x3f_2215_; lean_object* v___x_2217_; uint8_t v_isShared_2218_; uint8_t v_isSharedCheck_2236_; 
v_type_2211_ = lean_ctor_get(v_ring_2207_, 1);
lean_inc_ref(v_type_2211_);
v_u_2212_ = lean_ctor_get(v_ring_2207_, 2);
lean_inc(v_u_2212_);
v_ringInst_2213_ = lean_ctor_get(v_ring_2207_, 3);
lean_inc_ref(v_ringInst_2213_);
lean_dec_ref(v_ring_2207_);
v_canonExpr_2214_ = lean_ctor_get(v_inst_2203_, 0);
v_synthInstance_x3f_2215_ = lean_ctor_get(v_inst_2203_, 1);
v_isSharedCheck_2236_ = !lean_is_exclusive(v_inst_2203_);
if (v_isSharedCheck_2236_ == 0)
{
v___x_2217_ = v_inst_2203_;
v_isShared_2218_ = v_isSharedCheck_2236_;
goto v_resetjp_2216_;
}
else
{
lean_inc(v_synthInstance_x3f_2215_);
lean_inc(v_canonExpr_2214_);
lean_dec(v_inst_2203_);
v___x_2217_ = lean_box(0);
v_isShared_2218_ = v_isSharedCheck_2236_;
goto v_resetjp_2216_;
}
v_resetjp_2216_:
{
lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2223_; 
v___x_2219_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__0));
v___x_2220_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__1));
v___x_2221_ = lean_box(0);
if (v_isShared_2218_ == 0)
{
lean_ctor_set_tag(v___x_2217_, 1);
lean_ctor_set(v___x_2217_, 1, v___x_2221_);
lean_ctor_set(v___x_2217_, 0, v_u_2212_);
v___x_2223_ = v___x_2217_;
goto v_reusejp_2222_;
}
else
{
lean_object* v_reuseFailAlloc_2235_; 
v_reuseFailAlloc_2235_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2235_, 0, v_u_2212_);
lean_ctor_set(v_reuseFailAlloc_2235_, 1, v___x_2221_);
v___x_2223_ = v_reuseFailAlloc_2235_;
goto v_reusejp_2222_;
}
v_reusejp_2222_:
{
lean_object* v___x_2224_; lean_object* v_inst_x27_2225_; lean_object* v___x_2226_; lean_object* v___f_2227_; lean_object* v___f_2228_; lean_object* v___f_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v_instType_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; 
lean_inc_ref_n(v___x_2223_, 2);
v___x_2224_ = l_Lean_mkConst(v___x_2220_, v___x_2223_);
lean_inc_ref_n(v_type_2211_, 2);
v_inst_x27_2225_ = l_Lean_mkAppB(v___x_2224_, v_type_2211_, v_ringInst_2213_);
v___x_2226_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__2));
lean_inc_n(v_toBind_2204_, 2);
v___f_2227_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2227_, 0, v___x_2226_);
lean_closure_set(v___f_2227_, 1, v___x_2219_);
lean_closure_set(v___f_2227_, 2, v___x_2223_);
lean_closure_set(v___f_2227_, 3, v_type_2211_);
lean_closure_set(v___f_2227_, 4, v_canonExpr_2214_);
lean_closure_set(v___f_2227_, 5, v_toBind_2204_);
lean_closure_set(v___f_2227_, 6, v___f_2205_);
v___f_2228_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2228_, 0, v___f_2227_);
lean_inc_ref(v___f_2228_);
v___f_2229_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__7), 7, 6);
lean_closure_set(v___f_2229_, 0, v_toPure_2202_);
lean_closure_set(v___f_2229_, 1, v_inst_x27_2225_);
lean_closure_set(v___f_2229_, 2, v_toBind_2204_);
lean_closure_set(v___f_2229_, 3, v___f_2228_);
lean_closure_set(v___f_2229_, 4, v___f_2228_);
lean_closure_set(v___f_2229_, 5, v_inst_2206_);
v___x_2230_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4___closed__3));
v___x_2231_ = l_Lean_mkConst(v___x_2230_, v___x_2223_);
v_instType_2232_ = l_Lean_Expr_app___override(v___x_2231_, v_type_2211_);
v___x_2233_ = lean_apply_1(v_synthInstance_x3f_2215_, v_instType_2232_);
v___x_2234_ = lean_apply_4(v_toBind_2204_, lean_box(0), lean_box(0), v___x_2233_, v___f_2229_);
return v___x_2234_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(lean_object* v_inst_2237_, lean_object* v_inst_2238_, lean_object* v_inst_2239_, lean_object* v_inst_2240_){
_start:
{
lean_object* v_toApplicative_2241_; lean_object* v_toBind_2242_; lean_object* v_getRing_2243_; lean_object* v_modifyRing_2244_; lean_object* v_toPure_2245_; lean_object* v___f_2246_; lean_object* v___f_2247_; lean_object* v___x_2248_; 
v_toApplicative_2241_ = lean_ctor_get(v_inst_2238_, 0);
lean_inc_ref(v_toApplicative_2241_);
v_toBind_2242_ = lean_ctor_get(v_inst_2238_, 1);
lean_inc_n(v_toBind_2242_, 3);
lean_dec_ref(v_inst_2238_);
v_getRing_2243_ = lean_ctor_get(v_inst_2240_, 0);
lean_inc(v_getRing_2243_);
v_modifyRing_2244_ = lean_ctor_get(v_inst_2240_, 1);
lean_inc(v_modifyRing_2244_);
lean_dec_ref(v_inst_2240_);
v_toPure_2245_ = lean_ctor_get(v_toApplicative_2241_, 1);
lean_inc_n(v_toPure_2245_, 2);
lean_dec_ref(v_toApplicative_2241_);
v___f_2246_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2246_, 0, v_toPure_2245_);
lean_closure_set(v___f_2246_, 1, v_modifyRing_2244_);
lean_closure_set(v___f_2246_, 2, v_toBind_2242_);
v___f_2247_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getIntCastFn___redArg___lam__4), 6, 5);
lean_closure_set(v___f_2247_, 0, v_toPure_2245_);
lean_closure_set(v___f_2247_, 1, v_inst_2239_);
lean_closure_set(v___f_2247_, 2, v_toBind_2242_);
lean_closure_set(v___f_2247_, 3, v___f_2246_);
lean_closure_set(v___f_2247_, 4, v_inst_2237_);
v___x_2248_ = lean_apply_4(v_toBind_2242_, lean_box(0), lean_box(0), v_getRing_2243_, v___f_2247_);
return v___x_2248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getIntCastFn(lean_object* v_m_2249_, lean_object* v_inst_2250_, lean_object* v_inst_2251_, lean_object* v_inst_2252_, lean_object* v_inst_2253_){
_start:
{
lean_object* v___x_2254_; 
v___x_2254_ = l_Lean_Meta_Sym_Arith_getIntCastFn___redArg(v_inst_2250_, v_inst_2251_, v_inst_2252_, v_inst_2253_);
return v___x_2254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__0(lean_object* v_natCastFn_2255_, lean_object* v_s_2256_){
_start:
{
lean_object* v_id_2257_; lean_object* v_type_2258_; lean_object* v_u_2259_; lean_object* v_ringInst_2260_; lean_object* v_semiringInst_2261_; lean_object* v_charInst_x3f_2262_; uint8_t v_symbolicChar_2263_; lean_object* v_addFn_x3f_2264_; lean_object* v_mulFn_x3f_2265_; lean_object* v_subFn_x3f_2266_; lean_object* v_negFn_x3f_2267_; lean_object* v_powFn_x3f_2268_; lean_object* v_intCastFn_x3f_2269_; lean_object* v_natSMulFn_x3f_2270_; lean_object* v_intSMulFn_x3f_2271_; lean_object* v_one_x3f_2272_; lean_object* v___x_2274_; uint8_t v_isShared_2275_; uint8_t v_isSharedCheck_2280_; 
v_id_2257_ = lean_ctor_get(v_s_2256_, 0);
v_type_2258_ = lean_ctor_get(v_s_2256_, 1);
v_u_2259_ = lean_ctor_get(v_s_2256_, 2);
v_ringInst_2260_ = lean_ctor_get(v_s_2256_, 3);
v_semiringInst_2261_ = lean_ctor_get(v_s_2256_, 4);
v_charInst_x3f_2262_ = lean_ctor_get(v_s_2256_, 5);
v_symbolicChar_2263_ = lean_ctor_get_uint8(v_s_2256_, sizeof(void*)*16);
v_addFn_x3f_2264_ = lean_ctor_get(v_s_2256_, 6);
v_mulFn_x3f_2265_ = lean_ctor_get(v_s_2256_, 7);
v_subFn_x3f_2266_ = lean_ctor_get(v_s_2256_, 8);
v_negFn_x3f_2267_ = lean_ctor_get(v_s_2256_, 9);
v_powFn_x3f_2268_ = lean_ctor_get(v_s_2256_, 10);
v_intCastFn_x3f_2269_ = lean_ctor_get(v_s_2256_, 11);
v_natSMulFn_x3f_2270_ = lean_ctor_get(v_s_2256_, 13);
v_intSMulFn_x3f_2271_ = lean_ctor_get(v_s_2256_, 14);
v_one_x3f_2272_ = lean_ctor_get(v_s_2256_, 15);
v_isSharedCheck_2280_ = !lean_is_exclusive(v_s_2256_);
if (v_isSharedCheck_2280_ == 0)
{
lean_object* v_unused_2281_; 
v_unused_2281_ = lean_ctor_get(v_s_2256_, 12);
lean_dec(v_unused_2281_);
v___x_2274_ = v_s_2256_;
v_isShared_2275_ = v_isSharedCheck_2280_;
goto v_resetjp_2273_;
}
else
{
lean_inc(v_one_x3f_2272_);
lean_inc(v_intSMulFn_x3f_2271_);
lean_inc(v_natSMulFn_x3f_2270_);
lean_inc(v_intCastFn_x3f_2269_);
lean_inc(v_powFn_x3f_2268_);
lean_inc(v_negFn_x3f_2267_);
lean_inc(v_subFn_x3f_2266_);
lean_inc(v_mulFn_x3f_2265_);
lean_inc(v_addFn_x3f_2264_);
lean_inc(v_charInst_x3f_2262_);
lean_inc(v_semiringInst_2261_);
lean_inc(v_ringInst_2260_);
lean_inc(v_u_2259_);
lean_inc(v_type_2258_);
lean_inc(v_id_2257_);
lean_dec(v_s_2256_);
v___x_2274_ = lean_box(0);
v_isShared_2275_ = v_isSharedCheck_2280_;
goto v_resetjp_2273_;
}
v_resetjp_2273_:
{
lean_object* v___x_2276_; lean_object* v___x_2278_; 
v___x_2276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2276_, 0, v_natCastFn_2255_);
if (v_isShared_2275_ == 0)
{
lean_ctor_set(v___x_2274_, 12, v___x_2276_);
v___x_2278_ = v___x_2274_;
goto v_reusejp_2277_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v_id_2257_);
lean_ctor_set(v_reuseFailAlloc_2279_, 1, v_type_2258_);
lean_ctor_set(v_reuseFailAlloc_2279_, 2, v_u_2259_);
lean_ctor_set(v_reuseFailAlloc_2279_, 3, v_ringInst_2260_);
lean_ctor_set(v_reuseFailAlloc_2279_, 4, v_semiringInst_2261_);
lean_ctor_set(v_reuseFailAlloc_2279_, 5, v_charInst_x3f_2262_);
lean_ctor_set(v_reuseFailAlloc_2279_, 6, v_addFn_x3f_2264_);
lean_ctor_set(v_reuseFailAlloc_2279_, 7, v_mulFn_x3f_2265_);
lean_ctor_set(v_reuseFailAlloc_2279_, 8, v_subFn_x3f_2266_);
lean_ctor_set(v_reuseFailAlloc_2279_, 9, v_negFn_x3f_2267_);
lean_ctor_set(v_reuseFailAlloc_2279_, 10, v_powFn_x3f_2268_);
lean_ctor_set(v_reuseFailAlloc_2279_, 11, v_intCastFn_x3f_2269_);
lean_ctor_set(v_reuseFailAlloc_2279_, 12, v___x_2276_);
lean_ctor_set(v_reuseFailAlloc_2279_, 13, v_natSMulFn_x3f_2270_);
lean_ctor_set(v_reuseFailAlloc_2279_, 14, v_intSMulFn_x3f_2271_);
lean_ctor_set(v_reuseFailAlloc_2279_, 15, v_one_x3f_2272_);
lean_ctor_set_uint8(v_reuseFailAlloc_2279_, sizeof(void*)*16, v_symbolicChar_2263_);
v___x_2278_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2277_;
}
v_reusejp_2277_:
{
return v___x_2278_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1(lean_object* v_toPure_2282_, lean_object* v_natCastFn_2283_, lean_object* v_____r_2284_){
_start:
{
lean_object* v___x_2285_; 
v___x_2285_ = lean_apply_2(v_toPure_2282_, lean_box(0), v_natCastFn_2283_);
return v___x_2285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__2(lean_object* v_toPure_2286_, lean_object* v_modifyRing_2287_, lean_object* v_toBind_2288_, lean_object* v_natCastFn_2289_){
_start:
{
lean_object* v___f_2290_; lean_object* v___f_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; 
lean_inc_ref(v_natCastFn_2289_);
v___f_2290_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2290_, 0, v_natCastFn_2289_);
v___f_2291_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2291_, 0, v_toPure_2286_);
lean_closure_set(v___f_2291_, 1, v_natCastFn_2289_);
v___x_2292_ = lean_apply_1(v_modifyRing_2287_, v___f_2290_);
v___x_2293_ = lean_apply_4(v_toBind_2288_, lean_box(0), lean_box(0), v___x_2292_, v___f_2291_);
return v___x_2293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__3(lean_object* v_toPure_2294_, lean_object* v_inst_2295_, lean_object* v_inst_2296_, lean_object* v_inst_2297_, lean_object* v_toBind_2298_, lean_object* v___f_2299_, lean_object* v_ring_2300_){
_start:
{
lean_object* v_natCastFn_x3f_2301_; 
v_natCastFn_x3f_2301_ = lean_ctor_get(v_ring_2300_, 12);
if (lean_obj_tag(v_natCastFn_x3f_2301_) == 1)
{
lean_object* v_val_2302_; lean_object* v___x_2303_; 
lean_inc_ref(v_natCastFn_x3f_2301_);
lean_dec_ref(v_ring_2300_);
lean_dec(v___f_2299_);
lean_dec(v_toBind_2298_);
lean_dec_ref(v_inst_2297_);
lean_dec_ref(v_inst_2296_);
lean_dec(v_inst_2295_);
v_val_2302_ = lean_ctor_get(v_natCastFn_x3f_2301_, 0);
lean_inc(v_val_2302_);
lean_dec_ref_known(v_natCastFn_x3f_2301_, 1);
v___x_2303_ = lean_apply_2(v_toPure_2294_, lean_box(0), v_val_2302_);
return v___x_2303_;
}
else
{
lean_object* v_type_2304_; lean_object* v_u_2305_; lean_object* v_semiringInst_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; 
lean_dec(v_toPure_2294_);
v_type_2304_ = lean_ctor_get(v_ring_2300_, 1);
lean_inc_ref(v_type_2304_);
v_u_2305_ = lean_ctor_get(v_ring_2300_, 2);
lean_inc(v_u_2305_);
v_semiringInst_2306_ = lean_ctor_get(v_ring_2300_, 4);
lean_inc_ref(v_semiringInst_2306_);
lean_dec_ref(v_ring_2300_);
v___x_2307_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_2295_, v_inst_2296_, v_inst_2297_, v_u_2305_, v_type_2304_, v_semiringInst_2306_);
v___x_2308_ = lean_apply_4(v_toBind_2298_, lean_box(0), lean_box(0), v___x_2307_, v___f_2299_);
return v___x_2308_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(lean_object* v_inst_2309_, lean_object* v_inst_2310_, lean_object* v_inst_2311_, lean_object* v_inst_2312_){
_start:
{
lean_object* v_toApplicative_2313_; lean_object* v_toBind_2314_; lean_object* v_getRing_2315_; lean_object* v_modifyRing_2316_; lean_object* v_toPure_2317_; lean_object* v___f_2318_; lean_object* v___f_2319_; lean_object* v___x_2320_; 
v_toApplicative_2313_ = lean_ctor_get(v_inst_2310_, 0);
v_toBind_2314_ = lean_ctor_get(v_inst_2310_, 1);
lean_inc_n(v_toBind_2314_, 3);
v_getRing_2315_ = lean_ctor_get(v_inst_2312_, 0);
lean_inc(v_getRing_2315_);
v_modifyRing_2316_ = lean_ctor_get(v_inst_2312_, 1);
lean_inc(v_modifyRing_2316_);
lean_dec_ref(v_inst_2312_);
v_toPure_2317_ = lean_ctor_get(v_toApplicative_2313_, 1);
lean_inc_n(v_toPure_2317_, 2);
v___f_2318_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2318_, 0, v_toPure_2317_);
lean_closure_set(v___f_2318_, 1, v_modifyRing_2316_);
lean_closure_set(v___f_2318_, 2, v_toBind_2314_);
v___f_2319_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__3), 7, 6);
lean_closure_set(v___f_2319_, 0, v_toPure_2317_);
lean_closure_set(v___f_2319_, 1, v_inst_2309_);
lean_closure_set(v___f_2319_, 2, v_inst_2310_);
lean_closure_set(v___f_2319_, 3, v_inst_2311_);
lean_closure_set(v___f_2319_, 4, v_toBind_2314_);
lean_closure_set(v___f_2319_, 5, v___f_2318_);
v___x_2320_ = lean_apply_4(v_toBind_2314_, lean_box(0), lean_box(0), v_getRing_2315_, v___f_2319_);
return v___x_2320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn(lean_object* v_m_2321_, lean_object* v_inst_2322_, lean_object* v_inst_2323_, lean_object* v_inst_2324_, lean_object* v_inst_2325_){
_start:
{
lean_object* v___x_2326_; 
v___x_2326_ = l_Lean_Meta_Sym_Arith_getNatCastFn___redArg(v_inst_2322_, v_inst_2323_, v_inst_2324_, v_inst_2325_);
return v___x_2326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__0(lean_object* v_invFn_2327_, lean_object* v_s_2328_){
_start:
{
lean_object* v_toRing_2329_; lean_object* v_divFn_x3f_2330_; lean_object* v_zpowFn_x3f_2331_; lean_object* v_semiringId_x3f_2332_; lean_object* v_commSemiringInst_2333_; lean_object* v_commRingInst_2334_; lean_object* v_noZeroDivInst_x3f_2335_; lean_object* v_fieldInst_x3f_2336_; lean_object* v_powIdentityInst_x3f_2337_; lean_object* v___x_2339_; uint8_t v_isShared_2340_; uint8_t v_isSharedCheck_2345_; 
v_toRing_2329_ = lean_ctor_get(v_s_2328_, 0);
v_divFn_x3f_2330_ = lean_ctor_get(v_s_2328_, 2);
v_zpowFn_x3f_2331_ = lean_ctor_get(v_s_2328_, 3);
v_semiringId_x3f_2332_ = lean_ctor_get(v_s_2328_, 4);
v_commSemiringInst_2333_ = lean_ctor_get(v_s_2328_, 5);
v_commRingInst_2334_ = lean_ctor_get(v_s_2328_, 6);
v_noZeroDivInst_x3f_2335_ = lean_ctor_get(v_s_2328_, 7);
v_fieldInst_x3f_2336_ = lean_ctor_get(v_s_2328_, 8);
v_powIdentityInst_x3f_2337_ = lean_ctor_get(v_s_2328_, 9);
v_isSharedCheck_2345_ = !lean_is_exclusive(v_s_2328_);
if (v_isSharedCheck_2345_ == 0)
{
lean_object* v_unused_2346_; 
v_unused_2346_ = lean_ctor_get(v_s_2328_, 1);
lean_dec(v_unused_2346_);
v___x_2339_ = v_s_2328_;
v_isShared_2340_ = v_isSharedCheck_2345_;
goto v_resetjp_2338_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2337_);
lean_inc(v_fieldInst_x3f_2336_);
lean_inc(v_noZeroDivInst_x3f_2335_);
lean_inc(v_commRingInst_2334_);
lean_inc(v_commSemiringInst_2333_);
lean_inc(v_semiringId_x3f_2332_);
lean_inc(v_zpowFn_x3f_2331_);
lean_inc(v_divFn_x3f_2330_);
lean_inc(v_toRing_2329_);
lean_dec(v_s_2328_);
v___x_2339_ = lean_box(0);
v_isShared_2340_ = v_isSharedCheck_2345_;
goto v_resetjp_2338_;
}
v_resetjp_2338_:
{
lean_object* v___x_2341_; lean_object* v___x_2343_; 
v___x_2341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2341_, 0, v_invFn_2327_);
if (v_isShared_2340_ == 0)
{
lean_ctor_set(v___x_2339_, 1, v___x_2341_);
v___x_2343_ = v___x_2339_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v_toRing_2329_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v___x_2341_);
lean_ctor_set(v_reuseFailAlloc_2344_, 2, v_divFn_x3f_2330_);
lean_ctor_set(v_reuseFailAlloc_2344_, 3, v_zpowFn_x3f_2331_);
lean_ctor_set(v_reuseFailAlloc_2344_, 4, v_semiringId_x3f_2332_);
lean_ctor_set(v_reuseFailAlloc_2344_, 5, v_commSemiringInst_2333_);
lean_ctor_set(v_reuseFailAlloc_2344_, 6, v_commRingInst_2334_);
lean_ctor_set(v_reuseFailAlloc_2344_, 7, v_noZeroDivInst_x3f_2335_);
lean_ctor_set(v_reuseFailAlloc_2344_, 8, v_fieldInst_x3f_2336_);
lean_ctor_set(v_reuseFailAlloc_2344_, 9, v_powIdentityInst_x3f_2337_);
v___x_2343_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
return v___x_2343_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__1(lean_object* v_toPure_2347_, lean_object* v_invFn_2348_, lean_object* v_____r_2349_){
_start:
{
lean_object* v___x_2350_; 
v___x_2350_ = lean_apply_2(v_toPure_2347_, lean_box(0), v_invFn_2348_);
return v___x_2350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__2(lean_object* v_toPure_2351_, lean_object* v_modifyCommRing_2352_, lean_object* v_toBind_2353_, lean_object* v_invFn_2354_){
_start:
{
lean_object* v___f_2355_; lean_object* v___f_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; 
lean_inc_ref(v_invFn_2354_);
v___f_2355_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2355_, 0, v_invFn_2354_);
v___f_2356_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2356_, 0, v_toPure_2351_);
lean_closure_set(v___f_2356_, 1, v_invFn_2354_);
v___x_2357_ = lean_apply_1(v_modifyCommRing_2352_, v___f_2355_);
v___x_2358_ = lean_apply_4(v_toBind_2353_, lean_box(0), lean_box(0), v___x_2357_, v___f_2356_);
return v___x_2358_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8(void){
_start:
{
lean_object* v___x_2374_; lean_object* v___x_2375_; 
v___x_2374_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__7));
v___x_2375_ = l_Lean_stringToMessageData(v___x_2374_);
return v___x_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3(lean_object* v_toPure_2376_, lean_object* v_inst_2377_, lean_object* v_inst_2378_, lean_object* v_inst_2379_, lean_object* v_inst_2380_, lean_object* v_toBind_2381_, lean_object* v___f_2382_, lean_object* v_ring_2383_){
_start:
{
lean_object* v_fieldInst_x3f_2384_; 
v_fieldInst_x3f_2384_ = lean_ctor_get(v_ring_2383_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2384_) == 1)
{
lean_object* v_invFn_x3f_2385_; 
lean_inc_ref(v_fieldInst_x3f_2384_);
v_invFn_x3f_2385_ = lean_ctor_get(v_ring_2383_, 1);
if (lean_obj_tag(v_invFn_x3f_2385_) == 1)
{
lean_object* v_val_2386_; lean_object* v___x_2387_; 
lean_inc_ref(v_invFn_x3f_2385_);
lean_dec_ref_known(v_fieldInst_x3f_2384_, 1);
lean_dec_ref(v_ring_2383_);
lean_dec(v___f_2382_);
lean_dec(v_toBind_2381_);
lean_dec_ref(v_inst_2380_);
lean_dec_ref(v_inst_2379_);
lean_dec_ref(v_inst_2378_);
lean_dec(v_inst_2377_);
v_val_2386_ = lean_ctor_get(v_invFn_x3f_2385_, 0);
lean_inc(v_val_2386_);
lean_dec_ref_known(v_invFn_x3f_2385_, 1);
v___x_2387_ = lean_apply_2(v_toPure_2376_, lean_box(0), v_val_2386_);
return v___x_2387_;
}
else
{
lean_object* v_toRing_2388_; lean_object* v_val_2389_; lean_object* v_type_2390_; lean_object* v_u_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v_expectedInst_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; 
lean_dec(v_toPure_2376_);
v_toRing_2388_ = lean_ctor_get(v_ring_2383_, 0);
lean_inc_ref(v_toRing_2388_);
lean_dec_ref(v_ring_2383_);
v_val_2389_ = lean_ctor_get(v_fieldInst_x3f_2384_, 0);
lean_inc(v_val_2389_);
lean_dec_ref_known(v_fieldInst_x3f_2384_, 1);
v_type_2390_ = lean_ctor_get(v_toRing_2388_, 1);
lean_inc_ref_n(v_type_2390_, 2);
v_u_2391_ = lean_ctor_get(v_toRing_2388_, 2);
lean_inc_n(v_u_2391_, 2);
lean_dec_ref(v_toRing_2388_);
v___x_2392_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__2));
v___x_2393_ = lean_box(0);
v___x_2394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2394_, 0, v_u_2391_);
lean_ctor_set(v___x_2394_, 1, v___x_2393_);
v___x_2395_ = l_Lean_mkConst(v___x_2392_, v___x_2394_);
v_expectedInst_2396_ = l_Lean_mkAppB(v___x_2395_, v_type_2390_, v_val_2389_);
v___x_2397_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__4));
v___x_2398_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__6));
v___x_2399_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___redArg(v_inst_2377_, v_inst_2378_, v_inst_2379_, v_inst_2380_, v_type_2390_, v_u_2391_, v___x_2397_, v___x_2398_, v_expectedInst_2396_);
v___x_2400_ = lean_apply_4(v_toBind_2381_, lean_box(0), lean_box(0), v___x_2399_, v___f_2382_);
return v___x_2400_;
}
}
else
{
lean_object* v_toRing_2401_; lean_object* v_type_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; 
lean_dec(v___f_2382_);
lean_dec(v_toBind_2381_);
lean_dec_ref(v_inst_2380_);
lean_dec(v_inst_2377_);
lean_dec(v_toPure_2376_);
v_toRing_2401_ = lean_ctor_get(v_ring_2383_, 0);
lean_inc_ref(v_toRing_2401_);
lean_dec_ref(v_ring_2383_);
v_type_2402_ = lean_ctor_get(v_toRing_2401_, 1);
lean_inc_ref(v_type_2402_);
lean_dec_ref(v_toRing_2401_);
v___x_2403_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2404_ = l_Lean_indentExpr(v_type_2402_);
v___x_2405_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2405_, 0, v___x_2403_);
lean_ctor_set(v___x_2405_, 1, v___x_2404_);
v___x_2406_ = l_Lean_throwError___redArg(v_inst_2379_, v_inst_2378_, v___x_2405_);
return v___x_2406_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn___redArg(lean_object* v_inst_2407_, lean_object* v_inst_2408_, lean_object* v_inst_2409_, lean_object* v_inst_2410_, lean_object* v_inst_2411_){
_start:
{
lean_object* v_toApplicative_2412_; lean_object* v_toBind_2413_; lean_object* v_getCommRing_2414_; lean_object* v_modifyCommRing_2415_; lean_object* v_toPure_2416_; lean_object* v___f_2417_; lean_object* v___f_2418_; lean_object* v___x_2419_; 
v_toApplicative_2412_ = lean_ctor_get(v_inst_2409_, 0);
v_toBind_2413_ = lean_ctor_get(v_inst_2409_, 1);
lean_inc_n(v_toBind_2413_, 3);
v_getCommRing_2414_ = lean_ctor_get(v_inst_2411_, 0);
lean_inc(v_getCommRing_2414_);
v_modifyCommRing_2415_ = lean_ctor_get(v_inst_2411_, 1);
lean_inc(v_modifyCommRing_2415_);
lean_dec_ref(v_inst_2411_);
v_toPure_2416_ = lean_ctor_get(v_toApplicative_2412_, 1);
lean_inc_n(v_toPure_2416_, 2);
v___f_2417_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2417_, 0, v_toPure_2416_);
lean_closure_set(v___f_2417_, 1, v_modifyCommRing_2415_);
lean_closure_set(v___f_2417_, 2, v_toBind_2413_);
v___f_2418_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2418_, 0, v_toPure_2416_);
lean_closure_set(v___f_2418_, 1, v_inst_2407_);
lean_closure_set(v___f_2418_, 2, v_inst_2408_);
lean_closure_set(v___f_2418_, 3, v_inst_2409_);
lean_closure_set(v___f_2418_, 4, v_inst_2410_);
lean_closure_set(v___f_2418_, 5, v_toBind_2413_);
lean_closure_set(v___f_2418_, 6, v___f_2417_);
v___x_2419_ = lean_apply_4(v_toBind_2413_, lean_box(0), lean_box(0), v_getCommRing_2414_, v___f_2418_);
return v___x_2419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getInvFn(lean_object* v_m_2420_, lean_object* v_inst_2421_, lean_object* v_inst_2422_, lean_object* v_inst_2423_, lean_object* v_inst_2424_, lean_object* v_inst_2425_){
_start:
{
lean_object* v___x_2426_; 
v___x_2426_ = l_Lean_Meta_Sym_Arith_getInvFn___redArg(v_inst_2421_, v_inst_2422_, v_inst_2423_, v_inst_2424_, v_inst_2425_);
return v___x_2426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__0(lean_object* v_divFn_2427_, lean_object* v_s_2428_){
_start:
{
lean_object* v_toRing_2429_; lean_object* v_invFn_x3f_2430_; lean_object* v_zpowFn_x3f_2431_; lean_object* v_semiringId_x3f_2432_; lean_object* v_commSemiringInst_2433_; lean_object* v_commRingInst_2434_; lean_object* v_noZeroDivInst_x3f_2435_; lean_object* v_fieldInst_x3f_2436_; lean_object* v_powIdentityInst_x3f_2437_; lean_object* v___x_2439_; uint8_t v_isShared_2440_; uint8_t v_isSharedCheck_2445_; 
v_toRing_2429_ = lean_ctor_get(v_s_2428_, 0);
v_invFn_x3f_2430_ = lean_ctor_get(v_s_2428_, 1);
v_zpowFn_x3f_2431_ = lean_ctor_get(v_s_2428_, 3);
v_semiringId_x3f_2432_ = lean_ctor_get(v_s_2428_, 4);
v_commSemiringInst_2433_ = lean_ctor_get(v_s_2428_, 5);
v_commRingInst_2434_ = lean_ctor_get(v_s_2428_, 6);
v_noZeroDivInst_x3f_2435_ = lean_ctor_get(v_s_2428_, 7);
v_fieldInst_x3f_2436_ = lean_ctor_get(v_s_2428_, 8);
v_powIdentityInst_x3f_2437_ = lean_ctor_get(v_s_2428_, 9);
v_isSharedCheck_2445_ = !lean_is_exclusive(v_s_2428_);
if (v_isSharedCheck_2445_ == 0)
{
lean_object* v_unused_2446_; 
v_unused_2446_ = lean_ctor_get(v_s_2428_, 2);
lean_dec(v_unused_2446_);
v___x_2439_ = v_s_2428_;
v_isShared_2440_ = v_isSharedCheck_2445_;
goto v_resetjp_2438_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2437_);
lean_inc(v_fieldInst_x3f_2436_);
lean_inc(v_noZeroDivInst_x3f_2435_);
lean_inc(v_commRingInst_2434_);
lean_inc(v_commSemiringInst_2433_);
lean_inc(v_semiringId_x3f_2432_);
lean_inc(v_zpowFn_x3f_2431_);
lean_inc(v_invFn_x3f_2430_);
lean_inc(v_toRing_2429_);
lean_dec(v_s_2428_);
v___x_2439_ = lean_box(0);
v_isShared_2440_ = v_isSharedCheck_2445_;
goto v_resetjp_2438_;
}
v_resetjp_2438_:
{
lean_object* v___x_2441_; lean_object* v___x_2443_; 
v___x_2441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2441_, 0, v_divFn_2427_);
if (v_isShared_2440_ == 0)
{
lean_ctor_set(v___x_2439_, 2, v___x_2441_);
v___x_2443_ = v___x_2439_;
goto v_reusejp_2442_;
}
else
{
lean_object* v_reuseFailAlloc_2444_; 
v_reuseFailAlloc_2444_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2444_, 0, v_toRing_2429_);
lean_ctor_set(v_reuseFailAlloc_2444_, 1, v_invFn_x3f_2430_);
lean_ctor_set(v_reuseFailAlloc_2444_, 2, v___x_2441_);
lean_ctor_set(v_reuseFailAlloc_2444_, 3, v_zpowFn_x3f_2431_);
lean_ctor_set(v_reuseFailAlloc_2444_, 4, v_semiringId_x3f_2432_);
lean_ctor_set(v_reuseFailAlloc_2444_, 5, v_commSemiringInst_2433_);
lean_ctor_set(v_reuseFailAlloc_2444_, 6, v_commRingInst_2434_);
lean_ctor_set(v_reuseFailAlloc_2444_, 7, v_noZeroDivInst_x3f_2435_);
lean_ctor_set(v_reuseFailAlloc_2444_, 8, v_fieldInst_x3f_2436_);
lean_ctor_set(v_reuseFailAlloc_2444_, 9, v_powIdentityInst_x3f_2437_);
v___x_2443_ = v_reuseFailAlloc_2444_;
goto v_reusejp_2442_;
}
v_reusejp_2442_:
{
return v___x_2443_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__1(lean_object* v_toPure_2447_, lean_object* v_divFn_2448_, lean_object* v_____r_2449_){
_start:
{
lean_object* v___x_2450_; 
v___x_2450_ = lean_apply_2(v_toPure_2447_, lean_box(0), v_divFn_2448_);
return v___x_2450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__2(lean_object* v_toPure_2451_, lean_object* v_modifyCommRing_2452_, lean_object* v_toBind_2453_, lean_object* v_divFn_2454_){
_start:
{
lean_object* v___f_2455_; lean_object* v___f_2456_; lean_object* v___x_2457_; lean_object* v___x_2458_; 
lean_inc_ref(v_divFn_2454_);
v___f_2455_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2455_, 0, v_divFn_2454_);
v___f_2456_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2456_, 0, v_toPure_2451_);
lean_closure_set(v___f_2456_, 1, v_divFn_2454_);
v___x_2457_ = lean_apply_1(v_modifyCommRing_2452_, v___f_2455_);
v___x_2458_ = lean_apply_4(v_toBind_2453_, lean_box(0), lean_box(0), v___x_2457_, v___f_2456_);
return v___x_2458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3(lean_object* v_toPure_2475_, lean_object* v_inst_2476_, lean_object* v_inst_2477_, lean_object* v_inst_2478_, lean_object* v_inst_2479_, lean_object* v_toBind_2480_, lean_object* v___f_2481_, lean_object* v_ring_2482_){
_start:
{
lean_object* v_fieldInst_x3f_2483_; 
v_fieldInst_x3f_2483_ = lean_ctor_get(v_ring_2482_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2483_) == 1)
{
lean_object* v_divFn_x3f_2484_; 
lean_inc_ref(v_fieldInst_x3f_2483_);
v_divFn_x3f_2484_ = lean_ctor_get(v_ring_2482_, 2);
if (lean_obj_tag(v_divFn_x3f_2484_) == 1)
{
lean_object* v_val_2485_; lean_object* v___x_2486_; 
lean_inc_ref(v_divFn_x3f_2484_);
lean_dec_ref_known(v_fieldInst_x3f_2483_, 1);
lean_dec_ref(v_ring_2482_);
lean_dec(v___f_2481_);
lean_dec(v_toBind_2480_);
lean_dec_ref(v_inst_2479_);
lean_dec_ref(v_inst_2478_);
lean_dec_ref(v_inst_2477_);
lean_dec(v_inst_2476_);
v_val_2485_ = lean_ctor_get(v_divFn_x3f_2484_, 0);
lean_inc(v_val_2485_);
lean_dec_ref_known(v_divFn_x3f_2484_, 1);
v___x_2486_ = lean_apply_2(v_toPure_2475_, lean_box(0), v_val_2485_);
return v___x_2486_;
}
else
{
lean_object* v_toRing_2487_; lean_object* v_val_2488_; lean_object* v_type_2489_; lean_object* v_u_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v_expectedInst_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; 
lean_dec(v_toPure_2475_);
v_toRing_2487_ = lean_ctor_get(v_ring_2482_, 0);
lean_inc_ref(v_toRing_2487_);
lean_dec_ref(v_ring_2482_);
v_val_2488_ = lean_ctor_get(v_fieldInst_x3f_2483_, 0);
lean_inc(v_val_2488_);
lean_dec_ref_known(v_fieldInst_x3f_2483_, 1);
v_type_2489_ = lean_ctor_get(v_toRing_2487_, 1);
lean_inc_ref_n(v_type_2489_, 3);
v_u_2490_ = lean_ctor_get(v_toRing_2487_, 2);
lean_inc_n(v_u_2490_, 2);
lean_dec_ref(v_toRing_2487_);
v___x_2491_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__1));
v___x_2492_ = lean_box(0);
v___x_2493_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2493_, 0, v_u_2490_);
lean_ctor_set(v___x_2493_, 1, v___x_2492_);
lean_inc_ref(v___x_2493_);
v___x_2494_ = l_Lean_mkConst(v___x_2491_, v___x_2493_);
v___x_2495_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__3));
v___x_2496_ = l_Lean_mkConst(v___x_2495_, v___x_2493_);
v___x_2497_ = l_Lean_mkAppB(v___x_2496_, v_type_2489_, v_val_2488_);
v_expectedInst_2498_ = l_Lean_mkAppB(v___x_2494_, v_type_2489_, v___x_2497_);
v___x_2499_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__5));
v___x_2500_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3___closed__7));
v___x_2501_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2476_, v_inst_2477_, v_inst_2478_, v_inst_2479_, v_type_2489_, v_u_2490_, v___x_2499_, v___x_2500_, v_expectedInst_2498_);
v___x_2502_ = lean_apply_4(v_toBind_2480_, lean_box(0), lean_box(0), v___x_2501_, v___f_2481_);
return v___x_2502_;
}
}
else
{
lean_object* v_toRing_2503_; lean_object* v_type_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; 
lean_dec(v___f_2481_);
lean_dec(v_toBind_2480_);
lean_dec_ref(v_inst_2479_);
lean_dec(v_inst_2476_);
lean_dec(v_toPure_2475_);
v_toRing_2503_ = lean_ctor_get(v_ring_2482_, 0);
lean_inc_ref(v_toRing_2503_);
lean_dec_ref(v_ring_2482_);
v_type_2504_ = lean_ctor_get(v_toRing_2503_, 1);
lean_inc_ref(v_type_2504_);
lean_dec_ref(v_toRing_2503_);
v___x_2505_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2506_ = l_Lean_indentExpr(v_type_2504_);
v___x_2507_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2507_, 0, v___x_2505_);
lean_ctor_set(v___x_2507_, 1, v___x_2506_);
v___x_2508_ = l_Lean_throwError___redArg(v_inst_2478_, v_inst_2477_, v___x_2507_);
return v___x_2508_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn___redArg(lean_object* v_inst_2509_, lean_object* v_inst_2510_, lean_object* v_inst_2511_, lean_object* v_inst_2512_, lean_object* v_inst_2513_){
_start:
{
lean_object* v_toApplicative_2514_; lean_object* v_toBind_2515_; lean_object* v_getCommRing_2516_; lean_object* v_modifyCommRing_2517_; lean_object* v_toPure_2518_; lean_object* v___f_2519_; lean_object* v___f_2520_; lean_object* v___x_2521_; 
v_toApplicative_2514_ = lean_ctor_get(v_inst_2511_, 0);
v_toBind_2515_ = lean_ctor_get(v_inst_2511_, 1);
lean_inc_n(v_toBind_2515_, 3);
v_getCommRing_2516_ = lean_ctor_get(v_inst_2513_, 0);
lean_inc(v_getCommRing_2516_);
v_modifyCommRing_2517_ = lean_ctor_get(v_inst_2513_, 1);
lean_inc(v_modifyCommRing_2517_);
lean_dec_ref(v_inst_2513_);
v_toPure_2518_ = lean_ctor_get(v_toApplicative_2514_, 1);
lean_inc_n(v_toPure_2518_, 2);
v___f_2519_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2519_, 0, v_toPure_2518_);
lean_closure_set(v___f_2519_, 1, v_modifyCommRing_2517_);
lean_closure_set(v___f_2519_, 2, v_toBind_2515_);
v___f_2520_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getDivFn___redArg___lam__3), 8, 7);
lean_closure_set(v___f_2520_, 0, v_toPure_2518_);
lean_closure_set(v___f_2520_, 1, v_inst_2509_);
lean_closure_set(v___f_2520_, 2, v_inst_2510_);
lean_closure_set(v___f_2520_, 3, v_inst_2511_);
lean_closure_set(v___f_2520_, 4, v_inst_2512_);
lean_closure_set(v___f_2520_, 5, v_toBind_2515_);
lean_closure_set(v___f_2520_, 6, v___f_2519_);
v___x_2521_ = lean_apply_4(v_toBind_2515_, lean_box(0), lean_box(0), v_getCommRing_2516_, v___f_2520_);
return v___x_2521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getDivFn(lean_object* v_m_2522_, lean_object* v_inst_2523_, lean_object* v_inst_2524_, lean_object* v_inst_2525_, lean_object* v_inst_2526_, lean_object* v_inst_2527_){
_start:
{
lean_object* v___x_2528_; 
v___x_2528_ = l_Lean_Meta_Sym_Arith_getDivFn___redArg(v_inst_2523_, v_inst_2524_, v_inst_2525_, v_inst_2526_, v_inst_2527_);
return v___x_2528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__0(lean_object* v_zpowFn_2529_, lean_object* v_s_2530_){
_start:
{
lean_object* v_toRing_2531_; lean_object* v_invFn_x3f_2532_; lean_object* v_divFn_x3f_2533_; lean_object* v_semiringId_x3f_2534_; lean_object* v_commSemiringInst_2535_; lean_object* v_commRingInst_2536_; lean_object* v_noZeroDivInst_x3f_2537_; lean_object* v_fieldInst_x3f_2538_; lean_object* v_powIdentityInst_x3f_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2547_; 
v_toRing_2531_ = lean_ctor_get(v_s_2530_, 0);
v_invFn_x3f_2532_ = lean_ctor_get(v_s_2530_, 1);
v_divFn_x3f_2533_ = lean_ctor_get(v_s_2530_, 2);
v_semiringId_x3f_2534_ = lean_ctor_get(v_s_2530_, 4);
v_commSemiringInst_2535_ = lean_ctor_get(v_s_2530_, 5);
v_commRingInst_2536_ = lean_ctor_get(v_s_2530_, 6);
v_noZeroDivInst_x3f_2537_ = lean_ctor_get(v_s_2530_, 7);
v_fieldInst_x3f_2538_ = lean_ctor_get(v_s_2530_, 8);
v_powIdentityInst_x3f_2539_ = lean_ctor_get(v_s_2530_, 9);
v_isSharedCheck_2547_ = !lean_is_exclusive(v_s_2530_);
if (v_isSharedCheck_2547_ == 0)
{
lean_object* v_unused_2548_; 
v_unused_2548_ = lean_ctor_get(v_s_2530_, 3);
lean_dec(v_unused_2548_);
v___x_2541_ = v_s_2530_;
v_isShared_2542_ = v_isSharedCheck_2547_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_powIdentityInst_x3f_2539_);
lean_inc(v_fieldInst_x3f_2538_);
lean_inc(v_noZeroDivInst_x3f_2537_);
lean_inc(v_commRingInst_2536_);
lean_inc(v_commSemiringInst_2535_);
lean_inc(v_semiringId_x3f_2534_);
lean_inc(v_divFn_x3f_2533_);
lean_inc(v_invFn_x3f_2532_);
lean_inc(v_toRing_2531_);
lean_dec(v_s_2530_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2547_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v___x_2543_; lean_object* v___x_2545_; 
v___x_2543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2543_, 0, v_zpowFn_2529_);
if (v_isShared_2542_ == 0)
{
lean_ctor_set(v___x_2541_, 3, v___x_2543_);
v___x_2545_ = v___x_2541_;
goto v_reusejp_2544_;
}
else
{
lean_object* v_reuseFailAlloc_2546_; 
v_reuseFailAlloc_2546_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2546_, 0, v_toRing_2531_);
lean_ctor_set(v_reuseFailAlloc_2546_, 1, v_invFn_x3f_2532_);
lean_ctor_set(v_reuseFailAlloc_2546_, 2, v_divFn_x3f_2533_);
lean_ctor_set(v_reuseFailAlloc_2546_, 3, v___x_2543_);
lean_ctor_set(v_reuseFailAlloc_2546_, 4, v_semiringId_x3f_2534_);
lean_ctor_set(v_reuseFailAlloc_2546_, 5, v_commSemiringInst_2535_);
lean_ctor_set(v_reuseFailAlloc_2546_, 6, v_commRingInst_2536_);
lean_ctor_set(v_reuseFailAlloc_2546_, 7, v_noZeroDivInst_x3f_2537_);
lean_ctor_set(v_reuseFailAlloc_2546_, 8, v_fieldInst_x3f_2538_);
lean_ctor_set(v_reuseFailAlloc_2546_, 9, v_powIdentityInst_x3f_2539_);
v___x_2545_ = v_reuseFailAlloc_2546_;
goto v_reusejp_2544_;
}
v_reusejp_2544_:
{
return v___x_2545_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__1(lean_object* v_toPure_2549_, lean_object* v_zpowFn_2550_, lean_object* v_____r_2551_){
_start:
{
lean_object* v___x_2552_; 
v___x_2552_ = lean_apply_2(v_toPure_2549_, lean_box(0), v_zpowFn_2550_);
return v___x_2552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__2(lean_object* v_toPure_2553_, lean_object* v_modifyCommRing_2554_, lean_object* v_toBind_2555_, lean_object* v_zpowFn_2556_){
_start:
{
lean_object* v___f_2557_; lean_object* v___f_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; 
lean_inc_ref(v_zpowFn_2556_);
v___f_2557_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2557_, 0, v_zpowFn_2556_);
v___f_2558_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2558_, 0, v_toPure_2553_);
lean_closure_set(v___f_2558_, 1, v_zpowFn_2556_);
v___x_2559_ = lean_apply_1(v_modifyCommRing_2554_, v___f_2557_);
v___x_2560_ = lean_apply_4(v_toBind_2555_, lean_box(0), lean_box(0), v___x_2559_, v___f_2558_);
return v___x_2560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__3(lean_object* v_inst_2561_, lean_object* v___x_2562_, lean_object* v___x_2563_, lean_object* v_type_2564_, lean_object* v___x_2565_, lean_object* v_inst_2566_, lean_object* v_toBind_2567_, lean_object* v___f_2568_, lean_object* v_____r_2569_){
_start:
{
lean_object* v_canonExpr_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; 
v_canonExpr_2570_ = lean_ctor_get(v_inst_2561_, 0);
lean_inc(v_canonExpr_2570_);
lean_dec_ref(v_inst_2561_);
v___x_2571_ = l_Lean_mkConst(v___x_2562_, v___x_2563_);
lean_inc_ref(v_type_2564_);
v___x_2572_ = l_Lean_mkApp4(v___x_2571_, v_type_2564_, v___x_2565_, v_type_2564_, v_inst_2566_);
v___x_2573_ = lean_apply_1(v_canonExpr_2570_, v___x_2572_);
v___x_2574_ = lean_apply_4(v_toBind_2567_, lean_box(0), lean_box(0), v___x_2573_, v___f_2568_);
return v___x_2574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4(lean_object* v___x_2581_, lean_object* v_inst_2582_, lean_object* v___x_2583_, lean_object* v_type_2584_, lean_object* v___x_2585_, lean_object* v_toBind_2586_, lean_object* v___f_2587_, lean_object* v___x_2588_, lean_object* v_val_2589_, lean_object* v_inst_2590_, lean_object* v_inst_2591_){
_start:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___f_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; 
v___x_2592_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___lam__1___closed__4));
v___x_2593_ = l_Lean_Name_mkStr2(v___x_2581_, v___x_2592_);
lean_inc(v_toBind_2586_);
lean_inc_ref(v_inst_2591_);
lean_inc_ref(v_type_2584_);
lean_inc(v___x_2593_);
v___f_2594_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__3), 9, 8);
lean_closure_set(v___f_2594_, 0, v_inst_2582_);
lean_closure_set(v___f_2594_, 1, v___x_2593_);
lean_closure_set(v___f_2594_, 2, v___x_2583_);
lean_closure_set(v___f_2594_, 3, v_type_2584_);
lean_closure_set(v___f_2594_, 4, v___x_2585_);
lean_closure_set(v___f_2594_, 5, v_inst_2591_);
lean_closure_set(v___f_2594_, 6, v_toBind_2586_);
lean_closure_set(v___f_2594_, 7, v___f_2587_);
v___x_2595_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4___closed__1));
v___x_2596_ = l_Lean_mkConst(v___x_2595_, v___x_2588_);
v___x_2597_ = l_Lean_mkAppB(v___x_2596_, v_type_2584_, v_val_2589_);
v___x_2598_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst___boxed), 8, 3);
lean_closure_set(v___x_2598_, 0, v___x_2593_);
lean_closure_set(v___x_2598_, 1, v_inst_2591_);
lean_closure_set(v___x_2598_, 2, v___x_2597_);
v___x_2599_ = lean_apply_2(v_inst_2590_, lean_box(0), v___x_2598_);
v___x_2600_ = lean_apply_4(v_toBind_2586_, lean_box(0), lean_box(0), v___x_2599_, v___f_2594_);
return v___x_2600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__5(lean_object* v_toPure_2601_, lean_object* v_inst_2602_, lean_object* v_toBind_2603_, lean_object* v___f_2604_, lean_object* v_inst_2605_, lean_object* v_inst_2606_, lean_object* v_inst_2607_, lean_object* v_ring_2608_){
_start:
{
lean_object* v_fieldInst_x3f_2609_; 
v_fieldInst_x3f_2609_ = lean_ctor_get(v_ring_2608_, 8);
if (lean_obj_tag(v_fieldInst_x3f_2609_) == 1)
{
lean_object* v_zpowFn_x3f_2610_; 
lean_inc_ref(v_fieldInst_x3f_2609_);
v_zpowFn_x3f_2610_ = lean_ctor_get(v_ring_2608_, 3);
if (lean_obj_tag(v_zpowFn_x3f_2610_) == 1)
{
lean_object* v_val_2611_; lean_object* v___x_2612_; 
lean_inc_ref(v_zpowFn_x3f_2610_);
lean_dec_ref_known(v_fieldInst_x3f_2609_, 1);
lean_dec_ref(v_ring_2608_);
lean_dec_ref(v_inst_2607_);
lean_dec_ref(v_inst_2606_);
lean_dec(v_inst_2605_);
lean_dec(v___f_2604_);
lean_dec(v_toBind_2603_);
lean_dec_ref(v_inst_2602_);
v_val_2611_ = lean_ctor_get(v_zpowFn_x3f_2610_, 0);
lean_inc(v_val_2611_);
lean_dec_ref_known(v_zpowFn_x3f_2610_, 1);
v___x_2612_ = lean_apply_2(v_toPure_2601_, lean_box(0), v_val_2611_);
return v___x_2612_;
}
else
{
lean_object* v_toRing_2613_; lean_object* v_val_2614_; lean_object* v_type_2615_; lean_object* v_u_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___f_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; 
lean_dec(v_toPure_2601_);
v_toRing_2613_ = lean_ctor_get(v_ring_2608_, 0);
lean_inc_ref(v_toRing_2613_);
lean_dec_ref(v_ring_2608_);
v_val_2614_ = lean_ctor_get(v_fieldInst_x3f_2609_, 0);
lean_inc(v_val_2614_);
lean_dec_ref_known(v_fieldInst_x3f_2609_, 1);
v_type_2615_ = lean_ctor_get(v_toRing_2613_, 1);
lean_inc_ref_n(v_type_2615_, 3);
v_u_2616_ = lean_ctor_get(v_toRing_2613_, 2);
lean_inc_n(v_u_2616_, 2);
lean_dec_ref(v_toRing_2613_);
v___x_2617_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__0));
v___x_2618_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__1));
v___x_2619_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg___closed__2);
v___x_2620_ = lean_box(0);
v___x_2621_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2621_, 0, v_u_2616_);
lean_ctor_set(v___x_2621_, 1, v___x_2620_);
lean_inc_ref(v___x_2621_);
v___x_2622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2619_);
lean_ctor_set(v___x_2622_, 1, v___x_2621_);
v___x_2623_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2623_, 0, v_u_2616_);
lean_ctor_set(v___x_2623_, 1, v___x_2622_);
lean_inc_ref(v___x_2623_);
v___x_2624_ = l_Lean_mkConst(v___x_2618_, v___x_2623_);
v___x_2625_ = l_Lean_Int_mkType;
lean_inc(v_toBind_2603_);
lean_inc_ref(v_inst_2602_);
v___f_2626_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__4), 11, 10);
lean_closure_set(v___f_2626_, 0, v___x_2617_);
lean_closure_set(v___f_2626_, 1, v_inst_2602_);
lean_closure_set(v___f_2626_, 2, v___x_2623_);
lean_closure_set(v___f_2626_, 3, v_type_2615_);
lean_closure_set(v___f_2626_, 4, v___x_2625_);
lean_closure_set(v___f_2626_, 5, v_toBind_2603_);
lean_closure_set(v___f_2626_, 6, v___f_2604_);
lean_closure_set(v___f_2626_, 7, v___x_2621_);
lean_closure_set(v___f_2626_, 8, v_val_2614_);
lean_closure_set(v___f_2626_, 9, v_inst_2605_);
v___x_2627_ = l_Lean_mkApp3(v___x_2624_, v_type_2615_, v___x_2625_, v_type_2615_);
v___x_2628_ = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___redArg(v_inst_2606_, v_inst_2607_, v_inst_2602_, v___x_2627_);
v___x_2629_ = lean_apply_4(v_toBind_2603_, lean_box(0), lean_box(0), v___x_2628_, v___f_2626_);
return v___x_2629_;
}
}
else
{
lean_object* v_toRing_2630_; lean_object* v_type_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
lean_dec(v_inst_2605_);
lean_dec(v___f_2604_);
lean_dec(v_toBind_2603_);
lean_dec_ref(v_inst_2602_);
lean_dec(v_toPure_2601_);
v_toRing_2630_ = lean_ctor_get(v_ring_2608_, 0);
lean_inc_ref(v_toRing_2630_);
lean_dec_ref(v_ring_2608_);
v_type_2631_ = lean_ctor_get(v_toRing_2630_, 1);
lean_inc_ref(v_type_2631_);
lean_dec_ref(v_toRing_2630_);
v___x_2632_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8, &l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8_once, _init_l_Lean_Meta_Sym_Arith_getInvFn___redArg___lam__3___closed__8);
v___x_2633_ = l_Lean_indentExpr(v_type_2631_);
v___x_2634_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2634_, 0, v___x_2632_);
lean_ctor_set(v___x_2634_, 1, v___x_2633_);
v___x_2635_ = l_Lean_throwError___redArg(v_inst_2606_, v_inst_2607_, v___x_2634_);
return v___x_2635_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn___redArg(lean_object* v_inst_2636_, lean_object* v_inst_2637_, lean_object* v_inst_2638_, lean_object* v_inst_2639_, lean_object* v_inst_2640_){
_start:
{
lean_object* v_toApplicative_2641_; lean_object* v_toBind_2642_; lean_object* v_getCommRing_2643_; lean_object* v_modifyCommRing_2644_; lean_object* v_toPure_2645_; lean_object* v___f_2646_; lean_object* v___f_2647_; lean_object* v___x_2648_; 
v_toApplicative_2641_ = lean_ctor_get(v_inst_2638_, 0);
v_toBind_2642_ = lean_ctor_get(v_inst_2638_, 1);
lean_inc_n(v_toBind_2642_, 3);
v_getCommRing_2643_ = lean_ctor_get(v_inst_2640_, 0);
lean_inc(v_getCommRing_2643_);
v_modifyCommRing_2644_ = lean_ctor_get(v_inst_2640_, 1);
lean_inc(v_modifyCommRing_2644_);
lean_dec_ref(v_inst_2640_);
v_toPure_2645_ = lean_ctor_get(v_toApplicative_2641_, 1);
lean_inc_n(v_toPure_2645_, 2);
v___f_2646_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2646_, 0, v_toPure_2645_);
lean_closure_set(v___f_2646_, 1, v_modifyCommRing_2644_);
lean_closure_set(v___f_2646_, 2, v_toBind_2642_);
v___f_2647_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getZPowFn___redArg___lam__5), 8, 7);
lean_closure_set(v___f_2647_, 0, v_toPure_2645_);
lean_closure_set(v___f_2647_, 1, v_inst_2639_);
lean_closure_set(v___f_2647_, 2, v_toBind_2642_);
lean_closure_set(v___f_2647_, 3, v___f_2646_);
lean_closure_set(v___f_2647_, 4, v_inst_2636_);
lean_closure_set(v___f_2647_, 5, v_inst_2638_);
lean_closure_set(v___f_2647_, 6, v_inst_2637_);
v___x_2648_ = lean_apply_4(v_toBind_2642_, lean_box(0), lean_box(0), v_getCommRing_2643_, v___f_2647_);
return v___x_2648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getZPowFn(lean_object* v_m_2649_, lean_object* v_inst_2650_, lean_object* v_inst_2651_, lean_object* v_inst_2652_, lean_object* v_inst_2653_, lean_object* v_inst_2654_){
_start:
{
lean_object* v___x_2655_; 
v___x_2655_ = l_Lean_Meta_Sym_Arith_getZPowFn___redArg(v_inst_2650_, v_inst_2651_, v_inst_2652_, v_inst_2653_, v_inst_2654_);
return v___x_2655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__0(lean_object* v_fn_2656_, lean_object* v_s_2657_){
_start:
{
lean_object* v_id_2658_; lean_object* v_type_2659_; lean_object* v_u_2660_; lean_object* v_semiringInst_2661_; lean_object* v_charInst_x3f_2662_; uint8_t v_symbolicChar_2663_; lean_object* v_addFn_x3f_2664_; lean_object* v_mulFn_x3f_2665_; lean_object* v_powFn_x3f_2666_; lean_object* v_natCastFn_x3f_2667_; lean_object* v___x_2669_; uint8_t v_isShared_2670_; uint8_t v_isSharedCheck_2675_; 
v_id_2658_ = lean_ctor_get(v_s_2657_, 0);
v_type_2659_ = lean_ctor_get(v_s_2657_, 1);
v_u_2660_ = lean_ctor_get(v_s_2657_, 2);
v_semiringInst_2661_ = lean_ctor_get(v_s_2657_, 3);
v_charInst_x3f_2662_ = lean_ctor_get(v_s_2657_, 4);
v_symbolicChar_2663_ = lean_ctor_get_uint8(v_s_2657_, sizeof(void*)*10);
v_addFn_x3f_2664_ = lean_ctor_get(v_s_2657_, 5);
v_mulFn_x3f_2665_ = lean_ctor_get(v_s_2657_, 6);
v_powFn_x3f_2666_ = lean_ctor_get(v_s_2657_, 7);
v_natCastFn_x3f_2667_ = lean_ctor_get(v_s_2657_, 8);
v_isSharedCheck_2675_ = !lean_is_exclusive(v_s_2657_);
if (v_isSharedCheck_2675_ == 0)
{
lean_object* v_unused_2676_; 
v_unused_2676_ = lean_ctor_get(v_s_2657_, 9);
lean_dec(v_unused_2676_);
v___x_2669_ = v_s_2657_;
v_isShared_2670_ = v_isSharedCheck_2675_;
goto v_resetjp_2668_;
}
else
{
lean_inc(v_natCastFn_x3f_2667_);
lean_inc(v_powFn_x3f_2666_);
lean_inc(v_mulFn_x3f_2665_);
lean_inc(v_addFn_x3f_2664_);
lean_inc(v_charInst_x3f_2662_);
lean_inc(v_semiringInst_2661_);
lean_inc(v_u_2660_);
lean_inc(v_type_2659_);
lean_inc(v_id_2658_);
lean_dec(v_s_2657_);
v___x_2669_ = lean_box(0);
v_isShared_2670_ = v_isSharedCheck_2675_;
goto v_resetjp_2668_;
}
v_resetjp_2668_:
{
lean_object* v___x_2671_; lean_object* v___x_2673_; 
v___x_2671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2671_, 0, v_fn_2656_);
if (v_isShared_2670_ == 0)
{
lean_ctor_set(v___x_2669_, 9, v___x_2671_);
v___x_2673_ = v___x_2669_;
goto v_reusejp_2672_;
}
else
{
lean_object* v_reuseFailAlloc_2674_; 
v_reuseFailAlloc_2674_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2674_, 0, v_id_2658_);
lean_ctor_set(v_reuseFailAlloc_2674_, 1, v_type_2659_);
lean_ctor_set(v_reuseFailAlloc_2674_, 2, v_u_2660_);
lean_ctor_set(v_reuseFailAlloc_2674_, 3, v_semiringInst_2661_);
lean_ctor_set(v_reuseFailAlloc_2674_, 4, v_charInst_x3f_2662_);
lean_ctor_set(v_reuseFailAlloc_2674_, 5, v_addFn_x3f_2664_);
lean_ctor_set(v_reuseFailAlloc_2674_, 6, v_mulFn_x3f_2665_);
lean_ctor_set(v_reuseFailAlloc_2674_, 7, v_powFn_x3f_2666_);
lean_ctor_set(v_reuseFailAlloc_2674_, 8, v_natCastFn_x3f_2667_);
lean_ctor_set(v_reuseFailAlloc_2674_, 9, v___x_2671_);
lean_ctor_set_uint8(v_reuseFailAlloc_2674_, sizeof(void*)*10, v_symbolicChar_2663_);
v___x_2673_ = v_reuseFailAlloc_2674_;
goto v_reusejp_2672_;
}
v_reusejp_2672_:
{
return v___x_2673_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__2(lean_object* v_toPure_2677_, lean_object* v_modifySemiring_2678_, lean_object* v_toBind_2679_, lean_object* v_fn_2680_){
_start:
{
lean_object* v___f_2681_; lean_object* v___f_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; 
lean_inc_ref(v_fn_2680_);
v___f_2681_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2681_, 0, v_fn_2680_);
v___f_2682_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2682_, 0, v_toPure_2677_);
lean_closure_set(v___f_2682_, 1, v_fn_2680_);
v___x_2683_ = lean_apply_1(v_modifySemiring_2678_, v___f_2681_);
v___x_2684_ = lean_apply_4(v_toBind_2679_, lean_box(0), lean_box(0), v___x_2683_, v___f_2682_);
return v___x_2684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__1(lean_object* v_toPure_2685_, lean_object* v_inst_2686_, lean_object* v_inst_2687_, lean_object* v_inst_2688_, lean_object* v_toBind_2689_, lean_object* v___f_2690_, lean_object* v_sr_2691_){
_start:
{
lean_object* v_natSMulFn_x3f_2692_; 
v_natSMulFn_x3f_2692_ = lean_ctor_get(v_sr_2691_, 9);
if (lean_obj_tag(v_natSMulFn_x3f_2692_) == 1)
{
lean_object* v_val_2693_; lean_object* v___x_2694_; 
lean_inc_ref(v_natSMulFn_x3f_2692_);
lean_dec_ref(v_sr_2691_);
lean_dec(v___f_2690_);
lean_dec(v_toBind_2689_);
lean_dec_ref(v_inst_2688_);
lean_dec_ref(v_inst_2687_);
lean_dec(v_inst_2686_);
v_val_2693_ = lean_ctor_get(v_natSMulFn_x3f_2692_, 0);
lean_inc(v_val_2693_);
lean_dec_ref_known(v_natSMulFn_x3f_2692_, 1);
v___x_2694_ = lean_apply_2(v_toPure_2685_, lean_box(0), v_val_2693_);
return v___x_2694_;
}
else
{
lean_object* v_type_2695_; lean_object* v_u_2696_; lean_object* v_semiringInst_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; 
lean_dec(v_toPure_2685_);
v_type_2695_ = lean_ctor_get(v_sr_2691_, 1);
lean_inc_ref_n(v_type_2695_, 2);
v_u_2696_ = lean_ctor_get(v_sr_2691_, 2);
lean_inc_n(v_u_2696_, 2);
v_semiringInst_2697_ = lean_ctor_get(v_sr_2691_, 3);
lean_inc_ref(v_semiringInst_2697_);
lean_dec_ref(v_sr_2691_);
v___x_2698_ = l_Lean_Nat_mkType;
v___x_2699_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getNatSMulFn___redArg___lam__3___closed__0));
v___x_2700_ = lean_box(0);
v___x_2701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2701_, 0, v_u_2696_);
lean_ctor_set(v___x_2701_, 1, v___x_2700_);
v___x_2702_ = l_Lean_mkConst(v___x_2699_, v___x_2701_);
v___x_2703_ = l_Lean_mkAppB(v___x_2702_, v_type_2695_, v_semiringInst_2697_);
v___x_2704_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___redArg(v_inst_2686_, v_inst_2687_, v_inst_2688_, v_u_2696_, v_type_2695_, v___x_2698_, v___x_2703_);
v___x_2705_ = lean_apply_4(v_toBind_2689_, lean_box(0), lean_box(0), v___x_2704_, v___f_2690_);
return v___x_2705_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg(lean_object* v_inst_2706_, lean_object* v_inst_2707_, lean_object* v_inst_2708_, lean_object* v_inst_2709_){
_start:
{
lean_object* v_toApplicative_2710_; lean_object* v_toBind_2711_; lean_object* v_getSemiring_2712_; lean_object* v_modifySemiring_2713_; lean_object* v_toPure_2714_; lean_object* v___f_2715_; lean_object* v___f_2716_; lean_object* v___x_2717_; 
v_toApplicative_2710_ = lean_ctor_get(v_inst_2707_, 0);
v_toBind_2711_ = lean_ctor_get(v_inst_2707_, 1);
lean_inc_n(v_toBind_2711_, 3);
v_getSemiring_2712_ = lean_ctor_get(v_inst_2709_, 0);
lean_inc(v_getSemiring_2712_);
v_modifySemiring_2713_ = lean_ctor_get(v_inst_2709_, 1);
lean_inc(v_modifySemiring_2713_);
lean_dec_ref(v_inst_2709_);
v_toPure_2714_ = lean_ctor_get(v_toApplicative_2710_, 1);
lean_inc_n(v_toPure_2714_, 2);
v___f_2715_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2715_, 0, v_toPure_2714_);
lean_closure_set(v___f_2715_, 1, v_modifySemiring_2713_);
lean_closure_set(v___f_2715_, 2, v_toBind_2711_);
v___f_2716_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2716_, 0, v_toPure_2714_);
lean_closure_set(v___f_2716_, 1, v_inst_2706_);
lean_closure_set(v___f_2716_, 2, v_inst_2707_);
lean_closure_set(v___f_2716_, 3, v_inst_2708_);
lean_closure_set(v___f_2716_, 4, v_toBind_2711_);
lean_closure_set(v___f_2716_, 5, v___f_2715_);
v___x_2717_ = lean_apply_4(v_toBind_2711_, lean_box(0), lean_box(0), v_getSemiring_2712_, v___f_2716_);
return v___x_2717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatSMulFn_x27(lean_object* v_m_2718_, lean_object* v_inst_2719_, lean_object* v_inst_2720_, lean_object* v_inst_2721_, lean_object* v_inst_2722_){
_start:
{
lean_object* v___x_2723_; 
v___x_2723_ = l_Lean_Meta_Sym_Arith_getNatSMulFn_x27___redArg(v_inst_2719_, v_inst_2720_, v_inst_2721_, v_inst_2722_);
return v___x_2723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__0(lean_object* v_addFn_2724_, lean_object* v_s_2725_){
_start:
{
lean_object* v_id_2726_; lean_object* v_type_2727_; lean_object* v_u_2728_; lean_object* v_semiringInst_2729_; lean_object* v_charInst_x3f_2730_; uint8_t v_symbolicChar_2731_; lean_object* v_mulFn_x3f_2732_; lean_object* v_powFn_x3f_2733_; lean_object* v_natCastFn_x3f_2734_; lean_object* v_natSMulFn_x3f_2735_; lean_object* v___x_2737_; uint8_t v_isShared_2738_; uint8_t v_isSharedCheck_2743_; 
v_id_2726_ = lean_ctor_get(v_s_2725_, 0);
v_type_2727_ = lean_ctor_get(v_s_2725_, 1);
v_u_2728_ = lean_ctor_get(v_s_2725_, 2);
v_semiringInst_2729_ = lean_ctor_get(v_s_2725_, 3);
v_charInst_x3f_2730_ = lean_ctor_get(v_s_2725_, 4);
v_symbolicChar_2731_ = lean_ctor_get_uint8(v_s_2725_, sizeof(void*)*10);
v_mulFn_x3f_2732_ = lean_ctor_get(v_s_2725_, 6);
v_powFn_x3f_2733_ = lean_ctor_get(v_s_2725_, 7);
v_natCastFn_x3f_2734_ = lean_ctor_get(v_s_2725_, 8);
v_natSMulFn_x3f_2735_ = lean_ctor_get(v_s_2725_, 9);
v_isSharedCheck_2743_ = !lean_is_exclusive(v_s_2725_);
if (v_isSharedCheck_2743_ == 0)
{
lean_object* v_unused_2744_; 
v_unused_2744_ = lean_ctor_get(v_s_2725_, 5);
lean_dec(v_unused_2744_);
v___x_2737_ = v_s_2725_;
v_isShared_2738_ = v_isSharedCheck_2743_;
goto v_resetjp_2736_;
}
else
{
lean_inc(v_natSMulFn_x3f_2735_);
lean_inc(v_natCastFn_x3f_2734_);
lean_inc(v_powFn_x3f_2733_);
lean_inc(v_mulFn_x3f_2732_);
lean_inc(v_charInst_x3f_2730_);
lean_inc(v_semiringInst_2729_);
lean_inc(v_u_2728_);
lean_inc(v_type_2727_);
lean_inc(v_id_2726_);
lean_dec(v_s_2725_);
v___x_2737_ = lean_box(0);
v_isShared_2738_ = v_isSharedCheck_2743_;
goto v_resetjp_2736_;
}
v_resetjp_2736_:
{
lean_object* v___x_2739_; lean_object* v___x_2741_; 
v___x_2739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2739_, 0, v_addFn_2724_);
if (v_isShared_2738_ == 0)
{
lean_ctor_set(v___x_2737_, 5, v___x_2739_);
v___x_2741_ = v___x_2737_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2742_; 
v_reuseFailAlloc_2742_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2742_, 0, v_id_2726_);
lean_ctor_set(v_reuseFailAlloc_2742_, 1, v_type_2727_);
lean_ctor_set(v_reuseFailAlloc_2742_, 2, v_u_2728_);
lean_ctor_set(v_reuseFailAlloc_2742_, 3, v_semiringInst_2729_);
lean_ctor_set(v_reuseFailAlloc_2742_, 4, v_charInst_x3f_2730_);
lean_ctor_set(v_reuseFailAlloc_2742_, 5, v___x_2739_);
lean_ctor_set(v_reuseFailAlloc_2742_, 6, v_mulFn_x3f_2732_);
lean_ctor_set(v_reuseFailAlloc_2742_, 7, v_powFn_x3f_2733_);
lean_ctor_set(v_reuseFailAlloc_2742_, 8, v_natCastFn_x3f_2734_);
lean_ctor_set(v_reuseFailAlloc_2742_, 9, v_natSMulFn_x3f_2735_);
lean_ctor_set_uint8(v_reuseFailAlloc_2742_, sizeof(void*)*10, v_symbolicChar_2731_);
v___x_2741_ = v_reuseFailAlloc_2742_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
return v___x_2741_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__2(lean_object* v_toPure_2745_, lean_object* v_modifySemiring_2746_, lean_object* v_toBind_2747_, lean_object* v_addFn_2748_){
_start:
{
lean_object* v___f_2749_; lean_object* v___f_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; 
lean_inc_ref(v_addFn_2748_);
v___f_2749_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2749_, 0, v_addFn_2748_);
v___f_2750_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2750_, 0, v_toPure_2745_);
lean_closure_set(v___f_2750_, 1, v_addFn_2748_);
v___x_2751_ = lean_apply_1(v_modifySemiring_2746_, v___f_2749_);
v___x_2752_ = lean_apply_4(v_toBind_2747_, lean_box(0), lean_box(0), v___x_2751_, v___f_2750_);
return v___x_2752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__1(lean_object* v_toPure_2753_, lean_object* v_inst_2754_, lean_object* v_inst_2755_, lean_object* v_inst_2756_, lean_object* v_inst_2757_, lean_object* v_toBind_2758_, lean_object* v___f_2759_, lean_object* v_sr_2760_){
_start:
{
lean_object* v_addFn_x3f_2761_; 
v_addFn_x3f_2761_ = lean_ctor_get(v_sr_2760_, 5);
if (lean_obj_tag(v_addFn_x3f_2761_) == 1)
{
lean_object* v_val_2762_; lean_object* v___x_2763_; 
lean_inc_ref(v_addFn_x3f_2761_);
lean_dec_ref(v_sr_2760_);
lean_dec(v___f_2759_);
lean_dec(v_toBind_2758_);
lean_dec_ref(v_inst_2757_);
lean_dec_ref(v_inst_2756_);
lean_dec_ref(v_inst_2755_);
lean_dec(v_inst_2754_);
v_val_2762_ = lean_ctor_get(v_addFn_x3f_2761_, 0);
lean_inc(v_val_2762_);
lean_dec_ref_known(v_addFn_x3f_2761_, 1);
v___x_2763_ = lean_apply_2(v_toPure_2753_, lean_box(0), v_val_2762_);
return v___x_2763_;
}
else
{
lean_object* v_type_2764_; lean_object* v_u_2765_; lean_object* v_semiringInst_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v_expectedInst_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; 
lean_dec(v_toPure_2753_);
v_type_2764_ = lean_ctor_get(v_sr_2760_, 1);
lean_inc_ref_n(v_type_2764_, 3);
v_u_2765_ = lean_ctor_get(v_sr_2760_, 2);
lean_inc_n(v_u_2765_, 2);
v_semiringInst_2766_ = lean_ctor_get(v_sr_2760_, 3);
lean_inc_ref(v_semiringInst_2766_);
lean_dec_ref(v_sr_2760_);
v___x_2767_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__8));
v___x_2768_ = lean_box(0);
v___x_2769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2769_, 0, v_u_2765_);
lean_ctor_set(v___x_2769_, 1, v___x_2768_);
lean_inc_ref(v___x_2769_);
v___x_2770_ = l_Lean_mkConst(v___x_2767_, v___x_2769_);
v___x_2771_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddFn___redArg___lam__3___closed__0));
v___x_2772_ = l_Lean_mkConst(v___x_2771_, v___x_2769_);
v___x_2773_ = l_Lean_mkAppB(v___x_2772_, v_type_2764_, v_semiringInst_2766_);
v_expectedInst_2774_ = l_Lean_mkAppB(v___x_2770_, v_type_2764_, v___x_2773_);
v___x_2775_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__4));
v___x_2776_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___redArg___closed__6));
v___x_2777_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2754_, v_inst_2755_, v_inst_2756_, v_inst_2757_, v_type_2764_, v_u_2765_, v___x_2775_, v___x_2776_, v_expectedInst_2774_);
v___x_2778_ = lean_apply_4(v_toBind_2758_, lean_box(0), lean_box(0), v___x_2777_, v___f_2759_);
return v___x_2778_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg(lean_object* v_inst_2779_, lean_object* v_inst_2780_, lean_object* v_inst_2781_, lean_object* v_inst_2782_, lean_object* v_inst_2783_){
_start:
{
lean_object* v_toApplicative_2784_; lean_object* v_toBind_2785_; lean_object* v_getSemiring_2786_; lean_object* v_modifySemiring_2787_; lean_object* v_toPure_2788_; lean_object* v___f_2789_; lean_object* v___f_2790_; lean_object* v___x_2791_; 
v_toApplicative_2784_ = lean_ctor_get(v_inst_2781_, 0);
v_toBind_2785_ = lean_ctor_get(v_inst_2781_, 1);
lean_inc_n(v_toBind_2785_, 3);
v_getSemiring_2786_ = lean_ctor_get(v_inst_2783_, 0);
lean_inc(v_getSemiring_2786_);
v_modifySemiring_2787_ = lean_ctor_get(v_inst_2783_, 1);
lean_inc(v_modifySemiring_2787_);
lean_dec_ref(v_inst_2783_);
v_toPure_2788_ = lean_ctor_get(v_toApplicative_2784_, 1);
lean_inc_n(v_toPure_2788_, 2);
v___f_2789_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2789_, 0, v_toPure_2788_);
lean_closure_set(v___f_2789_, 1, v_modifySemiring_2787_);
lean_closure_set(v___f_2789_, 2, v_toBind_2785_);
v___f_2790_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2790_, 0, v_toPure_2788_);
lean_closure_set(v___f_2790_, 1, v_inst_2779_);
lean_closure_set(v___f_2790_, 2, v_inst_2780_);
lean_closure_set(v___f_2790_, 3, v_inst_2781_);
lean_closure_set(v___f_2790_, 4, v_inst_2782_);
lean_closure_set(v___f_2790_, 5, v_toBind_2785_);
lean_closure_set(v___f_2790_, 6, v___f_2789_);
v___x_2791_ = lean_apply_4(v_toBind_2785_, lean_box(0), lean_box(0), v_getSemiring_2786_, v___f_2790_);
return v___x_2791_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddFn_x27(lean_object* v_m_2792_, lean_object* v_inst_2793_, lean_object* v_inst_2794_, lean_object* v_inst_2795_, lean_object* v_inst_2796_, lean_object* v_inst_2797_){
_start:
{
lean_object* v___x_2798_; 
v___x_2798_ = l_Lean_Meta_Sym_Arith_getAddFn_x27___redArg(v_inst_2793_, v_inst_2794_, v_inst_2795_, v_inst_2796_, v_inst_2797_);
return v___x_2798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__0(lean_object* v_mulFn_2799_, lean_object* v_s_2800_){
_start:
{
lean_object* v_id_2801_; lean_object* v_type_2802_; lean_object* v_u_2803_; lean_object* v_semiringInst_2804_; lean_object* v_charInst_x3f_2805_; uint8_t v_symbolicChar_2806_; lean_object* v_addFn_x3f_2807_; lean_object* v_powFn_x3f_2808_; lean_object* v_natCastFn_x3f_2809_; lean_object* v_natSMulFn_x3f_2810_; lean_object* v___x_2812_; uint8_t v_isShared_2813_; uint8_t v_isSharedCheck_2818_; 
v_id_2801_ = lean_ctor_get(v_s_2800_, 0);
v_type_2802_ = lean_ctor_get(v_s_2800_, 1);
v_u_2803_ = lean_ctor_get(v_s_2800_, 2);
v_semiringInst_2804_ = lean_ctor_get(v_s_2800_, 3);
v_charInst_x3f_2805_ = lean_ctor_get(v_s_2800_, 4);
v_symbolicChar_2806_ = lean_ctor_get_uint8(v_s_2800_, sizeof(void*)*10);
v_addFn_x3f_2807_ = lean_ctor_get(v_s_2800_, 5);
v_powFn_x3f_2808_ = lean_ctor_get(v_s_2800_, 7);
v_natCastFn_x3f_2809_ = lean_ctor_get(v_s_2800_, 8);
v_natSMulFn_x3f_2810_ = lean_ctor_get(v_s_2800_, 9);
v_isSharedCheck_2818_ = !lean_is_exclusive(v_s_2800_);
if (v_isSharedCheck_2818_ == 0)
{
lean_object* v_unused_2819_; 
v_unused_2819_ = lean_ctor_get(v_s_2800_, 6);
lean_dec(v_unused_2819_);
v___x_2812_ = v_s_2800_;
v_isShared_2813_ = v_isSharedCheck_2818_;
goto v_resetjp_2811_;
}
else
{
lean_inc(v_natSMulFn_x3f_2810_);
lean_inc(v_natCastFn_x3f_2809_);
lean_inc(v_powFn_x3f_2808_);
lean_inc(v_addFn_x3f_2807_);
lean_inc(v_charInst_x3f_2805_);
lean_inc(v_semiringInst_2804_);
lean_inc(v_u_2803_);
lean_inc(v_type_2802_);
lean_inc(v_id_2801_);
lean_dec(v_s_2800_);
v___x_2812_ = lean_box(0);
v_isShared_2813_ = v_isSharedCheck_2818_;
goto v_resetjp_2811_;
}
v_resetjp_2811_:
{
lean_object* v___x_2814_; lean_object* v___x_2816_; 
v___x_2814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2814_, 0, v_mulFn_2799_);
if (v_isShared_2813_ == 0)
{
lean_ctor_set(v___x_2812_, 6, v___x_2814_);
v___x_2816_ = v___x_2812_;
goto v_reusejp_2815_;
}
else
{
lean_object* v_reuseFailAlloc_2817_; 
v_reuseFailAlloc_2817_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2817_, 0, v_id_2801_);
lean_ctor_set(v_reuseFailAlloc_2817_, 1, v_type_2802_);
lean_ctor_set(v_reuseFailAlloc_2817_, 2, v_u_2803_);
lean_ctor_set(v_reuseFailAlloc_2817_, 3, v_semiringInst_2804_);
lean_ctor_set(v_reuseFailAlloc_2817_, 4, v_charInst_x3f_2805_);
lean_ctor_set(v_reuseFailAlloc_2817_, 5, v_addFn_x3f_2807_);
lean_ctor_set(v_reuseFailAlloc_2817_, 6, v___x_2814_);
lean_ctor_set(v_reuseFailAlloc_2817_, 7, v_powFn_x3f_2808_);
lean_ctor_set(v_reuseFailAlloc_2817_, 8, v_natCastFn_x3f_2809_);
lean_ctor_set(v_reuseFailAlloc_2817_, 9, v_natSMulFn_x3f_2810_);
lean_ctor_set_uint8(v_reuseFailAlloc_2817_, sizeof(void*)*10, v_symbolicChar_2806_);
v___x_2816_ = v_reuseFailAlloc_2817_;
goto v_reusejp_2815_;
}
v_reusejp_2815_:
{
return v___x_2816_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__2(lean_object* v_toPure_2820_, lean_object* v_modifySemiring_2821_, lean_object* v_toBind_2822_, lean_object* v_mulFn_2823_){
_start:
{
lean_object* v___f_2824_; lean_object* v___f_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; 
lean_inc_ref(v_mulFn_2823_);
v___f_2824_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2824_, 0, v_mulFn_2823_);
v___f_2825_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2825_, 0, v_toPure_2820_);
lean_closure_set(v___f_2825_, 1, v_mulFn_2823_);
v___x_2826_ = lean_apply_1(v_modifySemiring_2821_, v___f_2824_);
v___x_2827_ = lean_apply_4(v_toBind_2822_, lean_box(0), lean_box(0), v___x_2826_, v___f_2825_);
return v___x_2827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__1(lean_object* v_toPure_2828_, lean_object* v_inst_2829_, lean_object* v_inst_2830_, lean_object* v_inst_2831_, lean_object* v_inst_2832_, lean_object* v_toBind_2833_, lean_object* v___f_2834_, lean_object* v_sr_2835_){
_start:
{
lean_object* v_mulFn_x3f_2836_; 
v_mulFn_x3f_2836_ = lean_ctor_get(v_sr_2835_, 6);
if (lean_obj_tag(v_mulFn_x3f_2836_) == 1)
{
lean_object* v_val_2837_; lean_object* v___x_2838_; 
lean_inc_ref(v_mulFn_x3f_2836_);
lean_dec_ref(v_sr_2835_);
lean_dec(v___f_2834_);
lean_dec(v_toBind_2833_);
lean_dec_ref(v_inst_2832_);
lean_dec_ref(v_inst_2831_);
lean_dec_ref(v_inst_2830_);
lean_dec(v_inst_2829_);
v_val_2837_ = lean_ctor_get(v_mulFn_x3f_2836_, 0);
lean_inc(v_val_2837_);
lean_dec_ref_known(v_mulFn_x3f_2836_, 1);
v___x_2838_ = lean_apply_2(v_toPure_2828_, lean_box(0), v_val_2837_);
return v___x_2838_;
}
else
{
lean_object* v_type_2839_; lean_object* v_u_2840_; lean_object* v_semiringInst_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v_expectedInst_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; 
lean_dec(v_toPure_2828_);
v_type_2839_ = lean_ctor_get(v_sr_2835_, 1);
lean_inc_ref_n(v_type_2839_, 3);
v_u_2840_ = lean_ctor_get(v_sr_2835_, 2);
lean_inc_n(v_u_2840_, 2);
v_semiringInst_2841_ = lean_ctor_get(v_sr_2835_, 3);
lean_inc_ref(v_semiringInst_2841_);
lean_dec_ref(v_sr_2835_);
v___x_2842_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__1));
v___x_2843_ = lean_box(0);
v___x_2844_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2844_, 0, v_u_2840_);
lean_ctor_set(v___x_2844_, 1, v___x_2843_);
lean_inc_ref(v___x_2844_);
v___x_2845_ = l_Lean_mkConst(v___x_2842_, v___x_2844_);
v___x_2846_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__3));
v___x_2847_ = l_Lean_mkConst(v___x_2846_, v___x_2844_);
v___x_2848_ = l_Lean_mkAppB(v___x_2847_, v_type_2839_, v_semiringInst_2841_);
v_expectedInst_2849_ = l_Lean_mkAppB(v___x_2845_, v_type_2839_, v___x_2848_);
v___x_2850_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__5));
v___x_2851_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getMulFn___redArg___lam__3___closed__7));
v___x_2852_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___redArg(v_inst_2829_, v_inst_2830_, v_inst_2831_, v_inst_2832_, v_type_2839_, v_u_2840_, v___x_2850_, v___x_2851_, v_expectedInst_2849_);
v___x_2853_ = lean_apply_4(v_toBind_2833_, lean_box(0), lean_box(0), v___x_2852_, v___f_2834_);
return v___x_2853_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg(lean_object* v_inst_2854_, lean_object* v_inst_2855_, lean_object* v_inst_2856_, lean_object* v_inst_2857_, lean_object* v_inst_2858_){
_start:
{
lean_object* v_toApplicative_2859_; lean_object* v_toBind_2860_; lean_object* v_getSemiring_2861_; lean_object* v_modifySemiring_2862_; lean_object* v_toPure_2863_; lean_object* v___f_2864_; lean_object* v___f_2865_; lean_object* v___x_2866_; 
v_toApplicative_2859_ = lean_ctor_get(v_inst_2856_, 0);
v_toBind_2860_ = lean_ctor_get(v_inst_2856_, 1);
lean_inc_n(v_toBind_2860_, 3);
v_getSemiring_2861_ = lean_ctor_get(v_inst_2858_, 0);
lean_inc(v_getSemiring_2861_);
v_modifySemiring_2862_ = lean_ctor_get(v_inst_2858_, 1);
lean_inc(v_modifySemiring_2862_);
lean_dec_ref(v_inst_2858_);
v_toPure_2863_ = lean_ctor_get(v_toApplicative_2859_, 1);
lean_inc_n(v_toPure_2863_, 2);
v___f_2864_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2864_, 0, v_toPure_2863_);
lean_closure_set(v___f_2864_, 1, v_modifySemiring_2862_);
lean_closure_set(v___f_2864_, 2, v_toBind_2860_);
v___f_2865_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2865_, 0, v_toPure_2863_);
lean_closure_set(v___f_2865_, 1, v_inst_2854_);
lean_closure_set(v___f_2865_, 2, v_inst_2855_);
lean_closure_set(v___f_2865_, 3, v_inst_2856_);
lean_closure_set(v___f_2865_, 4, v_inst_2857_);
lean_closure_set(v___f_2865_, 5, v_toBind_2860_);
lean_closure_set(v___f_2865_, 6, v___f_2864_);
v___x_2866_ = lean_apply_4(v_toBind_2860_, lean_box(0), lean_box(0), v_getSemiring_2861_, v___f_2865_);
return v___x_2866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getMulFn_x27(lean_object* v_m_2867_, lean_object* v_inst_2868_, lean_object* v_inst_2869_, lean_object* v_inst_2870_, lean_object* v_inst_2871_, lean_object* v_inst_2872_){
_start:
{
lean_object* v___x_2873_; 
v___x_2873_ = l_Lean_Meta_Sym_Arith_getMulFn_x27___redArg(v_inst_2868_, v_inst_2869_, v_inst_2870_, v_inst_2871_, v_inst_2872_);
return v___x_2873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__0(lean_object* v_powFn_2874_, lean_object* v_s_2875_){
_start:
{
lean_object* v_id_2876_; lean_object* v_type_2877_; lean_object* v_u_2878_; lean_object* v_semiringInst_2879_; lean_object* v_charInst_x3f_2880_; uint8_t v_symbolicChar_2881_; lean_object* v_addFn_x3f_2882_; lean_object* v_mulFn_x3f_2883_; lean_object* v_natCastFn_x3f_2884_; lean_object* v_natSMulFn_x3f_2885_; lean_object* v___x_2887_; uint8_t v_isShared_2888_; uint8_t v_isSharedCheck_2893_; 
v_id_2876_ = lean_ctor_get(v_s_2875_, 0);
v_type_2877_ = lean_ctor_get(v_s_2875_, 1);
v_u_2878_ = lean_ctor_get(v_s_2875_, 2);
v_semiringInst_2879_ = lean_ctor_get(v_s_2875_, 3);
v_charInst_x3f_2880_ = lean_ctor_get(v_s_2875_, 4);
v_symbolicChar_2881_ = lean_ctor_get_uint8(v_s_2875_, sizeof(void*)*10);
v_addFn_x3f_2882_ = lean_ctor_get(v_s_2875_, 5);
v_mulFn_x3f_2883_ = lean_ctor_get(v_s_2875_, 6);
v_natCastFn_x3f_2884_ = lean_ctor_get(v_s_2875_, 8);
v_natSMulFn_x3f_2885_ = lean_ctor_get(v_s_2875_, 9);
v_isSharedCheck_2893_ = !lean_is_exclusive(v_s_2875_);
if (v_isSharedCheck_2893_ == 0)
{
lean_object* v_unused_2894_; 
v_unused_2894_ = lean_ctor_get(v_s_2875_, 7);
lean_dec(v_unused_2894_);
v___x_2887_ = v_s_2875_;
v_isShared_2888_ = v_isSharedCheck_2893_;
goto v_resetjp_2886_;
}
else
{
lean_inc(v_natSMulFn_x3f_2885_);
lean_inc(v_natCastFn_x3f_2884_);
lean_inc(v_mulFn_x3f_2883_);
lean_inc(v_addFn_x3f_2882_);
lean_inc(v_charInst_x3f_2880_);
lean_inc(v_semiringInst_2879_);
lean_inc(v_u_2878_);
lean_inc(v_type_2877_);
lean_inc(v_id_2876_);
lean_dec(v_s_2875_);
v___x_2887_ = lean_box(0);
v_isShared_2888_ = v_isSharedCheck_2893_;
goto v_resetjp_2886_;
}
v_resetjp_2886_:
{
lean_object* v___x_2889_; lean_object* v___x_2891_; 
v___x_2889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2889_, 0, v_powFn_2874_);
if (v_isShared_2888_ == 0)
{
lean_ctor_set(v___x_2887_, 7, v___x_2889_);
v___x_2891_ = v___x_2887_;
goto v_reusejp_2890_;
}
else
{
lean_object* v_reuseFailAlloc_2892_; 
v_reuseFailAlloc_2892_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2892_, 0, v_id_2876_);
lean_ctor_set(v_reuseFailAlloc_2892_, 1, v_type_2877_);
lean_ctor_set(v_reuseFailAlloc_2892_, 2, v_u_2878_);
lean_ctor_set(v_reuseFailAlloc_2892_, 3, v_semiringInst_2879_);
lean_ctor_set(v_reuseFailAlloc_2892_, 4, v_charInst_x3f_2880_);
lean_ctor_set(v_reuseFailAlloc_2892_, 5, v_addFn_x3f_2882_);
lean_ctor_set(v_reuseFailAlloc_2892_, 6, v_mulFn_x3f_2883_);
lean_ctor_set(v_reuseFailAlloc_2892_, 7, v___x_2889_);
lean_ctor_set(v_reuseFailAlloc_2892_, 8, v_natCastFn_x3f_2884_);
lean_ctor_set(v_reuseFailAlloc_2892_, 9, v_natSMulFn_x3f_2885_);
lean_ctor_set_uint8(v_reuseFailAlloc_2892_, sizeof(void*)*10, v_symbolicChar_2881_);
v___x_2891_ = v_reuseFailAlloc_2892_;
goto v_reusejp_2890_;
}
v_reusejp_2890_:
{
return v___x_2891_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__2(lean_object* v_toPure_2895_, lean_object* v_modifySemiring_2896_, lean_object* v_toBind_2897_, lean_object* v_powFn_2898_){
_start:
{
lean_object* v___f_2899_; lean_object* v___f_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; 
lean_inc_ref(v_powFn_2898_);
v___f_2899_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2899_, 0, v_powFn_2898_);
v___f_2900_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2900_, 0, v_toPure_2895_);
lean_closure_set(v___f_2900_, 1, v_powFn_2898_);
v___x_2901_ = lean_apply_1(v_modifySemiring_2896_, v___f_2899_);
v___x_2902_ = lean_apply_4(v_toBind_2897_, lean_box(0), lean_box(0), v___x_2901_, v___f_2900_);
return v___x_2902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__1(lean_object* v_toPure_2903_, lean_object* v_inst_2904_, lean_object* v_inst_2905_, lean_object* v_inst_2906_, lean_object* v_inst_2907_, lean_object* v_toBind_2908_, lean_object* v___f_2909_, lean_object* v_sr_2910_){
_start:
{
lean_object* v_powFn_x3f_2911_; 
v_powFn_x3f_2911_ = lean_ctor_get(v_sr_2910_, 7);
if (lean_obj_tag(v_powFn_x3f_2911_) == 1)
{
lean_object* v_val_2912_; lean_object* v___x_2913_; 
lean_inc_ref(v_powFn_x3f_2911_);
lean_dec_ref(v_sr_2910_);
lean_dec(v___f_2909_);
lean_dec(v_toBind_2908_);
lean_dec_ref(v_inst_2907_);
lean_dec_ref(v_inst_2906_);
lean_dec_ref(v_inst_2905_);
lean_dec(v_inst_2904_);
v_val_2912_ = lean_ctor_get(v_powFn_x3f_2911_, 0);
lean_inc(v_val_2912_);
lean_dec_ref_known(v_powFn_x3f_2911_, 1);
v___x_2913_ = lean_apply_2(v_toPure_2903_, lean_box(0), v_val_2912_);
return v___x_2913_;
}
else
{
lean_object* v_type_2914_; lean_object* v_u_2915_; lean_object* v_semiringInst_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; 
lean_dec(v_toPure_2903_);
v_type_2914_ = lean_ctor_get(v_sr_2910_, 1);
lean_inc_ref(v_type_2914_);
v_u_2915_ = lean_ctor_get(v_sr_2910_, 2);
lean_inc(v_u_2915_);
v_semiringInst_2916_ = lean_ctor_get(v_sr_2910_, 3);
lean_inc_ref(v_semiringInst_2916_);
lean_dec_ref(v_sr_2910_);
v___x_2917_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkPowFn___redArg(v_inst_2904_, v_inst_2905_, v_inst_2906_, v_inst_2907_, v_u_2915_, v_type_2914_, v_semiringInst_2916_);
v___x_2918_ = lean_apply_4(v_toBind_2908_, lean_box(0), lean_box(0), v___x_2917_, v___f_2909_);
return v___x_2918_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg(lean_object* v_inst_2919_, lean_object* v_inst_2920_, lean_object* v_inst_2921_, lean_object* v_inst_2922_, lean_object* v_inst_2923_){
_start:
{
lean_object* v_toApplicative_2924_; lean_object* v_toBind_2925_; lean_object* v_getSemiring_2926_; lean_object* v_modifySemiring_2927_; lean_object* v_toPure_2928_; lean_object* v___f_2929_; lean_object* v___f_2930_; lean_object* v___x_2931_; 
v_toApplicative_2924_ = lean_ctor_get(v_inst_2921_, 0);
v_toBind_2925_ = lean_ctor_get(v_inst_2921_, 1);
lean_inc_n(v_toBind_2925_, 3);
v_getSemiring_2926_ = lean_ctor_get(v_inst_2923_, 0);
lean_inc(v_getSemiring_2926_);
v_modifySemiring_2927_ = lean_ctor_get(v_inst_2923_, 1);
lean_inc(v_modifySemiring_2927_);
lean_dec_ref(v_inst_2923_);
v_toPure_2928_ = lean_ctor_get(v_toApplicative_2924_, 1);
lean_inc_n(v_toPure_2928_, 2);
v___f_2929_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2929_, 0, v_toPure_2928_);
lean_closure_set(v___f_2929_, 1, v_modifySemiring_2927_);
lean_closure_set(v___f_2929_, 2, v_toBind_2925_);
v___f_2930_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg___lam__1), 8, 7);
lean_closure_set(v___f_2930_, 0, v_toPure_2928_);
lean_closure_set(v___f_2930_, 1, v_inst_2919_);
lean_closure_set(v___f_2930_, 2, v_inst_2920_);
lean_closure_set(v___f_2930_, 3, v_inst_2921_);
lean_closure_set(v___f_2930_, 4, v_inst_2922_);
lean_closure_set(v___f_2930_, 5, v_toBind_2925_);
lean_closure_set(v___f_2930_, 6, v___f_2929_);
v___x_2931_ = lean_apply_4(v_toBind_2925_, lean_box(0), lean_box(0), v_getSemiring_2926_, v___f_2930_);
return v___x_2931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getPowFn_x27(lean_object* v_m_2932_, lean_object* v_inst_2933_, lean_object* v_inst_2934_, lean_object* v_inst_2935_, lean_object* v_inst_2936_, lean_object* v_inst_2937_){
_start:
{
lean_object* v___x_2938_; 
v___x_2938_ = l_Lean_Meta_Sym_Arith_getPowFn_x27___redArg(v_inst_2933_, v_inst_2934_, v_inst_2935_, v_inst_2936_, v_inst_2937_);
return v___x_2938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__0(lean_object* v_natCastFn_2939_, lean_object* v_s_2940_){
_start:
{
lean_object* v_id_2941_; lean_object* v_type_2942_; lean_object* v_u_2943_; lean_object* v_semiringInst_2944_; lean_object* v_charInst_x3f_2945_; uint8_t v_symbolicChar_2946_; lean_object* v_addFn_x3f_2947_; lean_object* v_mulFn_x3f_2948_; lean_object* v_powFn_x3f_2949_; lean_object* v_natSMulFn_x3f_2950_; lean_object* v___x_2952_; uint8_t v_isShared_2953_; uint8_t v_isSharedCheck_2958_; 
v_id_2941_ = lean_ctor_get(v_s_2940_, 0);
v_type_2942_ = lean_ctor_get(v_s_2940_, 1);
v_u_2943_ = lean_ctor_get(v_s_2940_, 2);
v_semiringInst_2944_ = lean_ctor_get(v_s_2940_, 3);
v_charInst_x3f_2945_ = lean_ctor_get(v_s_2940_, 4);
v_symbolicChar_2946_ = lean_ctor_get_uint8(v_s_2940_, sizeof(void*)*10);
v_addFn_x3f_2947_ = lean_ctor_get(v_s_2940_, 5);
v_mulFn_x3f_2948_ = lean_ctor_get(v_s_2940_, 6);
v_powFn_x3f_2949_ = lean_ctor_get(v_s_2940_, 7);
v_natSMulFn_x3f_2950_ = lean_ctor_get(v_s_2940_, 9);
v_isSharedCheck_2958_ = !lean_is_exclusive(v_s_2940_);
if (v_isSharedCheck_2958_ == 0)
{
lean_object* v_unused_2959_; 
v_unused_2959_ = lean_ctor_get(v_s_2940_, 8);
lean_dec(v_unused_2959_);
v___x_2952_ = v_s_2940_;
v_isShared_2953_ = v_isSharedCheck_2958_;
goto v_resetjp_2951_;
}
else
{
lean_inc(v_natSMulFn_x3f_2950_);
lean_inc(v_powFn_x3f_2949_);
lean_inc(v_mulFn_x3f_2948_);
lean_inc(v_addFn_x3f_2947_);
lean_inc(v_charInst_x3f_2945_);
lean_inc(v_semiringInst_2944_);
lean_inc(v_u_2943_);
lean_inc(v_type_2942_);
lean_inc(v_id_2941_);
lean_dec(v_s_2940_);
v___x_2952_ = lean_box(0);
v_isShared_2953_ = v_isSharedCheck_2958_;
goto v_resetjp_2951_;
}
v_resetjp_2951_:
{
lean_object* v___x_2954_; lean_object* v___x_2956_; 
v___x_2954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2954_, 0, v_natCastFn_2939_);
if (v_isShared_2953_ == 0)
{
lean_ctor_set(v___x_2952_, 8, v___x_2954_);
v___x_2956_ = v___x_2952_;
goto v_reusejp_2955_;
}
else
{
lean_object* v_reuseFailAlloc_2957_; 
v_reuseFailAlloc_2957_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v_reuseFailAlloc_2957_, 0, v_id_2941_);
lean_ctor_set(v_reuseFailAlloc_2957_, 1, v_type_2942_);
lean_ctor_set(v_reuseFailAlloc_2957_, 2, v_u_2943_);
lean_ctor_set(v_reuseFailAlloc_2957_, 3, v_semiringInst_2944_);
lean_ctor_set(v_reuseFailAlloc_2957_, 4, v_charInst_x3f_2945_);
lean_ctor_set(v_reuseFailAlloc_2957_, 5, v_addFn_x3f_2947_);
lean_ctor_set(v_reuseFailAlloc_2957_, 6, v_mulFn_x3f_2948_);
lean_ctor_set(v_reuseFailAlloc_2957_, 7, v_powFn_x3f_2949_);
lean_ctor_set(v_reuseFailAlloc_2957_, 8, v___x_2954_);
lean_ctor_set(v_reuseFailAlloc_2957_, 9, v_natSMulFn_x3f_2950_);
lean_ctor_set_uint8(v_reuseFailAlloc_2957_, sizeof(void*)*10, v_symbolicChar_2946_);
v___x_2956_ = v_reuseFailAlloc_2957_;
goto v_reusejp_2955_;
}
v_reusejp_2955_:
{
return v___x_2956_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__2(lean_object* v_toPure_2960_, lean_object* v_modifySemiring_2961_, lean_object* v_toBind_2962_, lean_object* v_natCastFn_2963_){
_start:
{
lean_object* v___f_2964_; lean_object* v___f_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; 
lean_inc_ref(v_natCastFn_2963_);
v___f_2964_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2964_, 0, v_natCastFn_2963_);
v___f_2965_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2965_, 0, v_toPure_2960_);
lean_closure_set(v___f_2965_, 1, v_natCastFn_2963_);
v___x_2966_ = lean_apply_1(v_modifySemiring_2961_, v___f_2964_);
v___x_2967_ = lean_apply_4(v_toBind_2962_, lean_box(0), lean_box(0), v___x_2966_, v___f_2965_);
return v___x_2967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__1(lean_object* v_toPure_2968_, lean_object* v_inst_2969_, lean_object* v_inst_2970_, lean_object* v_inst_2971_, lean_object* v_toBind_2972_, lean_object* v___f_2973_, lean_object* v_sr_2974_){
_start:
{
lean_object* v_natCastFn_x3f_2975_; 
v_natCastFn_x3f_2975_ = lean_ctor_get(v_sr_2974_, 8);
if (lean_obj_tag(v_natCastFn_x3f_2975_) == 1)
{
lean_object* v_val_2976_; lean_object* v___x_2977_; 
lean_inc_ref(v_natCastFn_x3f_2975_);
lean_dec_ref(v_sr_2974_);
lean_dec(v___f_2973_);
lean_dec(v_toBind_2972_);
lean_dec_ref(v_inst_2971_);
lean_dec_ref(v_inst_2970_);
lean_dec(v_inst_2969_);
v_val_2976_ = lean_ctor_get(v_natCastFn_x3f_2975_, 0);
lean_inc(v_val_2976_);
lean_dec_ref_known(v_natCastFn_x3f_2975_, 1);
v___x_2977_ = lean_apply_2(v_toPure_2968_, lean_box(0), v_val_2976_);
return v___x_2977_;
}
else
{
lean_object* v_type_2978_; lean_object* v_u_2979_; lean_object* v_semiringInst_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; 
lean_dec(v_toPure_2968_);
v_type_2978_ = lean_ctor_get(v_sr_2974_, 1);
lean_inc_ref(v_type_2978_);
v_u_2979_ = lean_ctor_get(v_sr_2974_, 2);
lean_inc(v_u_2979_);
v_semiringInst_2980_ = lean_ctor_get(v_sr_2974_, 3);
lean_inc_ref(v_semiringInst_2980_);
lean_dec_ref(v_sr_2974_);
v___x_2981_ = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkNatCastFn___redArg(v_inst_2969_, v_inst_2970_, v_inst_2971_, v_u_2979_, v_type_2978_, v_semiringInst_2980_);
v___x_2982_ = lean_apply_4(v_toBind_2972_, lean_box(0), lean_box(0), v___x_2981_, v___f_2973_);
return v___x_2982_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg(lean_object* v_inst_2983_, lean_object* v_inst_2984_, lean_object* v_inst_2985_, lean_object* v_inst_2986_){
_start:
{
lean_object* v_toApplicative_2987_; lean_object* v_toBind_2988_; lean_object* v_getSemiring_2989_; lean_object* v_modifySemiring_2990_; lean_object* v_toPure_2991_; lean_object* v___f_2992_; lean_object* v___f_2993_; lean_object* v___x_2994_; 
v_toApplicative_2987_ = lean_ctor_get(v_inst_2984_, 0);
v_toBind_2988_ = lean_ctor_get(v_inst_2984_, 1);
lean_inc_n(v_toBind_2988_, 3);
v_getSemiring_2989_ = lean_ctor_get(v_inst_2986_, 0);
lean_inc(v_getSemiring_2989_);
v_modifySemiring_2990_ = lean_ctor_get(v_inst_2986_, 1);
lean_inc(v_modifySemiring_2990_);
lean_dec_ref(v_inst_2986_);
v_toPure_2991_ = lean_ctor_get(v_toApplicative_2987_, 1);
lean_inc_n(v_toPure_2991_, 2);
v___f_2992_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2992_, 0, v_toPure_2991_);
lean_closure_set(v___f_2992_, 1, v_modifySemiring_2990_);
lean_closure_set(v___f_2992_, 2, v_toBind_2988_);
v___f_2993_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2993_, 0, v_toPure_2991_);
lean_closure_set(v___f_2993_, 1, v_inst_2983_);
lean_closure_set(v___f_2993_, 2, v_inst_2984_);
lean_closure_set(v___f_2993_, 3, v_inst_2985_);
lean_closure_set(v___f_2993_, 4, v_toBind_2988_);
lean_closure_set(v___f_2993_, 5, v___f_2992_);
v___x_2994_ = lean_apply_4(v_toBind_2988_, lean_box(0), lean_box(0), v_getSemiring_2989_, v___f_2993_);
return v___x_2994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getNatCastFn_x27(lean_object* v_m_2995_, lean_object* v_inst_2996_, lean_object* v_inst_2997_, lean_object* v_inst_2998_, lean_object* v_inst_2999_){
_start:
{
lean_object* v___x_3000_; 
v___x_3000_ = l_Lean_Meta_Sym_Arith_getNatCastFn_x27___redArg(v_inst_2996_, v_inst_2997_, v_inst_2998_, v_inst_2999_);
return v___x_3000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__0(lean_object* v_toQFn_3001_, lean_object* v_s_3002_){
_start:
{
lean_object* v_toSemiring_3003_; lean_object* v_ringId_3004_; lean_object* v_commSemiringInst_3005_; lean_object* v_addRightCancelInst_x3f_3006_; lean_object* v___x_3008_; uint8_t v_isShared_3009_; uint8_t v_isSharedCheck_3014_; 
v_toSemiring_3003_ = lean_ctor_get(v_s_3002_, 0);
v_ringId_3004_ = lean_ctor_get(v_s_3002_, 1);
v_commSemiringInst_3005_ = lean_ctor_get(v_s_3002_, 2);
v_addRightCancelInst_x3f_3006_ = lean_ctor_get(v_s_3002_, 3);
v_isSharedCheck_3014_ = !lean_is_exclusive(v_s_3002_);
if (v_isSharedCheck_3014_ == 0)
{
lean_object* v_unused_3015_; 
v_unused_3015_ = lean_ctor_get(v_s_3002_, 4);
lean_dec(v_unused_3015_);
v___x_3008_ = v_s_3002_;
v_isShared_3009_ = v_isSharedCheck_3014_;
goto v_resetjp_3007_;
}
else
{
lean_inc(v_addRightCancelInst_x3f_3006_);
lean_inc(v_commSemiringInst_3005_);
lean_inc(v_ringId_3004_);
lean_inc(v_toSemiring_3003_);
lean_dec(v_s_3002_);
v___x_3008_ = lean_box(0);
v_isShared_3009_ = v_isSharedCheck_3014_;
goto v_resetjp_3007_;
}
v_resetjp_3007_:
{
lean_object* v___x_3010_; lean_object* v___x_3012_; 
v___x_3010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3010_, 0, v_toQFn_3001_);
if (v_isShared_3009_ == 0)
{
lean_ctor_set(v___x_3008_, 4, v___x_3010_);
v___x_3012_ = v___x_3008_;
goto v_reusejp_3011_;
}
else
{
lean_object* v_reuseFailAlloc_3013_; 
v_reuseFailAlloc_3013_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3013_, 0, v_toSemiring_3003_);
lean_ctor_set(v_reuseFailAlloc_3013_, 1, v_ringId_3004_);
lean_ctor_set(v_reuseFailAlloc_3013_, 2, v_commSemiringInst_3005_);
lean_ctor_set(v_reuseFailAlloc_3013_, 3, v_addRightCancelInst_x3f_3006_);
lean_ctor_set(v_reuseFailAlloc_3013_, 4, v___x_3010_);
v___x_3012_ = v_reuseFailAlloc_3013_;
goto v_reusejp_3011_;
}
v_reusejp_3011_:
{
return v___x_3012_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__1(lean_object* v_toPure_3016_, lean_object* v_toQFn_3017_, lean_object* v_____r_3018_){
_start:
{
lean_object* v___x_3019_; 
v___x_3019_ = lean_apply_2(v_toPure_3016_, lean_box(0), v_toQFn_3017_);
return v___x_3019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__2(lean_object* v_toPure_3020_, lean_object* v_modifyCommSemiring_3021_, lean_object* v_toBind_3022_, lean_object* v_toQFn_3023_){
_start:
{
lean_object* v___f_3024_; lean_object* v___f_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; 
lean_inc_ref(v_toQFn_3023_);
v___f_3024_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3024_, 0, v_toQFn_3023_);
v___f_3025_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3025_, 0, v_toPure_3020_);
lean_closure_set(v___f_3025_, 1, v_toQFn_3023_);
v___x_3026_ = lean_apply_1(v_modifyCommSemiring_3021_, v___f_3024_);
v___x_3027_ = lean_apply_4(v_toBind_3022_, lean_box(0), lean_box(0), v___x_3026_, v___f_3025_);
return v___x_3027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3(lean_object* v_toPure_3036_, lean_object* v_inst_3037_, lean_object* v_toBind_3038_, lean_object* v___f_3039_, lean_object* v_s_3040_){
_start:
{
lean_object* v_toQFn_x3f_3041_; 
v_toQFn_x3f_3041_ = lean_ctor_get(v_s_3040_, 4);
if (lean_obj_tag(v_toQFn_x3f_3041_) == 1)
{
lean_object* v_val_3042_; lean_object* v___x_3043_; 
lean_inc_ref(v_toQFn_x3f_3041_);
lean_dec_ref(v_s_3040_);
lean_dec(v___f_3039_);
lean_dec(v_toBind_3038_);
lean_dec_ref(v_inst_3037_);
v_val_3042_ = lean_ctor_get(v_toQFn_x3f_3041_, 0);
lean_inc(v_val_3042_);
lean_dec_ref_known(v_toQFn_x3f_3041_, 1);
v___x_3043_ = lean_apply_2(v_toPure_3036_, lean_box(0), v_val_3042_);
return v___x_3043_;
}
else
{
lean_object* v_toSemiring_3044_; lean_object* v_canonExpr_3045_; lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3061_; 
lean_dec(v_toPure_3036_);
v_toSemiring_3044_ = lean_ctor_get(v_s_3040_, 0);
lean_inc_ref(v_toSemiring_3044_);
lean_dec_ref(v_s_3040_);
v_canonExpr_3045_ = lean_ctor_get(v_inst_3037_, 0);
v_isSharedCheck_3061_ = !lean_is_exclusive(v_inst_3037_);
if (v_isSharedCheck_3061_ == 0)
{
lean_object* v_unused_3062_; 
v_unused_3062_ = lean_ctor_get(v_inst_3037_, 1);
lean_dec(v_unused_3062_);
v___x_3047_ = v_inst_3037_;
v_isShared_3048_ = v_isSharedCheck_3061_;
goto v_resetjp_3046_;
}
else
{
lean_inc(v_canonExpr_3045_);
lean_dec(v_inst_3037_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3061_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
lean_object* v_type_3049_; lean_object* v_u_3050_; lean_object* v_semiringInst_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3055_; 
v_type_3049_ = lean_ctor_get(v_toSemiring_3044_, 1);
lean_inc_ref(v_type_3049_);
v_u_3050_ = lean_ctor_get(v_toSemiring_3044_, 2);
lean_inc(v_u_3050_);
v_semiringInst_3051_ = lean_ctor_get(v_toSemiring_3044_, 3);
lean_inc_ref(v_semiringInst_3051_);
lean_dec_ref(v_toSemiring_3044_);
v___x_3052_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3___closed__2));
v___x_3053_ = lean_box(0);
if (v_isShared_3048_ == 0)
{
lean_ctor_set_tag(v___x_3047_, 1);
lean_ctor_set(v___x_3047_, 1, v___x_3053_);
lean_ctor_set(v___x_3047_, 0, v_u_3050_);
v___x_3055_ = v___x_3047_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3060_; 
v_reuseFailAlloc_3060_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3060_, 0, v_u_3050_);
lean_ctor_set(v_reuseFailAlloc_3060_, 1, v___x_3053_);
v___x_3055_ = v_reuseFailAlloc_3060_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; 
v___x_3056_ = l_Lean_mkConst(v___x_3052_, v___x_3055_);
v___x_3057_ = l_Lean_mkAppB(v___x_3056_, v_type_3049_, v_semiringInst_3051_);
v___x_3058_ = lean_apply_1(v_canonExpr_3045_, v___x_3057_);
v___x_3059_ = lean_apply_4(v_toBind_3038_, lean_box(0), lean_box(0), v___x_3058_, v___f_3039_);
return v___x_3059_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn___redArg(lean_object* v_inst_3063_, lean_object* v_inst_3064_, lean_object* v_inst_3065_){
_start:
{
lean_object* v_toApplicative_3066_; lean_object* v_toBind_3067_; lean_object* v_getCommSemiring_3068_; lean_object* v_modifyCommSemiring_3069_; lean_object* v_toPure_3070_; lean_object* v___f_3071_; lean_object* v___f_3072_; lean_object* v___x_3073_; 
v_toApplicative_3066_ = lean_ctor_get(v_inst_3063_, 0);
lean_inc_ref(v_toApplicative_3066_);
v_toBind_3067_ = lean_ctor_get(v_inst_3063_, 1);
lean_inc_n(v_toBind_3067_, 3);
lean_dec_ref(v_inst_3063_);
v_getCommSemiring_3068_ = lean_ctor_get(v_inst_3065_, 0);
lean_inc(v_getCommSemiring_3068_);
v_modifyCommSemiring_3069_ = lean_ctor_get(v_inst_3065_, 1);
lean_inc(v_modifyCommSemiring_3069_);
lean_dec_ref(v_inst_3065_);
v_toPure_3070_ = lean_ctor_get(v_toApplicative_3066_, 1);
lean_inc_n(v_toPure_3070_, 2);
lean_dec_ref(v_toApplicative_3066_);
v___f_3071_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3071_, 0, v_toPure_3070_);
lean_closure_set(v___f_3071_, 1, v_modifyCommSemiring_3069_);
lean_closure_set(v___f_3071_, 2, v_toBind_3067_);
v___f_3072_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getToQFn___redArg___lam__3), 5, 4);
lean_closure_set(v___f_3072_, 0, v_toPure_3070_);
lean_closure_set(v___f_3072_, 1, v_inst_3064_);
lean_closure_set(v___f_3072_, 2, v_toBind_3067_);
lean_closure_set(v___f_3072_, 3, v___f_3071_);
v___x_3073_ = lean_apply_4(v_toBind_3067_, lean_box(0), lean_box(0), v_getCommSemiring_3068_, v___f_3072_);
return v___x_3073_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getToQFn(lean_object* v_m_3074_, lean_object* v_inst_3075_, lean_object* v_inst_3076_, lean_object* v_inst_3077_){
_start:
{
lean_object* v___x_3078_; 
v___x_3078_ = l_Lean_Meta_Sym_Arith_getToQFn___redArg(v_inst_3075_, v_inst_3076_, v_inst_3077_);
return v___x_3078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__0(lean_object* v_addRightCancelInst_x3f_3079_, lean_object* v_s_3080_){
_start:
{
lean_object* v_toSemiring_3081_; lean_object* v_ringId_3082_; lean_object* v_commSemiringInst_3083_; lean_object* v_toQFn_x3f_3084_; lean_object* v___x_3086_; uint8_t v_isShared_3087_; uint8_t v_isSharedCheck_3092_; 
v_toSemiring_3081_ = lean_ctor_get(v_s_3080_, 0);
v_ringId_3082_ = lean_ctor_get(v_s_3080_, 1);
v_commSemiringInst_3083_ = lean_ctor_get(v_s_3080_, 2);
v_toQFn_x3f_3084_ = lean_ctor_get(v_s_3080_, 4);
v_isSharedCheck_3092_ = !lean_is_exclusive(v_s_3080_);
if (v_isSharedCheck_3092_ == 0)
{
lean_object* v_unused_3093_; 
v_unused_3093_ = lean_ctor_get(v_s_3080_, 3);
lean_dec(v_unused_3093_);
v___x_3086_ = v_s_3080_;
v_isShared_3087_ = v_isSharedCheck_3092_;
goto v_resetjp_3085_;
}
else
{
lean_inc(v_toQFn_x3f_3084_);
lean_inc(v_commSemiringInst_3083_);
lean_inc(v_ringId_3082_);
lean_inc(v_toSemiring_3081_);
lean_dec(v_s_3080_);
v___x_3086_ = lean_box(0);
v_isShared_3087_ = v_isSharedCheck_3092_;
goto v_resetjp_3085_;
}
v_resetjp_3085_:
{
lean_object* v___x_3088_; lean_object* v___x_3090_; 
v___x_3088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3088_, 0, v_addRightCancelInst_x3f_3079_);
if (v_isShared_3087_ == 0)
{
lean_ctor_set(v___x_3086_, 3, v___x_3088_);
v___x_3090_ = v___x_3086_;
goto v_reusejp_3089_;
}
else
{
lean_object* v_reuseFailAlloc_3091_; 
v_reuseFailAlloc_3091_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3091_, 0, v_toSemiring_3081_);
lean_ctor_set(v_reuseFailAlloc_3091_, 1, v_ringId_3082_);
lean_ctor_set(v_reuseFailAlloc_3091_, 2, v_commSemiringInst_3083_);
lean_ctor_set(v_reuseFailAlloc_3091_, 3, v___x_3088_);
lean_ctor_set(v_reuseFailAlloc_3091_, 4, v_toQFn_x3f_3084_);
v___x_3090_ = v_reuseFailAlloc_3091_;
goto v_reusejp_3089_;
}
v_reusejp_3089_:
{
return v___x_3090_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__1(lean_object* v_toPure_3094_, lean_object* v_addRightCancelInst_x3f_3095_, lean_object* v_____r_3096_){
_start:
{
lean_object* v___x_3097_; 
v___x_3097_ = lean_apply_2(v_toPure_3094_, lean_box(0), v_addRightCancelInst_x3f_3095_);
return v___x_3097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__2(lean_object* v_toPure_3098_, lean_object* v_modifyCommSemiring_3099_, lean_object* v_toBind_3100_, lean_object* v_addRightCancelInst_x3f_3101_){
_start:
{
lean_object* v___f_3102_; lean_object* v___f_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; 
lean_inc(v_addRightCancelInst_x3f_3101_);
v___f_3102_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3102_, 0, v_addRightCancelInst_x3f_3101_);
v___f_3103_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3103_, 0, v_toPure_3098_);
lean_closure_set(v___f_3103_, 1, v_addRightCancelInst_x3f_3101_);
v___x_3104_ = lean_apply_1(v_modifyCommSemiring_3099_, v___f_3102_);
v___x_3105_ = lean_apply_4(v_toBind_3100_, lean_box(0), lean_box(0), v___x_3104_, v___f_3103_);
return v___x_3105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__3(lean_object* v___f_3106_, lean_object* v_addRightCancelInst_x3f_3107_){
_start:
{
lean_object* v___x_3108_; 
v___x_3108_ = lean_apply_1(v___f_3106_, v_addRightCancelInst_x3f_3107_);
return v___x_3108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5(lean_object* v___x_3114_, lean_object* v_type_3115_, lean_object* v_synthInstance_x3f_3116_, lean_object* v_toBind_3117_, lean_object* v___f_3118_, lean_object* v_toPure_3119_, lean_object* v___f_3120_, lean_object* v_____x_3121_){
_start:
{
if (lean_obj_tag(v_____x_3121_) == 1)
{
lean_object* v_val_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; 
lean_dec(v___f_3120_);
lean_dec(v_toPure_3119_);
v_val_3122_ = lean_ctor_get(v_____x_3121_, 0);
lean_inc(v_val_3122_);
lean_dec_ref_known(v_____x_3121_, 1);
v___x_3123_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5___closed__1));
v___x_3124_ = l_Lean_mkConst(v___x_3123_, v___x_3114_);
v___x_3125_ = l_Lean_mkAppB(v___x_3124_, v_type_3115_, v_val_3122_);
v___x_3126_ = lean_apply_1(v_synthInstance_x3f_3116_, v___x_3125_);
v___x_3127_ = lean_apply_4(v_toBind_3117_, lean_box(0), lean_box(0), v___x_3126_, v___f_3118_);
return v___x_3127_;
}
else
{
lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; 
lean_dec(v_____x_3121_);
lean_dec(v___f_3118_);
lean_dec(v_synthInstance_x3f_3116_);
lean_dec_ref(v_type_3115_);
lean_dec(v___x_3114_);
v___x_3128_ = lean_box(0);
v___x_3129_ = lean_apply_2(v_toPure_3119_, lean_box(0), v___x_3128_);
v___x_3130_ = lean_apply_4(v_toBind_3117_, lean_box(0), lean_box(0), v___x_3129_, v___f_3120_);
return v___x_3130_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4(lean_object* v_toPure_3134_, lean_object* v_inst_3135_, lean_object* v_toBind_3136_, lean_object* v___f_3137_, lean_object* v___f_3138_, lean_object* v_s_3139_){
_start:
{
lean_object* v_addRightCancelInst_x3f_3140_; 
v_addRightCancelInst_x3f_3140_ = lean_ctor_get(v_s_3139_, 3);
if (lean_obj_tag(v_addRightCancelInst_x3f_3140_) == 1)
{
lean_object* v_val_3141_; lean_object* v___x_3142_; 
lean_inc_ref(v_addRightCancelInst_x3f_3140_);
lean_dec_ref(v_s_3139_);
lean_dec(v___f_3138_);
lean_dec(v___f_3137_);
lean_dec(v_toBind_3136_);
lean_dec_ref(v_inst_3135_);
v_val_3141_ = lean_ctor_get(v_addRightCancelInst_x3f_3140_, 0);
lean_inc(v_val_3141_);
lean_dec_ref_known(v_addRightCancelInst_x3f_3140_, 1);
v___x_3142_ = lean_apply_2(v_toPure_3134_, lean_box(0), v_val_3141_);
return v___x_3142_;
}
else
{
lean_object* v_toSemiring_3143_; lean_object* v_synthInstance_x3f_3144_; lean_object* v___x_3146_; uint8_t v_isShared_3147_; uint8_t v_isSharedCheck_3160_; 
v_toSemiring_3143_ = lean_ctor_get(v_s_3139_, 0);
lean_inc_ref(v_toSemiring_3143_);
lean_dec_ref(v_s_3139_);
v_synthInstance_x3f_3144_ = lean_ctor_get(v_inst_3135_, 1);
v_isSharedCheck_3160_ = !lean_is_exclusive(v_inst_3135_);
if (v_isSharedCheck_3160_ == 0)
{
lean_object* v_unused_3161_; 
v_unused_3161_ = lean_ctor_get(v_inst_3135_, 0);
lean_dec(v_unused_3161_);
v___x_3146_ = v_inst_3135_;
v_isShared_3147_ = v_isSharedCheck_3160_;
goto v_resetjp_3145_;
}
else
{
lean_inc(v_synthInstance_x3f_3144_);
lean_dec(v_inst_3135_);
v___x_3146_ = lean_box(0);
v_isShared_3147_ = v_isSharedCheck_3160_;
goto v_resetjp_3145_;
}
v_resetjp_3145_:
{
lean_object* v_type_3148_; lean_object* v_u_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___x_3153_; 
v_type_3148_ = lean_ctor_get(v_toSemiring_3143_, 1);
lean_inc_ref(v_type_3148_);
v_u_3149_ = lean_ctor_get(v_toSemiring_3143_, 2);
lean_inc(v_u_3149_);
lean_dec_ref(v_toSemiring_3143_);
v___x_3150_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4___closed__1));
v___x_3151_ = lean_box(0);
if (v_isShared_3147_ == 0)
{
lean_ctor_set_tag(v___x_3146_, 1);
lean_ctor_set(v___x_3146_, 1, v___x_3151_);
lean_ctor_set(v___x_3146_, 0, v_u_3149_);
v___x_3153_ = v___x_3146_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3159_; 
v_reuseFailAlloc_3159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3159_, 0, v_u_3149_);
lean_ctor_set(v_reuseFailAlloc_3159_, 1, v___x_3151_);
v___x_3153_ = v_reuseFailAlloc_3159_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
lean_object* v___f_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; 
lean_inc(v_toBind_3136_);
lean_inc(v_synthInstance_x3f_3144_);
lean_inc_ref(v_type_3148_);
lean_inc_ref(v___x_3153_);
v___f_3154_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__5), 8, 7);
lean_closure_set(v___f_3154_, 0, v___x_3153_);
lean_closure_set(v___f_3154_, 1, v_type_3148_);
lean_closure_set(v___f_3154_, 2, v_synthInstance_x3f_3144_);
lean_closure_set(v___f_3154_, 3, v_toBind_3136_);
lean_closure_set(v___f_3154_, 4, v___f_3137_);
lean_closure_set(v___f_3154_, 5, v_toPure_3134_);
lean_closure_set(v___f_3154_, 6, v___f_3138_);
v___x_3155_ = l_Lean_mkConst(v___x_3150_, v___x_3153_);
v___x_3156_ = l_Lean_Expr_app___override(v___x_3155_, v_type_3148_);
v___x_3157_ = lean_apply_1(v_synthInstance_x3f_3144_, v___x_3156_);
v___x_3158_ = lean_apply_4(v_toBind_3136_, lean_box(0), lean_box(0), v___x_3157_, v___f_3154_);
return v___x_3158_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg(lean_object* v_inst_3162_, lean_object* v_inst_3163_, lean_object* v_inst_3164_){
_start:
{
lean_object* v_toApplicative_3165_; lean_object* v_toBind_3166_; lean_object* v_getCommSemiring_3167_; lean_object* v_modifyCommSemiring_3168_; lean_object* v_toPure_3169_; lean_object* v___f_3170_; lean_object* v___f_3171_; lean_object* v___f_3172_; lean_object* v___x_3173_; 
v_toApplicative_3165_ = lean_ctor_get(v_inst_3162_, 0);
lean_inc_ref(v_toApplicative_3165_);
v_toBind_3166_ = lean_ctor_get(v_inst_3162_, 1);
lean_inc_n(v_toBind_3166_, 3);
lean_dec_ref(v_inst_3162_);
v_getCommSemiring_3167_ = lean_ctor_get(v_inst_3164_, 0);
lean_inc(v_getCommSemiring_3167_);
v_modifyCommSemiring_3168_ = lean_ctor_get(v_inst_3164_, 1);
lean_inc(v_modifyCommSemiring_3168_);
lean_dec_ref(v_inst_3164_);
v_toPure_3169_ = lean_ctor_get(v_toApplicative_3165_, 1);
lean_inc_n(v_toPure_3169_, 2);
lean_dec_ref(v_toApplicative_3165_);
v___f_3170_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__2), 4, 3);
lean_closure_set(v___f_3170_, 0, v_toPure_3169_);
lean_closure_set(v___f_3170_, 1, v_modifyCommSemiring_3168_);
lean_closure_set(v___f_3170_, 2, v_toBind_3166_);
v___f_3171_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3171_, 0, v___f_3170_);
lean_inc_ref(v___f_3171_);
v___f_3172_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg___lam__4), 6, 5);
lean_closure_set(v___f_3172_, 0, v_toPure_3169_);
lean_closure_set(v___f_3172_, 1, v_inst_3163_);
lean_closure_set(v___f_3172_, 2, v_toBind_3166_);
lean_closure_set(v___f_3172_, 3, v___f_3171_);
lean_closure_set(v___f_3172_, 4, v___f_3171_);
v___x_3173_ = lean_apply_4(v_toBind_3166_, lean_box(0), lean_box(0), v_getCommSemiring_3167_, v___f_3172_);
return v___x_3173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f(lean_object* v_m_3174_, lean_object* v_inst_3175_, lean_object* v_inst_3176_, lean_object* v_inst_3177_){
_start:
{
lean_object* v___x_3178_; 
v___x_3178_ = l_Lean_Meta_Sym_Arith_getAddRightCancelInst_x3f___redArg(v_inst_3175_, v_inst_3176_, v_inst_3177_);
return v___x_3178_;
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
res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_initFn_00___x40_Lean_Meta_Sym_Arith_Functions_1189967091____hygCtx___hyg_2____boxed(lean_box(0));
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
