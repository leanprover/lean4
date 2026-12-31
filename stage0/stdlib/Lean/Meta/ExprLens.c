// Lean compiler output
// Module: Lean.Meta.ExprLens
// Imports: public import Lean.SubExpr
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mapLetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDecl___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_mkForallFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_SubExpr_Pos_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Meta_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SubExpr_Pos_toArray(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Array_size___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__3(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__4(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__5(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__6(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__8(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__9(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Invalid coordinate "};
static const lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__1;
static const lean_string_object l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " for "};
static const lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3;
static const lean_string_object l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lensing on types is not supported"};
static const lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_replaceSubexpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_replaceSubexpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_replaceSubexpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_replaceSubexpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Internal: Types should be handled by viewAux"};
static const lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_viewSubexpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_viewSubexpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_viewSubexpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_viewSubexpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_foldAncestors___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_foldAncestors___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_foldAncestors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_foldAncestors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Bad coordinate "};
static const lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__1;
static const lean_string_object l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Can't viewRaw the type of "};
static const lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_viewSubexpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_viewSubexpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewBindersCoord(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewBindersCoord___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders___redArg___lam__2(lean_object*, lean_object*);
static const lean_array_object l_Lean_Core_viewBinders___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Core_viewBinders___redArg___closed__0 = (const lean_object*)&l_Lean_Core_viewBinders___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Core_numBinders___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_size___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Core_numBinders___redArg___closed__0 = (const lean_object*)&l_Lean_Core_numBinders___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Core_numBinders___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_numBinders(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__0(lean_object* v_body_1_, lean_object* v_g_2_, lean_object* v_x_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_4_ = lean_expr_instantiate1(v_body_1_, v_x_3_);
v___x_5_ = lean_apply_1(v_g_2_, v___x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__0___boxed(lean_object* v_body_6_, lean_object* v_g_7_, lean_object* v_x_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__0(v_body_6_, v_g_7_, v_x_8_);
lean_dec_ref(v_x_8_);
lean_dec_ref(v_body_6_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__1(lean_object* v_fn_10_, lean_object* v_toPure_11_, lean_object* v_arg_12_, lean_object* v_e_13_, lean_object* v_____do__lift_14_){
_start:
{
size_t v___x_15_; size_t v___x_16_; uint8_t v___x_17_; 
v___x_15_ = lean_ptr_addr(v_fn_10_);
v___x_16_ = lean_ptr_addr(v_fn_10_);
v___x_17_ = lean_usize_dec_eq(v___x_15_, v___x_16_);
if (v___x_17_ == 0)
{
lean_object* v___x_18_; lean_object* v___x_19_; 
lean_dec_ref(v_e_13_);
v___x_18_ = l_Lean_Expr_app___override(v_fn_10_, v_____do__lift_14_);
v___x_19_ = lean_apply_2(v_toPure_11_, lean_box(0), v___x_18_);
return v___x_19_;
}
else
{
size_t v___x_20_; size_t v___x_21_; uint8_t v___x_22_; 
v___x_20_ = lean_ptr_addr(v_arg_12_);
v___x_21_ = lean_ptr_addr(v_____do__lift_14_);
v___x_22_ = lean_usize_dec_eq(v___x_20_, v___x_21_);
if (v___x_22_ == 0)
{
lean_object* v___x_23_; lean_object* v___x_24_; 
lean_dec_ref(v_e_13_);
v___x_23_ = l_Lean_Expr_app___override(v_fn_10_, v_____do__lift_14_);
v___x_24_ = lean_apply_2(v_toPure_11_, lean_box(0), v___x_23_);
return v___x_24_;
}
else
{
lean_object* v___x_25_; 
lean_dec_ref(v_____do__lift_14_);
lean_dec_ref(v_fn_10_);
v___x_25_ = lean_apply_2(v_toPure_11_, lean_box(0), v_e_13_);
return v___x_25_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__1___boxed(lean_object* v_fn_26_, lean_object* v_toPure_27_, lean_object* v_arg_28_, lean_object* v_e_29_, lean_object* v_____do__lift_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__1(v_fn_26_, v_toPure_27_, v_arg_28_, v_e_29_, v_____do__lift_30_);
lean_dec_ref(v_arg_28_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__2(lean_object* v___x_32_, uint8_t v___x_33_, uint8_t v___x_34_, lean_object* v_inst_35_, lean_object* v_____do__lift_36_){
_start:
{
uint8_t v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_37_ = 1;
v___x_38_ = lean_box(v___x_33_);
v___x_39_ = lean_box(v___x_34_);
v___x_40_ = lean_box(v___x_33_);
v___x_41_ = lean_box(v___x_34_);
v___x_42_ = lean_box(v___x_37_);
v___x_43_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_43_, 0, v___x_32_);
lean_closure_set(v___x_43_, 1, v_____do__lift_36_);
lean_closure_set(v___x_43_, 2, v___x_38_);
lean_closure_set(v___x_43_, 3, v___x_39_);
lean_closure_set(v___x_43_, 4, v___x_40_);
lean_closure_set(v___x_43_, 5, v___x_41_);
lean_closure_set(v___x_43_, 6, v___x_42_);
v___x_44_ = lean_apply_2(v_inst_35_, lean_box(0), v___x_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__2___boxed(lean_object* v___x_45_, lean_object* v___x_46_, lean_object* v___x_47_, lean_object* v_inst_48_, lean_object* v_____do__lift_49_){
_start:
{
uint8_t v___x_1209__boxed_50_; uint8_t v___x_1210__boxed_51_; lean_object* v_res_52_; 
v___x_1209__boxed_50_ = lean_unbox(v___x_46_);
v___x_1210__boxed_51_ = lean_unbox(v___x_47_);
v_res_52_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__2(v___x_45_, v___x_1209__boxed_50_, v___x_1210__boxed_51_, v_inst_48_, v_____do__lift_49_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__3(lean_object* v___x_53_, uint8_t v___x_54_, uint8_t v___x_55_, lean_object* v_inst_56_, lean_object* v_body_57_, lean_object* v_g_58_, lean_object* v_toBind_59_, lean_object* v_x_60_){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___f_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_61_ = lean_mk_empty_array_with_capacity(v___x_53_);
v___x_62_ = lean_array_push(v___x_61_, v_x_60_);
v___x_63_ = lean_box(v___x_54_);
v___x_64_ = lean_box(v___x_55_);
lean_inc_ref(v___x_62_);
v___f_65_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_65_, 0, v___x_62_);
lean_closure_set(v___f_65_, 1, v___x_63_);
lean_closure_set(v___f_65_, 2, v___x_64_);
lean_closure_set(v___f_65_, 3, v_inst_56_);
v___x_66_ = lean_expr_instantiate_rev(v_body_57_, v___x_62_);
lean_dec_ref(v___x_62_);
v___x_67_ = lean_apply_1(v_g_58_, v___x_66_);
v___x_68_ = lean_apply_4(v_toBind_59_, lean_box(0), lean_box(0), v___x_67_, v___f_65_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__3___boxed(lean_object* v___x_69_, lean_object* v___x_70_, lean_object* v___x_71_, lean_object* v_inst_72_, lean_object* v_body_73_, lean_object* v_g_74_, lean_object* v_toBind_75_, lean_object* v_x_76_){
_start:
{
uint8_t v___x_1240__boxed_77_; uint8_t v___x_1241__boxed_78_; lean_object* v_res_79_; 
v___x_1240__boxed_77_ = lean_unbox(v___x_70_);
v___x_1241__boxed_78_ = lean_unbox(v___x_71_);
v_res_79_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__3(v___x_69_, v___x_1240__boxed_77_, v___x_1241__boxed_78_, v_inst_72_, v_body_73_, v_g_74_, v_toBind_75_, v_x_76_);
lean_dec_ref(v_body_73_);
lean_dec(v___x_69_);
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__4(lean_object* v___x_80_, uint8_t v___x_81_, uint8_t v___x_82_, lean_object* v_inst_83_, lean_object* v_____do__lift_84_){
_start:
{
uint8_t v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_85_ = 1;
v___x_86_ = lean_box(v___x_81_);
v___x_87_ = lean_box(v___x_82_);
v___x_88_ = lean_box(v___x_82_);
v___x_89_ = lean_box(v___x_85_);
v___x_90_ = lean_alloc_closure((void*)(l_Lean_Meta_mkForallFVars___boxed), 11, 6);
lean_closure_set(v___x_90_, 0, v___x_80_);
lean_closure_set(v___x_90_, 1, v_____do__lift_84_);
lean_closure_set(v___x_90_, 2, v___x_86_);
lean_closure_set(v___x_90_, 3, v___x_87_);
lean_closure_set(v___x_90_, 4, v___x_88_);
lean_closure_set(v___x_90_, 5, v___x_89_);
v___x_91_ = lean_apply_2(v_inst_83_, lean_box(0), v___x_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__4___boxed(lean_object* v___x_92_, lean_object* v___x_93_, lean_object* v___x_94_, lean_object* v_inst_95_, lean_object* v_____do__lift_96_){
_start:
{
uint8_t v___x_1271__boxed_97_; uint8_t v___x_1272__boxed_98_; lean_object* v_res_99_; 
v___x_1271__boxed_97_ = lean_unbox(v___x_93_);
v___x_1272__boxed_98_ = lean_unbox(v___x_94_);
v_res_99_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__4(v___x_92_, v___x_1271__boxed_97_, v___x_1272__boxed_98_, v_inst_95_, v_____do__lift_96_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__5(lean_object* v___x_100_, uint8_t v___x_101_, uint8_t v___x_102_, lean_object* v_inst_103_, lean_object* v_body_104_, lean_object* v_g_105_, lean_object* v_toBind_106_, lean_object* v_x_107_){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___f_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_108_ = lean_mk_empty_array_with_capacity(v___x_100_);
v___x_109_ = lean_array_push(v___x_108_, v_x_107_);
v___x_110_ = lean_box(v___x_101_);
v___x_111_ = lean_box(v___x_102_);
lean_inc_ref(v___x_109_);
v___f_112_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__4___boxed), 5, 4);
lean_closure_set(v___f_112_, 0, v___x_109_);
lean_closure_set(v___f_112_, 1, v___x_110_);
lean_closure_set(v___f_112_, 2, v___x_111_);
lean_closure_set(v___f_112_, 3, v_inst_103_);
v___x_113_ = lean_expr_instantiate_rev(v_body_104_, v___x_109_);
lean_dec_ref(v___x_109_);
v___x_114_ = lean_apply_1(v_g_105_, v___x_113_);
v___x_115_ = lean_apply_4(v_toBind_106_, lean_box(0), lean_box(0), v___x_114_, v___f_112_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__5___boxed(lean_object* v___x_116_, lean_object* v___x_117_, lean_object* v___x_118_, lean_object* v_inst_119_, lean_object* v_body_120_, lean_object* v_g_121_, lean_object* v_toBind_122_, lean_object* v_x_123_){
_start:
{
uint8_t v___x_1300__boxed_124_; uint8_t v___x_1301__boxed_125_; lean_object* v_res_126_; 
v___x_1300__boxed_124_ = lean_unbox(v___x_117_);
v___x_1301__boxed_125_ = lean_unbox(v___x_118_);
v_res_126_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__5(v___x_116_, v___x_1300__boxed_124_, v___x_1301__boxed_125_, v_inst_119_, v_body_120_, v_g_121_, v_toBind_122_, v_x_123_);
lean_dec_ref(v_body_120_);
lean_dec(v___x_116_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__6(lean_object* v_type_127_, lean_object* v_declName_128_, lean_object* v_body_129_, uint8_t v_nondep_130_, lean_object* v_toPure_131_, lean_object* v_value_132_, lean_object* v_e_133_, lean_object* v_____do__lift_134_){
_start:
{
size_t v___x_135_; size_t v___x_136_; uint8_t v___x_137_; 
v___x_135_ = lean_ptr_addr(v_type_127_);
v___x_136_ = lean_ptr_addr(v_type_127_);
v___x_137_ = lean_usize_dec_eq(v___x_135_, v___x_136_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; lean_object* v___x_139_; 
lean_dec_ref(v_e_133_);
v___x_138_ = l_Lean_Expr_letE___override(v_declName_128_, v_type_127_, v_____do__lift_134_, v_body_129_, v_nondep_130_);
v___x_139_ = lean_apply_2(v_toPure_131_, lean_box(0), v___x_138_);
return v___x_139_;
}
else
{
size_t v___x_140_; size_t v___x_141_; uint8_t v___x_142_; 
v___x_140_ = lean_ptr_addr(v_value_132_);
v___x_141_ = lean_ptr_addr(v_____do__lift_134_);
v___x_142_ = lean_usize_dec_eq(v___x_140_, v___x_141_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; lean_object* v___x_144_; 
lean_dec_ref(v_e_133_);
v___x_143_ = l_Lean_Expr_letE___override(v_declName_128_, v_type_127_, v_____do__lift_134_, v_body_129_, v_nondep_130_);
v___x_144_ = lean_apply_2(v_toPure_131_, lean_box(0), v___x_143_);
return v___x_144_;
}
else
{
size_t v___x_145_; size_t v___x_146_; uint8_t v___x_147_; 
v___x_145_ = lean_ptr_addr(v_body_129_);
v___x_146_ = lean_ptr_addr(v_body_129_);
v___x_147_ = lean_usize_dec_eq(v___x_145_, v___x_146_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; lean_object* v___x_149_; 
lean_dec_ref(v_e_133_);
v___x_148_ = l_Lean_Expr_letE___override(v_declName_128_, v_type_127_, v_____do__lift_134_, v_body_129_, v_nondep_130_);
v___x_149_ = lean_apply_2(v_toPure_131_, lean_box(0), v___x_148_);
return v___x_149_;
}
else
{
lean_object* v___x_150_; 
lean_dec_ref(v_____do__lift_134_);
lean_dec_ref(v_body_129_);
lean_dec(v_declName_128_);
lean_dec_ref(v_type_127_);
v___x_150_ = lean_apply_2(v_toPure_131_, lean_box(0), v_e_133_);
return v___x_150_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__6___boxed(lean_object* v_type_151_, lean_object* v_declName_152_, lean_object* v_body_153_, lean_object* v_nondep_154_, lean_object* v_toPure_155_, lean_object* v_value_156_, lean_object* v_e_157_, lean_object* v_____do__lift_158_){
_start:
{
uint8_t v_nondep_1333__boxed_159_; lean_object* v_res_160_; 
v_nondep_1333__boxed_159_ = lean_unbox(v_nondep_154_);
v_res_160_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__6(v_type_151_, v_declName_152_, v_body_153_, v_nondep_1333__boxed_159_, v_toPure_155_, v_value_156_, v_e_157_, v_____do__lift_158_);
lean_dec_ref(v_value_156_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__7(lean_object* v_fn_161_, lean_object* v_arg_162_, lean_object* v_toPure_163_, lean_object* v_e_164_, lean_object* v_____do__lift_165_){
_start:
{
size_t v___x_166_; size_t v___x_167_; uint8_t v___x_168_; 
v___x_166_ = lean_ptr_addr(v_fn_161_);
v___x_167_ = lean_ptr_addr(v_____do__lift_165_);
v___x_168_ = lean_usize_dec_eq(v___x_166_, v___x_167_);
if (v___x_168_ == 0)
{
lean_object* v___x_169_; lean_object* v___x_170_; 
lean_dec_ref(v_e_164_);
v___x_169_ = l_Lean_Expr_app___override(v_____do__lift_165_, v_arg_162_);
v___x_170_ = lean_apply_2(v_toPure_163_, lean_box(0), v___x_169_);
return v___x_170_;
}
else
{
size_t v___x_171_; size_t v___x_172_; uint8_t v___x_173_; 
v___x_171_ = lean_ptr_addr(v_arg_162_);
v___x_172_ = lean_ptr_addr(v_arg_162_);
v___x_173_ = lean_usize_dec_eq(v___x_171_, v___x_172_);
if (v___x_173_ == 0)
{
lean_object* v___x_174_; lean_object* v___x_175_; 
lean_dec_ref(v_e_164_);
v___x_174_ = l_Lean_Expr_app___override(v_____do__lift_165_, v_arg_162_);
v___x_175_ = lean_apply_2(v_toPure_163_, lean_box(0), v___x_174_);
return v___x_175_;
}
else
{
lean_object* v___x_176_; 
lean_dec_ref(v_____do__lift_165_);
lean_dec_ref(v_arg_162_);
v___x_176_ = lean_apply_2(v_toPure_163_, lean_box(0), v_e_164_);
return v___x_176_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__7___boxed(lean_object* v_fn_177_, lean_object* v_arg_178_, lean_object* v_toPure_179_, lean_object* v_e_180_, lean_object* v_____do__lift_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__7(v_fn_177_, v_arg_178_, v_toPure_179_, v_e_180_, v_____do__lift_181_);
lean_dec_ref(v_fn_177_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__8(lean_object* v_binderType_183_, lean_object* v_binderName_184_, lean_object* v_body_185_, uint8_t v_binderInfo_186_, lean_object* v_toPure_187_, lean_object* v_e_188_, lean_object* v_____do__lift_189_){
_start:
{
size_t v___x_190_; size_t v___x_191_; uint8_t v___x_192_; 
v___x_190_ = lean_ptr_addr(v_binderType_183_);
v___x_191_ = lean_ptr_addr(v_____do__lift_189_);
v___x_192_ = lean_usize_dec_eq(v___x_190_, v___x_191_);
if (v___x_192_ == 0)
{
lean_object* v___x_193_; lean_object* v___x_194_; 
lean_dec_ref(v_e_188_);
v___x_193_ = l_Lean_Expr_lam___override(v_binderName_184_, v_____do__lift_189_, v_body_185_, v_binderInfo_186_);
v___x_194_ = lean_apply_2(v_toPure_187_, lean_box(0), v___x_193_);
return v___x_194_;
}
else
{
size_t v___x_195_; size_t v___x_196_; uint8_t v___x_197_; 
v___x_195_ = lean_ptr_addr(v_body_185_);
v___x_196_ = lean_ptr_addr(v_body_185_);
v___x_197_ = lean_usize_dec_eq(v___x_195_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; lean_object* v___x_199_; 
lean_dec_ref(v_e_188_);
v___x_198_ = l_Lean_Expr_lam___override(v_binderName_184_, v_____do__lift_189_, v_body_185_, v_binderInfo_186_);
v___x_199_ = lean_apply_2(v_toPure_187_, lean_box(0), v___x_198_);
return v___x_199_;
}
else
{
uint8_t v___x_200_; 
v___x_200_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_186_, v_binderInfo_186_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; lean_object* v___x_202_; 
lean_dec_ref(v_e_188_);
v___x_201_ = l_Lean_Expr_lam___override(v_binderName_184_, v_____do__lift_189_, v_body_185_, v_binderInfo_186_);
v___x_202_ = lean_apply_2(v_toPure_187_, lean_box(0), v___x_201_);
return v___x_202_;
}
else
{
lean_object* v___x_203_; 
lean_dec_ref(v_____do__lift_189_);
lean_dec_ref(v_body_185_);
lean_dec(v_binderName_184_);
v___x_203_ = lean_apply_2(v_toPure_187_, lean_box(0), v_e_188_);
return v___x_203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__8___boxed(lean_object* v_binderType_204_, lean_object* v_binderName_205_, lean_object* v_body_206_, lean_object* v_binderInfo_207_, lean_object* v_toPure_208_, lean_object* v_e_209_, lean_object* v_____do__lift_210_){
_start:
{
uint8_t v_binderInfo_1414__boxed_211_; lean_object* v_res_212_; 
v_binderInfo_1414__boxed_211_ = lean_unbox(v_binderInfo_207_);
v_res_212_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__8(v_binderType_204_, v_binderName_205_, v_body_206_, v_binderInfo_1414__boxed_211_, v_toPure_208_, v_e_209_, v_____do__lift_210_);
lean_dec_ref(v_binderType_204_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__9(lean_object* v_binderType_213_, lean_object* v_binderName_214_, lean_object* v_body_215_, uint8_t v_binderInfo_216_, lean_object* v_toPure_217_, lean_object* v_e_218_, lean_object* v_____do__lift_219_){
_start:
{
size_t v___x_220_; size_t v___x_221_; uint8_t v___x_222_; 
v___x_220_ = lean_ptr_addr(v_binderType_213_);
v___x_221_ = lean_ptr_addr(v_____do__lift_219_);
v___x_222_ = lean_usize_dec_eq(v___x_220_, v___x_221_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; lean_object* v___x_224_; 
lean_dec_ref(v_e_218_);
v___x_223_ = l_Lean_Expr_forallE___override(v_binderName_214_, v_____do__lift_219_, v_body_215_, v_binderInfo_216_);
v___x_224_ = lean_apply_2(v_toPure_217_, lean_box(0), v___x_223_);
return v___x_224_;
}
else
{
size_t v___x_225_; size_t v___x_226_; uint8_t v___x_227_; 
v___x_225_ = lean_ptr_addr(v_body_215_);
v___x_226_ = lean_ptr_addr(v_body_215_);
v___x_227_ = lean_usize_dec_eq(v___x_225_, v___x_226_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; lean_object* v___x_229_; 
lean_dec_ref(v_e_218_);
v___x_228_ = l_Lean_Expr_forallE___override(v_binderName_214_, v_____do__lift_219_, v_body_215_, v_binderInfo_216_);
v___x_229_ = lean_apply_2(v_toPure_217_, lean_box(0), v___x_228_);
return v___x_229_;
}
else
{
uint8_t v___x_230_; 
v___x_230_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_216_, v_binderInfo_216_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; 
lean_dec_ref(v_e_218_);
v___x_231_ = l_Lean_Expr_forallE___override(v_binderName_214_, v_____do__lift_219_, v_body_215_, v_binderInfo_216_);
v___x_232_ = lean_apply_2(v_toPure_217_, lean_box(0), v___x_231_);
return v___x_232_;
}
else
{
lean_object* v___x_233_; 
lean_dec_ref(v_____do__lift_219_);
lean_dec_ref(v_body_215_);
lean_dec(v_binderName_214_);
v___x_233_ = lean_apply_2(v_toPure_217_, lean_box(0), v_e_218_);
return v___x_233_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__9___boxed(lean_object* v_binderType_234_, lean_object* v_binderName_235_, lean_object* v_body_236_, lean_object* v_binderInfo_237_, lean_object* v_toPure_238_, lean_object* v_e_239_, lean_object* v_____do__lift_240_){
_start:
{
uint8_t v_binderInfo_1457__boxed_241_; lean_object* v_res_242_; 
v_binderInfo_1457__boxed_241_ = lean_unbox(v_binderInfo_237_);
v_res_242_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__9(v_binderType_234_, v_binderName_235_, v_body_236_, v_binderInfo_1457__boxed_241_, v_toPure_238_, v_e_239_, v_____do__lift_240_);
lean_dec_ref(v_binderType_234_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__10(lean_object* v_type_243_, lean_object* v_declName_244_, lean_object* v_value_245_, lean_object* v_body_246_, uint8_t v_nondep_247_, lean_object* v_toPure_248_, lean_object* v_e_249_, lean_object* v_____do__lift_250_){
_start:
{
size_t v___x_251_; size_t v___x_252_; uint8_t v___x_253_; 
v___x_251_ = lean_ptr_addr(v_type_243_);
v___x_252_ = lean_ptr_addr(v_____do__lift_250_);
v___x_253_ = lean_usize_dec_eq(v___x_251_, v___x_252_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; lean_object* v___x_255_; 
lean_dec_ref(v_e_249_);
v___x_254_ = l_Lean_Expr_letE___override(v_declName_244_, v_____do__lift_250_, v_value_245_, v_body_246_, v_nondep_247_);
v___x_255_ = lean_apply_2(v_toPure_248_, lean_box(0), v___x_254_);
return v___x_255_;
}
else
{
size_t v___x_256_; size_t v___x_257_; uint8_t v___x_258_; 
v___x_256_ = lean_ptr_addr(v_value_245_);
v___x_257_ = lean_ptr_addr(v_value_245_);
v___x_258_ = lean_usize_dec_eq(v___x_256_, v___x_257_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; lean_object* v___x_260_; 
lean_dec_ref(v_e_249_);
v___x_259_ = l_Lean_Expr_letE___override(v_declName_244_, v_____do__lift_250_, v_value_245_, v_body_246_, v_nondep_247_);
v___x_260_ = lean_apply_2(v_toPure_248_, lean_box(0), v___x_259_);
return v___x_260_;
}
else
{
size_t v___x_261_; size_t v___x_262_; uint8_t v___x_263_; 
v___x_261_ = lean_ptr_addr(v_body_246_);
v___x_262_ = lean_ptr_addr(v_body_246_);
v___x_263_ = lean_usize_dec_eq(v___x_261_, v___x_262_);
if (v___x_263_ == 0)
{
lean_object* v___x_264_; lean_object* v___x_265_; 
lean_dec_ref(v_e_249_);
v___x_264_ = l_Lean_Expr_letE___override(v_declName_244_, v_____do__lift_250_, v_value_245_, v_body_246_, v_nondep_247_);
v___x_265_ = lean_apply_2(v_toPure_248_, lean_box(0), v___x_264_);
return v___x_265_;
}
else
{
lean_object* v___x_266_; 
lean_dec_ref(v_____do__lift_250_);
lean_dec_ref(v_body_246_);
lean_dec_ref(v_value_245_);
lean_dec(v_declName_244_);
v___x_266_ = lean_apply_2(v_toPure_248_, lean_box(0), v_e_249_);
return v___x_266_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__10___boxed(lean_object* v_type_267_, lean_object* v_declName_268_, lean_object* v_value_269_, lean_object* v_body_270_, lean_object* v_nondep_271_, lean_object* v_toPure_272_, lean_object* v_e_273_, lean_object* v_____do__lift_274_){
_start:
{
uint8_t v_nondep_1501__boxed_275_; lean_object* v_res_276_; 
v_nondep_1501__boxed_275_ = lean_unbox(v_nondep_271_);
v_res_276_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__10(v_type_267_, v_declName_268_, v_value_269_, v_body_270_, v_nondep_1501__boxed_275_, v_toPure_272_, v_e_273_, v_____do__lift_274_);
lean_dec_ref(v_type_267_);
return v_res_276_;
}
}
static lean_object* _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__1(void){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_278_ = ((lean_object*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__0));
v___x_279_ = l_Lean_stringToMessageData(v___x_278_);
return v___x_279_;
}
}
static lean_object* _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3(void){
_start:
{
lean_object* v___x_281_; lean_object* v___x_282_; 
v___x_281_ = ((lean_object*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__2));
v___x_282_ = l_Lean_stringToMessageData(v___x_281_);
return v___x_282_;
}
}
static lean_object* _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__5(void){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_284_ = ((lean_object*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__4));
v___x_285_ = l_Lean_stringToMessageData(v___x_284_);
return v___x_285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg(lean_object* v_inst_286_, lean_object* v_inst_287_, lean_object* v_inst_288_, lean_object* v_inst_289_, lean_object* v_g_290_, lean_object* v_n_291_, lean_object* v_e_292_){
_start:
{
lean_object* v_c_294_; lean_object* v_e_295_; lean_object* v_toApplicative_306_; lean_object* v_toBind_307_; lean_object* v_toFunctor_308_; lean_object* v_toPure_309_; lean_object* v_n_311_; lean_object* v_a_312_; lean_object* v___x_317_; uint8_t v___x_318_; 
v_toApplicative_306_ = lean_ctor_get(v_inst_286_, 0);
v_toBind_307_ = lean_ctor_get(v_inst_286_, 1);
v_toFunctor_308_ = lean_ctor_get(v_toApplicative_306_, 0);
v_toPure_309_ = lean_ctor_get(v_toApplicative_306_, 1);
v___x_317_ = lean_unsigned_to_nat(0u);
v___x_318_ = lean_nat_dec_eq(v_n_291_, v___x_317_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_319_ = lean_unsigned_to_nat(1u);
v___x_320_ = lean_nat_dec_eq(v_n_291_, v___x_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; uint8_t v___x_322_; 
v___x_321_ = lean_unsigned_to_nat(2u);
v___x_322_ = lean_nat_dec_eq(v_n_291_, v___x_321_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; uint8_t v___x_324_; 
v___x_323_ = lean_unsigned_to_nat(3u);
v___x_324_ = lean_nat_dec_eq(v_n_291_, v___x_323_);
if (v___x_324_ == 0)
{
if (lean_ptr_tag(v_e_292_) == 10)
{
lean_object* v_expr_325_; 
v_expr_325_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref(v_expr_325_);
v_n_311_ = v_n_291_;
v_a_312_ = v_expr_325_;
goto v___jp_310_;
}
else
{
lean_dec(v_g_290_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
v_c_294_ = v_n_291_;
v_e_295_ = v_e_292_;
goto v___jp_293_;
}
}
else
{
lean_dec(v_n_291_);
if (lean_ptr_tag(v_e_292_) == 10)
{
lean_object* v_expr_326_; 
v_expr_326_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref(v_expr_326_);
v_n_311_ = v___x_323_;
v_a_312_ = v_expr_326_;
goto v___jp_310_;
}
else
{
lean_object* v___x_327_; lean_object* v___x_328_; 
lean_dec_ref(v_e_292_);
lean_dec(v_g_290_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
v___x_327_ = lean_obj_once(&l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__5, &l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__5_once, _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__5);
v___x_328_ = l_Lean_throwError___redArg(v_inst_286_, v_inst_289_, v___x_327_);
return v___x_328_;
}
}
}
else
{
lean_dec(v_n_291_);
switch(lean_ptr_tag(v_e_292_))
{
case 8:
{
lean_object* v_declName_329_; lean_object* v_type_330_; lean_object* v_value_331_; lean_object* v_body_332_; uint8_t v_nondep_333_; lean_object* v___f_334_; uint8_t v___x_335_; lean_object* v___x_336_; 
lean_dec_ref(v_inst_289_);
v_declName_329_ = lean_ctor_get(v_e_292_, 0);
lean_inc(v_declName_329_);
v_type_330_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref(v_type_330_);
v_value_331_ = lean_ctor_get(v_e_292_, 2);
lean_inc_ref(v_value_331_);
v_body_332_ = lean_ctor_get(v_e_292_, 3);
lean_inc_ref(v_body_332_);
v_nondep_333_ = lean_ctor_get_uint8(v_e_292_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_292_, 4);
v___f_334_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_334_, 0, v_body_332_);
lean_closure_set(v___f_334_, 1, v_g_290_);
v___x_335_ = 0;
v___x_336_ = l_Lean_Meta_mapLetDecl___redArg(v_inst_288_, v_inst_286_, v_inst_287_, v_declName_329_, v_type_330_, v_value_331_, v___f_334_, v_nondep_333_, v___x_335_, v___x_320_);
return v___x_336_;
}
case 10:
{
lean_object* v_expr_337_; 
v_expr_337_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref(v_expr_337_);
v_n_311_ = v___x_321_;
v_a_312_ = v_expr_337_;
goto v___jp_310_;
}
default: 
{
lean_dec(v_g_290_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
v_c_294_ = v___x_321_;
v_e_295_ = v_e_292_;
goto v___jp_293_;
}
}
}
}
else
{
lean_dec(v_n_291_);
switch(lean_ptr_tag(v_e_292_))
{
case 5:
{
lean_object* v_fn_338_; lean_object* v_arg_339_; lean_object* v___f_340_; lean_object* v___x_341_; lean_object* v___x_342_; 
lean_inc(v_toPure_309_);
lean_inc(v_toBind_307_);
lean_dec_ref(v_inst_289_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
lean_dec_ref(v_inst_286_);
v_fn_338_ = lean_ctor_get(v_e_292_, 0);
lean_inc_ref(v_fn_338_);
v_arg_339_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref_n(v_arg_339_, 2);
v___f_340_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_340_, 0, v_fn_338_);
lean_closure_set(v___f_340_, 1, v_toPure_309_);
lean_closure_set(v___f_340_, 2, v_arg_339_);
lean_closure_set(v___f_340_, 3, v_e_292_);
v___x_341_ = lean_apply_1(v_g_290_, v_arg_339_);
v___x_342_ = lean_apply_4(v_toBind_307_, lean_box(0), lean_box(0), v___x_341_, v___f_340_);
return v___x_342_;
}
case 6:
{
lean_object* v_binderName_343_; lean_object* v_binderType_344_; lean_object* v_body_345_; uint8_t v_binderInfo_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___f_349_; uint8_t v___x_350_; lean_object* v___x_351_; 
lean_dec_ref(v_inst_289_);
v_binderName_343_ = lean_ctor_get(v_e_292_, 0);
lean_inc(v_binderName_343_);
v_binderType_344_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref(v_binderType_344_);
v_body_345_ = lean_ctor_get(v_e_292_, 2);
lean_inc_ref(v_body_345_);
v_binderInfo_346_ = lean_ctor_get_uint8(v_e_292_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_292_, 3);
v___x_347_ = lean_box(v___x_318_);
v___x_348_ = lean_box(v___x_320_);
lean_inc(v_toBind_307_);
v___f_349_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_349_, 0, v___x_319_);
lean_closure_set(v___f_349_, 1, v___x_347_);
lean_closure_set(v___f_349_, 2, v___x_348_);
lean_closure_set(v___f_349_, 3, v_inst_287_);
lean_closure_set(v___f_349_, 4, v_body_345_);
lean_closure_set(v___f_349_, 5, v_g_290_);
lean_closure_set(v___f_349_, 6, v_toBind_307_);
v___x_350_ = 0;
v___x_351_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_288_, v_inst_286_, v_binderName_343_, v_binderInfo_346_, v_binderType_344_, v___f_349_, v___x_350_);
return v___x_351_;
}
case 7:
{
lean_object* v_binderName_352_; lean_object* v_binderType_353_; lean_object* v_body_354_; uint8_t v_binderInfo_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___f_358_; uint8_t v___x_359_; lean_object* v___x_360_; 
lean_dec_ref(v_inst_289_);
v_binderName_352_ = lean_ctor_get(v_e_292_, 0);
lean_inc(v_binderName_352_);
v_binderType_353_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref(v_binderType_353_);
v_body_354_ = lean_ctor_get(v_e_292_, 2);
lean_inc_ref(v_body_354_);
v_binderInfo_355_ = lean_ctor_get_uint8(v_e_292_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_292_, 3);
v___x_356_ = lean_box(v___x_318_);
v___x_357_ = lean_box(v___x_320_);
lean_inc(v_toBind_307_);
v___f_358_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__5___boxed), 8, 7);
lean_closure_set(v___f_358_, 0, v___x_319_);
lean_closure_set(v___f_358_, 1, v___x_356_);
lean_closure_set(v___f_358_, 2, v___x_357_);
lean_closure_set(v___f_358_, 3, v_inst_287_);
lean_closure_set(v___f_358_, 4, v_body_354_);
lean_closure_set(v___f_358_, 5, v_g_290_);
lean_closure_set(v___f_358_, 6, v_toBind_307_);
v___x_359_ = 0;
v___x_360_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_288_, v_inst_286_, v_binderName_352_, v_binderInfo_355_, v_binderType_353_, v___f_358_, v___x_359_);
return v___x_360_;
}
case 8:
{
lean_object* v_declName_361_; lean_object* v_type_362_; lean_object* v_value_363_; lean_object* v_body_364_; uint8_t v_nondep_365_; lean_object* v___x_366_; lean_object* v___f_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
lean_inc(v_toPure_309_);
lean_inc(v_toBind_307_);
lean_dec_ref(v_inst_289_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
lean_dec_ref(v_inst_286_);
v_declName_361_ = lean_ctor_get(v_e_292_, 0);
lean_inc(v_declName_361_);
v_type_362_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref(v_type_362_);
v_value_363_ = lean_ctor_get(v_e_292_, 2);
lean_inc_ref_n(v_value_363_, 2);
v_body_364_ = lean_ctor_get(v_e_292_, 3);
lean_inc_ref(v_body_364_);
v_nondep_365_ = lean_ctor_get_uint8(v_e_292_, sizeof(void*)*4 + 8);
v___x_366_ = lean_box(v_nondep_365_);
v___f_367_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__6___boxed), 8, 7);
lean_closure_set(v___f_367_, 0, v_type_362_);
lean_closure_set(v___f_367_, 1, v_declName_361_);
lean_closure_set(v___f_367_, 2, v_body_364_);
lean_closure_set(v___f_367_, 3, v___x_366_);
lean_closure_set(v___f_367_, 4, v_toPure_309_);
lean_closure_set(v___f_367_, 5, v_value_363_);
lean_closure_set(v___f_367_, 6, v_e_292_);
v___x_368_ = lean_apply_1(v_g_290_, v_value_363_);
v___x_369_ = lean_apply_4(v_toBind_307_, lean_box(0), lean_box(0), v___x_368_, v___f_367_);
return v___x_369_;
}
case 10:
{
lean_object* v_expr_370_; 
v_expr_370_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref(v_expr_370_);
v_n_311_ = v___x_319_;
v_a_312_ = v_expr_370_;
goto v___jp_310_;
}
default: 
{
lean_dec(v_g_290_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
v_c_294_ = v___x_319_;
v_e_295_ = v_e_292_;
goto v___jp_293_;
}
}
}
}
else
{
lean_dec(v_n_291_);
switch(lean_ptr_tag(v_e_292_))
{
case 5:
{
lean_object* v_fn_371_; lean_object* v_arg_372_; lean_object* v___f_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
lean_inc(v_toPure_309_);
lean_inc(v_toBind_307_);
lean_dec_ref(v_inst_289_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
lean_dec_ref(v_inst_286_);
v_fn_371_ = lean_ctor_get(v_e_292_, 0);
lean_inc_ref_n(v_fn_371_, 2);
v_arg_372_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref(v_arg_372_);
v___f_373_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__7___boxed), 5, 4);
lean_closure_set(v___f_373_, 0, v_fn_371_);
lean_closure_set(v___f_373_, 1, v_arg_372_);
lean_closure_set(v___f_373_, 2, v_toPure_309_);
lean_closure_set(v___f_373_, 3, v_e_292_);
v___x_374_ = lean_apply_1(v_g_290_, v_fn_371_);
v___x_375_ = lean_apply_4(v_toBind_307_, lean_box(0), lean_box(0), v___x_374_, v___f_373_);
return v___x_375_;
}
case 6:
{
lean_object* v_binderName_376_; lean_object* v_binderType_377_; lean_object* v_body_378_; uint8_t v_binderInfo_379_; lean_object* v___x_380_; lean_object* v___f_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
lean_inc(v_toPure_309_);
lean_inc(v_toBind_307_);
lean_dec_ref(v_inst_289_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
lean_dec_ref(v_inst_286_);
v_binderName_376_ = lean_ctor_get(v_e_292_, 0);
lean_inc(v_binderName_376_);
v_binderType_377_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref_n(v_binderType_377_, 2);
v_body_378_ = lean_ctor_get(v_e_292_, 2);
lean_inc_ref(v_body_378_);
v_binderInfo_379_ = lean_ctor_get_uint8(v_e_292_, sizeof(void*)*3 + 8);
v___x_380_ = lean_box(v_binderInfo_379_);
v___f_381_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__8___boxed), 7, 6);
lean_closure_set(v___f_381_, 0, v_binderType_377_);
lean_closure_set(v___f_381_, 1, v_binderName_376_);
lean_closure_set(v___f_381_, 2, v_body_378_);
lean_closure_set(v___f_381_, 3, v___x_380_);
lean_closure_set(v___f_381_, 4, v_toPure_309_);
lean_closure_set(v___f_381_, 5, v_e_292_);
v___x_382_ = lean_apply_1(v_g_290_, v_binderType_377_);
v___x_383_ = lean_apply_4(v_toBind_307_, lean_box(0), lean_box(0), v___x_382_, v___f_381_);
return v___x_383_;
}
case 7:
{
lean_object* v_binderName_384_; lean_object* v_binderType_385_; lean_object* v_body_386_; uint8_t v_binderInfo_387_; lean_object* v___x_388_; lean_object* v___f_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
lean_inc(v_toPure_309_);
lean_inc(v_toBind_307_);
lean_dec_ref(v_inst_289_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
lean_dec_ref(v_inst_286_);
v_binderName_384_ = lean_ctor_get(v_e_292_, 0);
lean_inc(v_binderName_384_);
v_binderType_385_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref_n(v_binderType_385_, 2);
v_body_386_ = lean_ctor_get(v_e_292_, 2);
lean_inc_ref(v_body_386_);
v_binderInfo_387_ = lean_ctor_get_uint8(v_e_292_, sizeof(void*)*3 + 8);
v___x_388_ = lean_box(v_binderInfo_387_);
v___f_389_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__9___boxed), 7, 6);
lean_closure_set(v___f_389_, 0, v_binderType_385_);
lean_closure_set(v___f_389_, 1, v_binderName_384_);
lean_closure_set(v___f_389_, 2, v_body_386_);
lean_closure_set(v___f_389_, 3, v___x_388_);
lean_closure_set(v___f_389_, 4, v_toPure_309_);
lean_closure_set(v___f_389_, 5, v_e_292_);
v___x_390_ = lean_apply_1(v_g_290_, v_binderType_385_);
v___x_391_ = lean_apply_4(v_toBind_307_, lean_box(0), lean_box(0), v___x_390_, v___f_389_);
return v___x_391_;
}
case 8:
{
lean_object* v_declName_392_; lean_object* v_type_393_; lean_object* v_value_394_; lean_object* v_body_395_; uint8_t v_nondep_396_; lean_object* v___x_397_; lean_object* v___f_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
lean_inc(v_toPure_309_);
lean_inc(v_toBind_307_);
lean_dec_ref(v_inst_289_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
lean_dec_ref(v_inst_286_);
v_declName_392_ = lean_ctor_get(v_e_292_, 0);
lean_inc(v_declName_392_);
v_type_393_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref_n(v_type_393_, 2);
v_value_394_ = lean_ctor_get(v_e_292_, 2);
lean_inc_ref(v_value_394_);
v_body_395_ = lean_ctor_get(v_e_292_, 3);
lean_inc_ref(v_body_395_);
v_nondep_396_ = lean_ctor_get_uint8(v_e_292_, sizeof(void*)*4 + 8);
v___x_397_ = lean_box(v_nondep_396_);
v___f_398_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___lam__10___boxed), 8, 7);
lean_closure_set(v___f_398_, 0, v_type_393_);
lean_closure_set(v___f_398_, 1, v_declName_392_);
lean_closure_set(v___f_398_, 2, v_value_394_);
lean_closure_set(v___f_398_, 3, v_body_395_);
lean_closure_set(v___f_398_, 4, v___x_397_);
lean_closure_set(v___f_398_, 5, v_toPure_309_);
lean_closure_set(v___f_398_, 6, v_e_292_);
v___x_399_ = lean_apply_1(v_g_290_, v_type_393_);
v___x_400_ = lean_apply_4(v_toBind_307_, lean_box(0), lean_box(0), v___x_399_, v___f_398_);
return v___x_400_;
}
case 11:
{
lean_object* v_struct_401_; lean_object* v_map_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
lean_inc_ref(v_toFunctor_308_);
lean_dec_ref(v_inst_289_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
lean_dec_ref(v_inst_286_);
v_struct_401_ = lean_ctor_get(v_e_292_, 2);
lean_inc_ref(v_struct_401_);
v_map_402_ = lean_ctor_get(v_toFunctor_308_, 0);
lean_inc(v_map_402_);
lean_dec_ref(v_toFunctor_308_);
v___x_403_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateProj_x21Impl), 2, 1);
lean_closure_set(v___x_403_, 0, v_e_292_);
v___x_404_ = lean_apply_1(v_g_290_, v_struct_401_);
v___x_405_ = lean_apply_4(v_map_402_, lean_box(0), lean_box(0), v___x_403_, v___x_404_);
return v___x_405_;
}
case 10:
{
lean_object* v_expr_406_; 
v_expr_406_ = lean_ctor_get(v_e_292_, 1);
lean_inc_ref(v_expr_406_);
v_n_311_ = v___x_317_;
v_a_312_ = v_expr_406_;
goto v___jp_310_;
}
default: 
{
lean_dec(v_g_290_);
lean_dec_ref(v_inst_288_);
lean_dec(v_inst_287_);
v_c_294_ = v___x_317_;
v_e_295_ = v_e_292_;
goto v___jp_293_;
}
}
}
v___jp_293_:
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_296_ = lean_obj_once(&l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__1, &l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__1_once, _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__1);
v___x_297_ = l_Nat_reprFast(v_c_294_);
lean_dec(v_c_294_);
v___x_298_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
v___x_299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
v___x_300_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_300_, 0, v___x_296_);
lean_ctor_set(v___x_300_, 1, v___x_299_);
v___x_301_ = lean_obj_once(&l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3, &l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3_once, _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3);
v___x_302_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_302_, 0, v___x_300_);
lean_ctor_set(v___x_302_, 1, v___x_301_);
v___x_303_ = l_Lean_MessageData_ofExpr(v_e_295_);
v___x_304_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_302_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
v___x_305_ = l_Lean_throwError___redArg(v_inst_286_, v_inst_289_, v___x_304_);
return v___x_305_;
}
v___jp_310_:
{
lean_object* v_map_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v_map_313_ = lean_ctor_get(v_toFunctor_308_, 0);
lean_inc(v_map_313_);
v___x_314_ = lean_alloc_closure((void*)(l___private_Lean_Expr_0__Lean_Expr_updateMData_x21Impl), 2, 1);
lean_closure_set(v___x_314_, 0, v_e_292_);
v___x_315_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg(v_inst_286_, v_inst_287_, v_inst_288_, v_inst_289_, v_g_290_, v_n_311_, v_a_312_);
v___x_316_ = lean_apply_4(v_map_313_, lean_box(0), lean_box(0), v___x_314_, v___x_315_);
return v___x_316_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord(lean_object* v_M_407_, lean_object* v_inst_408_, lean_object* v_inst_409_, lean_object* v_inst_410_, lean_object* v_inst_411_, lean_object* v_g_412_, lean_object* v_n_413_, lean_object* v_e_414_){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg(v_inst_408_, v_inst_409_, v_inst_410_, v_inst_411_, v_g_412_, v_n_413_, v_e_414_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensAux___redArg(lean_object* v_inst_416_, lean_object* v_inst_417_, lean_object* v_inst_418_, lean_object* v_inst_419_, lean_object* v_g_420_, lean_object* v_x_421_, lean_object* v_x_422_){
_start:
{
if (!lean_is_scalar(v_x_421_))
{
lean_object* v_head_424_; lean_object* v_tail_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
v_head_424_ = lean_ctor_get(v_x_421_, 0);
lean_inc(v_head_424_);
v_tail_425_ = lean_ctor_get(v_x_421_, 1);
lean_inc(v_tail_425_);
lean_dec_ref_known(v_x_421_, 2);
lean_inc_ref(v_inst_419_);
lean_inc_ref(v_inst_418_);
lean_inc(v_inst_417_);
lean_inc_ref(v_inst_416_);
v___x_426_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensAux___redArg), 7, 6);
lean_closure_set(v___x_426_, 0, v_inst_416_);
lean_closure_set(v___x_426_, 1, v_inst_417_);
lean_closure_set(v___x_426_, 2, v_inst_418_);
lean_closure_set(v___x_426_, 3, v_inst_419_);
lean_closure_set(v___x_426_, 4, v_g_420_);
lean_closure_set(v___x_426_, 5, v_tail_425_);
v___x_427_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg(v_inst_416_, v_inst_417_, v_inst_418_, v_inst_419_, v___x_426_, v_head_424_, v_x_422_);
return v___x_427_;
}
else
{
lean_object* v___x_423_; 
lean_dec_ref(v_inst_419_);
lean_dec_ref(v_inst_418_);
lean_dec(v_inst_417_);
lean_dec_ref(v_inst_416_);
v___x_423_ = lean_apply_1(v_g_420_, v_x_422_);
return v___x_423_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensAux(lean_object* v_M_428_, lean_object* v_inst_429_, lean_object* v_inst_430_, lean_object* v_inst_431_, lean_object* v_inst_432_, lean_object* v_g_433_, lean_object* v_x_434_, lean_object* v_x_435_){
_start:
{
lean_object* v___x_436_; 
v___x_436_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensAux___redArg(v_inst_429_, v_inst_430_, v_inst_431_, v_inst_432_, v_g_433_, v_x_434_, v_x_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_replaceSubexpr___redArg(lean_object* v_inst_437_, lean_object* v_inst_438_, lean_object* v_inst_439_, lean_object* v_inst_440_, lean_object* v_replace_441_, lean_object* v_p_442_, lean_object* v_root_443_){
_start:
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_444_ = l_Lean_SubExpr_Pos_toArray(v_p_442_);
v___x_445_ = lean_array_to_list(v___x_444_);
v___x_446_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensAux___redArg(v_inst_437_, v_inst_438_, v_inst_439_, v_inst_440_, v_replace_441_, v___x_445_, v_root_443_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_replaceSubexpr___redArg___boxed(lean_object* v_inst_447_, lean_object* v_inst_448_, lean_object* v_inst_449_, lean_object* v_inst_450_, lean_object* v_replace_451_, lean_object* v_p_452_, lean_object* v_root_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l_Lean_Meta_replaceSubexpr___redArg(v_inst_447_, v_inst_448_, v_inst_449_, v_inst_450_, v_replace_451_, v_p_452_, v_root_453_);
lean_dec(v_p_452_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_replaceSubexpr(lean_object* v_M_455_, lean_object* v_inst_456_, lean_object* v_inst_457_, lean_object* v_inst_458_, lean_object* v_inst_459_, lean_object* v_replace_460_, lean_object* v_p_461_, lean_object* v_root_462_){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = l_Lean_Meta_replaceSubexpr___redArg(v_inst_456_, v_inst_457_, v_inst_458_, v_inst_459_, v_replace_460_, v_p_461_, v_root_462_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_replaceSubexpr___boxed(lean_object* v_M_464_, lean_object* v_inst_465_, lean_object* v_inst_466_, lean_object* v_inst_467_, lean_object* v_inst_468_, lean_object* v_replace_469_, lean_object* v_p_470_, lean_object* v_root_471_){
_start:
{
lean_object* v_res_472_; 
v_res_472_ = l_Lean_Meta_replaceSubexpr(v_M_464_, v_inst_465_, v_inst_466_, v_inst_467_, v_inst_468_, v_replace_469_, v_p_470_, v_root_471_);
lean_dec(v_p_470_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___lam__0(lean_object* v_fvars_473_, lean_object* v_k_474_, lean_object* v_body_475_, lean_object* v_x_476_){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_477_ = lean_array_push(v_fvars_473_, v_x_476_);
v___x_478_ = lean_apply_2(v_k_474_, v___x_477_, v_body_475_);
return v___x_478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___lam__1(lean_object* v_fvars_479_, lean_object* v_k_480_, lean_object* v_b_481_, lean_object* v_x_482_){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_483_ = lean_array_push(v_fvars_479_, v_x_482_);
v___x_484_ = lean_apply_2(v_k_480_, v___x_483_, v_b_481_);
return v___x_484_;
}
}
static lean_object* _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___closed__1(void){
_start:
{
lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_486_ = ((lean_object*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___closed__0));
v___x_487_ = l_Lean_stringToMessageData(v___x_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg(lean_object* v_inst_488_, lean_object* v_inst_489_, lean_object* v_inst_490_, lean_object* v_k_491_, lean_object* v_fvars_492_, lean_object* v_n_493_, lean_object* v_e_494_){
_start:
{
lean_object* v_c_496_; lean_object* v_e_497_; lean_object* v_n_509_; lean_object* v_y_510_; lean_object* v_b_511_; uint8_t v_c_512_; lean_object* v___x_517_; uint8_t v___x_518_; 
v___x_517_ = lean_unsigned_to_nat(3u);
v___x_518_ = lean_nat_dec_eq(v_n_493_, v___x_517_);
if (v___x_518_ == 0)
{
lean_object* v___x_519_; uint8_t v___x_520_; 
v___x_519_ = lean_unsigned_to_nat(0u);
v___x_520_ = lean_nat_dec_eq(v_n_493_, v___x_519_);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_521_ = lean_unsigned_to_nat(1u);
v___x_522_ = lean_nat_dec_eq(v_n_493_, v___x_521_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = lean_unsigned_to_nat(2u);
v___x_524_ = lean_nat_dec_eq(v_n_493_, v___x_523_);
if (v___x_524_ == 0)
{
if (lean_ptr_tag(v_e_494_) == 10)
{
lean_object* v_expr_525_; 
v_expr_525_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_expr_525_);
lean_dec_ref_known(v_e_494_, 2);
v_e_494_ = v_expr_525_;
goto _start;
}
else
{
lean_dec_ref(v_fvars_492_);
lean_dec(v_k_491_);
lean_dec_ref(v_inst_489_);
v_c_496_ = v_n_493_;
v_e_497_ = v_e_494_;
goto v___jp_495_;
}
}
else
{
switch(lean_ptr_tag(v_e_494_))
{
case 8:
{
lean_object* v_declName_527_; lean_object* v_type_528_; lean_object* v_value_529_; lean_object* v_body_530_; lean_object* v___f_531_; lean_object* v___x_532_; lean_object* v___x_533_; uint8_t v___x_534_; lean_object* v___x_535_; 
lean_dec_ref(v_inst_490_);
v_declName_527_ = lean_ctor_get(v_e_494_, 0);
lean_inc(v_declName_527_);
v_type_528_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_type_528_);
v_value_529_ = lean_ctor_get(v_e_494_, 2);
lean_inc_ref(v_value_529_);
v_body_530_ = lean_ctor_get(v_e_494_, 3);
lean_inc_ref(v_body_530_);
lean_dec_ref_known(v_e_494_, 4);
lean_inc_ref(v_fvars_492_);
v___f_531_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___lam__0), 4, 3);
lean_closure_set(v___f_531_, 0, v_fvars_492_);
lean_closure_set(v___f_531_, 1, v_k_491_);
lean_closure_set(v___f_531_, 2, v_body_530_);
v___x_532_ = lean_expr_instantiate_rev(v_type_528_, v_fvars_492_);
lean_dec_ref(v_type_528_);
v___x_533_ = lean_expr_instantiate_rev(v_value_529_, v_fvars_492_);
lean_dec_ref(v_fvars_492_);
lean_dec_ref(v_value_529_);
v___x_534_ = 0;
v___x_535_ = l_Lean_Meta_withLetDecl___redArg(v_inst_489_, v_inst_488_, v_declName_527_, v___x_532_, v___x_533_, v___f_531_, v___x_522_, v___x_534_);
return v___x_535_;
}
case 10:
{
lean_object* v_expr_536_; 
v_expr_536_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_expr_536_);
lean_dec_ref_known(v_e_494_, 2);
v_n_493_ = v___x_523_;
v_e_494_ = v_expr_536_;
goto _start;
}
default: 
{
lean_dec_ref(v_fvars_492_);
lean_dec(v_k_491_);
lean_dec_ref(v_inst_489_);
v_c_496_ = v___x_523_;
v_e_497_ = v_e_494_;
goto v___jp_495_;
}
}
}
}
else
{
switch(lean_ptr_tag(v_e_494_))
{
case 5:
{
lean_object* v_arg_538_; lean_object* v___x_539_; 
lean_dec_ref(v_inst_490_);
lean_dec_ref(v_inst_489_);
lean_dec_ref(v_inst_488_);
v_arg_538_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_arg_538_);
lean_dec_ref_known(v_e_494_, 2);
v___x_539_ = lean_apply_2(v_k_491_, v_fvars_492_, v_arg_538_);
return v___x_539_;
}
case 6:
{
lean_object* v_binderName_540_; lean_object* v_binderType_541_; lean_object* v_body_542_; uint8_t v_binderInfo_543_; 
lean_dec_ref(v_inst_490_);
v_binderName_540_ = lean_ctor_get(v_e_494_, 0);
lean_inc(v_binderName_540_);
v_binderType_541_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_binderType_541_);
v_body_542_ = lean_ctor_get(v_e_494_, 2);
lean_inc_ref(v_body_542_);
v_binderInfo_543_ = lean_ctor_get_uint8(v_e_494_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_494_, 3);
v_n_509_ = v_binderName_540_;
v_y_510_ = v_binderType_541_;
v_b_511_ = v_body_542_;
v_c_512_ = v_binderInfo_543_;
goto v___jp_508_;
}
case 7:
{
lean_object* v_binderName_544_; lean_object* v_binderType_545_; lean_object* v_body_546_; uint8_t v_binderInfo_547_; 
lean_dec_ref(v_inst_490_);
v_binderName_544_ = lean_ctor_get(v_e_494_, 0);
lean_inc(v_binderName_544_);
v_binderType_545_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_binderType_545_);
v_body_546_ = lean_ctor_get(v_e_494_, 2);
lean_inc_ref(v_body_546_);
v_binderInfo_547_ = lean_ctor_get_uint8(v_e_494_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_494_, 3);
v_n_509_ = v_binderName_544_;
v_y_510_ = v_binderType_545_;
v_b_511_ = v_body_546_;
v_c_512_ = v_binderInfo_547_;
goto v___jp_508_;
}
case 8:
{
lean_object* v_value_548_; lean_object* v___x_549_; 
lean_dec_ref(v_inst_490_);
lean_dec_ref(v_inst_489_);
lean_dec_ref(v_inst_488_);
v_value_548_ = lean_ctor_get(v_e_494_, 2);
lean_inc_ref(v_value_548_);
lean_dec_ref_known(v_e_494_, 4);
v___x_549_ = lean_apply_2(v_k_491_, v_fvars_492_, v_value_548_);
return v___x_549_;
}
case 10:
{
lean_object* v_expr_550_; 
v_expr_550_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_expr_550_);
lean_dec_ref_known(v_e_494_, 2);
v_n_493_ = v___x_521_;
v_e_494_ = v_expr_550_;
goto _start;
}
default: 
{
lean_dec_ref(v_fvars_492_);
lean_dec(v_k_491_);
lean_dec_ref(v_inst_489_);
v_c_496_ = v___x_521_;
v_e_497_ = v_e_494_;
goto v___jp_495_;
}
}
}
}
else
{
switch(lean_ptr_tag(v_e_494_))
{
case 5:
{
lean_object* v_fn_552_; lean_object* v___x_553_; 
lean_dec_ref(v_inst_490_);
lean_dec_ref(v_inst_489_);
lean_dec_ref(v_inst_488_);
v_fn_552_ = lean_ctor_get(v_e_494_, 0);
lean_inc_ref(v_fn_552_);
lean_dec_ref_known(v_e_494_, 2);
v___x_553_ = lean_apply_2(v_k_491_, v_fvars_492_, v_fn_552_);
return v___x_553_;
}
case 6:
{
lean_object* v_binderType_554_; lean_object* v___x_555_; 
lean_dec_ref(v_inst_490_);
lean_dec_ref(v_inst_489_);
lean_dec_ref(v_inst_488_);
v_binderType_554_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_binderType_554_);
lean_dec_ref_known(v_e_494_, 3);
v___x_555_ = lean_apply_2(v_k_491_, v_fvars_492_, v_binderType_554_);
return v___x_555_;
}
case 7:
{
lean_object* v_binderType_556_; lean_object* v___x_557_; 
lean_dec_ref(v_inst_490_);
lean_dec_ref(v_inst_489_);
lean_dec_ref(v_inst_488_);
v_binderType_556_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_binderType_556_);
lean_dec_ref_known(v_e_494_, 3);
v___x_557_ = lean_apply_2(v_k_491_, v_fvars_492_, v_binderType_556_);
return v___x_557_;
}
case 8:
{
lean_object* v_type_558_; lean_object* v___x_559_; 
lean_dec_ref(v_inst_490_);
lean_dec_ref(v_inst_489_);
lean_dec_ref(v_inst_488_);
v_type_558_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_type_558_);
lean_dec_ref_known(v_e_494_, 4);
v___x_559_ = lean_apply_2(v_k_491_, v_fvars_492_, v_type_558_);
return v___x_559_;
}
case 11:
{
lean_object* v_struct_560_; lean_object* v___x_561_; 
lean_dec_ref(v_inst_490_);
lean_dec_ref(v_inst_489_);
lean_dec_ref(v_inst_488_);
v_struct_560_ = lean_ctor_get(v_e_494_, 2);
lean_inc_ref(v_struct_560_);
lean_dec_ref_known(v_e_494_, 3);
v___x_561_ = lean_apply_2(v_k_491_, v_fvars_492_, v_struct_560_);
return v___x_561_;
}
case 10:
{
lean_object* v_expr_562_; 
v_expr_562_ = lean_ctor_get(v_e_494_, 1);
lean_inc_ref(v_expr_562_);
lean_dec_ref_known(v_e_494_, 2);
v_n_493_ = v___x_519_;
v_e_494_ = v_expr_562_;
goto _start;
}
default: 
{
lean_dec_ref(v_fvars_492_);
lean_dec(v_k_491_);
lean_dec_ref(v_inst_489_);
v_c_496_ = v___x_519_;
v_e_497_ = v_e_494_;
goto v___jp_495_;
}
}
}
}
else
{
lean_object* v___x_564_; lean_object* v___x_565_; 
lean_dec_ref(v_e_494_);
lean_dec_ref(v_fvars_492_);
lean_dec(v_k_491_);
lean_dec_ref(v_inst_489_);
v___x_564_ = lean_obj_once(&l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___closed__1, &l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___closed__1_once, _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___closed__1);
v___x_565_ = l_Lean_throwError___redArg(v_inst_488_, v_inst_490_, v___x_564_);
return v___x_565_;
}
v___jp_495_:
{
lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_498_ = lean_obj_once(&l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__1, &l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__1_once, _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__1);
v___x_499_ = l_Nat_reprFast(v_c_496_);
v___x_500_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_500_, 0, v___x_499_);
v___x_501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_501_, 0, v___x_500_);
v___x_502_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_502_, 0, v___x_498_);
lean_ctor_set(v___x_502_, 1, v___x_501_);
v___x_503_ = lean_obj_once(&l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3, &l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3_once, _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3);
v___x_504_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_502_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
v___x_505_ = l_Lean_MessageData_ofExpr(v_e_497_);
v___x_506_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_506_, 0, v___x_504_);
lean_ctor_set(v___x_506_, 1, v___x_505_);
v___x_507_ = l_Lean_throwError___redArg(v_inst_488_, v_inst_490_, v___x_506_);
return v___x_507_;
}
v___jp_508_:
{
lean_object* v___f_513_; lean_object* v___x_514_; uint8_t v___x_515_; lean_object* v___x_516_; 
lean_inc_ref(v_fvars_492_);
v___f_513_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___lam__1), 4, 3);
lean_closure_set(v___f_513_, 0, v_fvars_492_);
lean_closure_set(v___f_513_, 1, v_k_491_);
lean_closure_set(v___f_513_, 2, v_b_511_);
v___x_514_ = lean_expr_instantiate_rev(v_y_510_, v_fvars_492_);
lean_dec_ref(v_fvars_492_);
lean_dec_ref(v_y_510_);
v___x_515_ = 0;
v___x_516_ = l_Lean_Meta_withLocalDecl___redArg(v_inst_489_, v_inst_488_, v_n_509_, v_c_512_, v___x_514_, v___f_513_, v___x_515_);
return v___x_516_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg___boxed(lean_object* v_inst_566_, lean_object* v_inst_567_, lean_object* v_inst_568_, lean_object* v_k_569_, lean_object* v_fvars_570_, lean_object* v_n_571_, lean_object* v_e_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg(v_inst_566_, v_inst_567_, v_inst_568_, v_k_569_, v_fvars_570_, v_n_571_, v_e_572_);
lean_dec(v_n_571_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux(lean_object* v_M_574_, lean_object* v_inst_575_, lean_object* v_inst_576_, lean_object* v_inst_577_, lean_object* v_00_u03b1_578_, lean_object* v_k_579_, lean_object* v_fvars_580_, lean_object* v_n_581_, lean_object* v_e_582_){
_start:
{
lean_object* v___x_583_; 
v___x_583_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg(v_inst_575_, v_inst_576_, v_inst_577_, v_k_579_, v_fvars_580_, v_n_581_, v_e_582_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___boxed(lean_object* v_M_584_, lean_object* v_inst_585_, lean_object* v_inst_586_, lean_object* v_inst_587_, lean_object* v_00_u03b1_588_, lean_object* v_k_589_, lean_object* v_fvars_590_, lean_object* v_n_591_, lean_object* v_e_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux(v_M_584_, v_inst_585_, v_inst_586_, v_inst_587_, v_00_u03b1_588_, v_k_589_, v_fvars_590_, v_n_591_, v_e_592_);
lean_dec(v_n_591_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__1(lean_object* v_fvars_594_, lean_object* v_k_595_, lean_object* v_otherFvars_596_, lean_object* v___y_597_){
_start:
{
lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_598_ = l_Array_append___redArg(v_fvars_594_, v_otherFvars_596_);
v___x_599_ = lean_apply_2(v_k_595_, v___x_598_, v___y_597_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__1___boxed(lean_object* v_fvars_600_, lean_object* v_k_601_, lean_object* v_otherFvars_602_, lean_object* v___y_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__1(v_fvars_600_, v_k_601_, v_otherFvars_602_, v___y_603_);
lean_dec_ref(v_otherFvars_602_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__2(lean_object* v_inst_607_, lean_object* v_inst_608_, lean_object* v_inst_609_, lean_object* v_inst_610_, lean_object* v___f_611_, lean_object* v_tail_612_, lean_object* v_y_613_){
_start:
{
lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_614_ = ((lean_object*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__2___closed__0));
v___x_615_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg(v_inst_607_, v_inst_608_, v_inst_609_, v_inst_610_, v___f_611_, v___x_614_, v_tail_612_, v_y_613_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg(lean_object* v_inst_616_, lean_object* v_inst_617_, lean_object* v_inst_618_, lean_object* v_inst_619_, lean_object* v_k_620_, lean_object* v_fvars_621_, lean_object* v_x_622_, lean_object* v_x_623_){
_start:
{
if (!lean_is_scalar(v_x_622_))
{
lean_object* v_toBind_626_; lean_object* v_head_627_; lean_object* v_tail_628_; lean_object* v___x_629_; uint8_t v___x_630_; 
v_toBind_626_ = lean_ctor_get(v_inst_616_, 1);
v_head_627_ = lean_ctor_get(v_x_622_, 0);
lean_inc(v_head_627_);
v_tail_628_ = lean_ctor_get(v_x_622_, 1);
lean_inc(v_tail_628_);
lean_dec_ref_known(v_x_622_, 2);
v___x_629_ = lean_unsigned_to_nat(3u);
v___x_630_ = lean_nat_dec_eq(v_head_627_, v___x_629_);
if (v___x_630_ == 0)
{
lean_object* v___f_631_; lean_object* v___x_632_; 
lean_inc_ref(v_inst_619_);
lean_inc_ref(v_inst_618_);
lean_inc_ref(v_inst_616_);
v___f_631_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__0), 8, 6);
lean_closure_set(v___f_631_, 0, v_inst_616_);
lean_closure_set(v___f_631_, 1, v_inst_617_);
lean_closure_set(v___f_631_, 2, v_inst_618_);
lean_closure_set(v___f_631_, 3, v_inst_619_);
lean_closure_set(v___f_631_, 4, v_k_620_);
lean_closure_set(v___f_631_, 5, v_tail_628_);
v___x_632_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg(v_inst_616_, v_inst_618_, v_inst_619_, v___f_631_, v_fvars_621_, v_head_627_, v_x_623_);
lean_dec(v_head_627_);
return v___x_632_;
}
else
{
lean_object* v___f_633_; lean_object* v___f_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
lean_inc(v_toBind_626_);
lean_dec(v_head_627_);
lean_inc_ref(v_fvars_621_);
v___f_633_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_633_, 0, v_fvars_621_);
lean_closure_set(v___f_633_, 1, v_k_620_);
lean_inc(v_inst_617_);
v___f_634_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__2), 7, 6);
lean_closure_set(v___f_634_, 0, v_inst_616_);
lean_closure_set(v___f_634_, 1, v_inst_617_);
lean_closure_set(v___f_634_, 2, v_inst_618_);
lean_closure_set(v___f_634_, 3, v_inst_619_);
lean_closure_set(v___f_634_, 4, v___f_633_);
lean_closure_set(v___f_634_, 5, v_tail_628_);
v___x_635_ = lean_expr_instantiate_rev(v_x_623_, v_fvars_621_);
lean_dec_ref(v_fvars_621_);
lean_dec_ref(v_x_623_);
v___x_636_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_636_, 0, v___x_635_);
v___x_637_ = lean_apply_2(v_inst_617_, lean_box(0), v___x_636_);
v___x_638_ = lean_apply_4(v_toBind_626_, lean_box(0), lean_box(0), v___x_637_, v___f_634_);
return v___x_638_;
}
}
else
{
lean_object* v___x_624_; lean_object* v___x_625_; 
lean_dec_ref(v_inst_619_);
lean_dec_ref(v_inst_618_);
lean_dec(v_inst_617_);
lean_dec_ref(v_inst_616_);
v___x_624_ = lean_expr_instantiate_rev(v_x_623_, v_fvars_621_);
lean_dec_ref(v_x_623_);
v___x_625_ = lean_apply_2(v_k_620_, v_fvars_621_, v___x_624_);
return v___x_625_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__0(lean_object* v_inst_639_, lean_object* v_inst_640_, lean_object* v_inst_641_, lean_object* v_inst_642_, lean_object* v_k_643_, lean_object* v_tail_644_, lean_object* v_fvars_645_, lean_object* v___y_646_){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg(v_inst_639_, v_inst_640_, v_inst_641_, v_inst_642_, v_k_643_, v_fvars_645_, v_tail_644_, v___y_646_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux(lean_object* v_M_648_, lean_object* v_inst_649_, lean_object* v_inst_650_, lean_object* v_inst_651_, lean_object* v_inst_652_, lean_object* v_00_u03b1_653_, lean_object* v_k_654_, lean_object* v_fvars_655_, lean_object* v_x_656_, lean_object* v_x_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg(v_inst_649_, v_inst_650_, v_inst_651_, v_inst_652_, v_k_654_, v_fvars_655_, v_x_656_, v_x_657_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_viewSubexpr___redArg(lean_object* v_inst_659_, lean_object* v_inst_660_, lean_object* v_inst_661_, lean_object* v_inst_662_, lean_object* v_visit_663_, lean_object* v_p_664_, lean_object* v_root_665_){
_start:
{
lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_666_ = ((lean_object*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__2___closed__0));
v___x_667_ = l_Lean_SubExpr_Pos_toArray(v_p_664_);
v___x_668_ = lean_array_to_list(v___x_667_);
v___x_669_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg(v_inst_659_, v_inst_660_, v_inst_661_, v_inst_662_, v_visit_663_, v___x_666_, v___x_668_, v_root_665_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_viewSubexpr___redArg___boxed(lean_object* v_inst_670_, lean_object* v_inst_671_, lean_object* v_inst_672_, lean_object* v_inst_673_, lean_object* v_visit_674_, lean_object* v_p_675_, lean_object* v_root_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l_Lean_Meta_viewSubexpr___redArg(v_inst_670_, v_inst_671_, v_inst_672_, v_inst_673_, v_visit_674_, v_p_675_, v_root_676_);
lean_dec(v_p_675_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_viewSubexpr(lean_object* v_M_678_, lean_object* v_inst_679_, lean_object* v_inst_680_, lean_object* v_inst_681_, lean_object* v_inst_682_, lean_object* v_00_u03b1_683_, lean_object* v_visit_684_, lean_object* v_p_685_, lean_object* v_root_686_){
_start:
{
lean_object* v___x_687_; 
v___x_687_ = l_Lean_Meta_viewSubexpr___redArg(v_inst_679_, v_inst_680_, v_inst_681_, v_inst_682_, v_visit_684_, v_p_685_, v_root_686_);
return v___x_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_viewSubexpr___boxed(lean_object* v_M_688_, lean_object* v_inst_689_, lean_object* v_inst_690_, lean_object* v_inst_691_, lean_object* v_inst_692_, lean_object* v_00_u03b1_693_, lean_object* v_visit_694_, lean_object* v_p_695_, lean_object* v_root_696_){
_start:
{
lean_object* v_res_697_; 
v_res_697_ = l_Lean_Meta_viewSubexpr(v_M_688_, v_inst_689_, v_inst_690_, v_inst_691_, v_inst_692_, v_00_u03b1_693_, v_visit_694_, v_p_695_, v_root_696_);
lean_dec(v_p_695_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__1(lean_object* v_fvars_698_, lean_object* v_k_699_, lean_object* v_otherFvars_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_){
_start:
{
lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_704_ = l_Array_append___redArg(v_fvars_698_, v_otherFvars_700_);
v___x_705_ = lean_apply_4(v_k_699_, v___x_704_, v___y_701_, v___y_702_, v___y_703_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__1___boxed(lean_object* v_fvars_706_, lean_object* v_k_707_, lean_object* v_otherFvars_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_){
_start:
{
lean_object* v_res_712_; 
v_res_712_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__1(v_fvars_706_, v_k_707_, v_otherFvars_708_, v___y_709_, v___y_710_, v___y_711_);
lean_dec_ref(v_otherFvars_708_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__0___boxed(lean_object* v_inst_713_, lean_object* v_inst_714_, lean_object* v_inst_715_, lean_object* v_inst_716_, lean_object* v_k_717_, lean_object* v_tail_718_, lean_object* v_fvars_719_, lean_object* v_head_720_, lean_object* v_current_721_, lean_object* v_acc_722_){
_start:
{
lean_object* v_res_723_; 
v_res_723_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__0(v_inst_713_, v_inst_714_, v_inst_715_, v_inst_716_, v_k_717_, v_tail_718_, v_fvars_719_, v_head_720_, v_current_721_, v_acc_722_);
lean_dec(v_head_720_);
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__2(lean_object* v_inst_724_, lean_object* v_inst_725_, lean_object* v_inst_726_, lean_object* v_inst_727_, lean_object* v___f_728_, lean_object* v_tail_729_, lean_object* v_y_730_, lean_object* v_acc_731_){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = ((lean_object*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__2___closed__0));
v___x_733_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg(v_inst_724_, v_inst_725_, v_inst_726_, v_inst_727_, v___f_728_, v_acc_731_, v_tail_729_, v___x_732_, v_y_730_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__3(lean_object* v_inst_734_, lean_object* v_inst_735_, lean_object* v_inst_736_, lean_object* v_inst_737_, lean_object* v___f_738_, lean_object* v_tail_739_, lean_object* v_k_740_, lean_object* v_fvars_741_, lean_object* v_current_742_, lean_object* v___x_743_, lean_object* v_acc_744_, lean_object* v_toBind_745_, lean_object* v_y_746_){
_start:
{
lean_object* v___f_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v___f_747_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__2), 8, 7);
lean_closure_set(v___f_747_, 0, v_inst_734_);
lean_closure_set(v___f_747_, 1, v_inst_735_);
lean_closure_set(v___f_747_, 2, v_inst_736_);
lean_closure_set(v___f_747_, 3, v_inst_737_);
lean_closure_set(v___f_747_, 4, v___f_738_);
lean_closure_set(v___f_747_, 5, v_tail_739_);
lean_closure_set(v___f_747_, 6, v_y_746_);
v___x_748_ = lean_apply_4(v_k_740_, v_fvars_741_, v_current_742_, v___x_743_, v_acc_744_);
v___x_749_ = lean_apply_4(v_toBind_745_, lean_box(0), lean_box(0), v___x_748_, v___f_747_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg(lean_object* v_inst_750_, lean_object* v_inst_751_, lean_object* v_inst_752_, lean_object* v_inst_753_, lean_object* v_k_754_, lean_object* v_acc_755_, lean_object* v_address_756_, lean_object* v_fvars_757_, lean_object* v_current_758_){
_start:
{
if (!lean_is_scalar(v_address_756_))
{
lean_object* v_toBind_762_; lean_object* v_head_763_; lean_object* v_tail_764_; lean_object* v___x_765_; uint8_t v___x_766_; 
v_toBind_762_ = lean_ctor_get(v_inst_750_, 1);
lean_inc(v_toBind_762_);
v_head_763_ = lean_ctor_get(v_address_756_, 0);
lean_inc(v_head_763_);
v_tail_764_ = lean_ctor_get(v_address_756_, 1);
lean_inc(v_tail_764_);
lean_dec_ref_known(v_address_756_, 2);
v___x_765_ = lean_unsigned_to_nat(3u);
v___x_766_ = lean_nat_dec_eq(v_head_763_, v___x_765_);
if (v___x_766_ == 0)
{
lean_object* v___f_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
lean_inc_ref(v_current_758_);
lean_inc(v_head_763_);
lean_inc_ref(v_fvars_757_);
lean_inc(v_k_754_);
v___f_767_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__0___boxed), 10, 9);
lean_closure_set(v___f_767_, 0, v_inst_750_);
lean_closure_set(v___f_767_, 1, v_inst_751_);
lean_closure_set(v___f_767_, 2, v_inst_752_);
lean_closure_set(v___f_767_, 3, v_inst_753_);
lean_closure_set(v___f_767_, 4, v_k_754_);
lean_closure_set(v___f_767_, 5, v_tail_764_);
lean_closure_set(v___f_767_, 6, v_fvars_757_);
lean_closure_set(v___f_767_, 7, v_head_763_);
lean_closure_set(v___f_767_, 8, v_current_758_);
v___x_768_ = lean_expr_instantiate_rev(v_current_758_, v_fvars_757_);
lean_dec_ref(v_current_758_);
v___x_769_ = lean_apply_4(v_k_754_, v_fvars_757_, v___x_768_, v_head_763_, v_acc_755_);
v___x_770_ = lean_apply_4(v_toBind_762_, lean_box(0), lean_box(0), v___x_769_, v___f_767_);
return v___x_770_;
}
else
{
lean_object* v___f_771_; lean_object* v_current_772_; lean_object* v___f_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; 
lean_dec(v_head_763_);
lean_inc(v_k_754_);
lean_inc_ref(v_fvars_757_);
v___f_771_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__1___boxed), 6, 2);
lean_closure_set(v___f_771_, 0, v_fvars_757_);
lean_closure_set(v___f_771_, 1, v_k_754_);
v_current_772_ = lean_expr_instantiate_rev(v_current_758_, v_fvars_757_);
lean_dec_ref(v_current_758_);
lean_inc(v_toBind_762_);
lean_inc_ref(v_current_772_);
lean_inc(v_inst_751_);
v___f_773_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__3), 13, 12);
lean_closure_set(v___f_773_, 0, v_inst_750_);
lean_closure_set(v___f_773_, 1, v_inst_751_);
lean_closure_set(v___f_773_, 2, v_inst_752_);
lean_closure_set(v___f_773_, 3, v_inst_753_);
lean_closure_set(v___f_773_, 4, v___f_771_);
lean_closure_set(v___f_773_, 5, v_tail_764_);
lean_closure_set(v___f_773_, 6, v_k_754_);
lean_closure_set(v___f_773_, 7, v_fvars_757_);
lean_closure_set(v___f_773_, 8, v_current_772_);
lean_closure_set(v___f_773_, 9, v___x_765_);
lean_closure_set(v___f_773_, 10, v_acc_755_);
lean_closure_set(v___f_773_, 11, v_toBind_762_);
v___x_774_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_774_, 0, v_current_772_);
v___x_775_ = lean_apply_2(v_inst_751_, lean_box(0), v___x_774_);
v___x_776_ = lean_apply_4(v_toBind_762_, lean_box(0), lean_box(0), v___x_775_, v___f_773_);
return v___x_776_;
}
}
else
{
lean_object* v_toApplicative_759_; lean_object* v_toPure_760_; lean_object* v___x_761_; 
v_toApplicative_759_ = lean_ctor_get(v_inst_750_, 0);
lean_inc_ref(v_toApplicative_759_);
lean_dec_ref(v_current_758_);
lean_dec_ref(v_fvars_757_);
lean_dec(v_k_754_);
lean_dec_ref(v_inst_753_);
lean_dec_ref(v_inst_752_);
lean_dec(v_inst_751_);
lean_dec_ref(v_inst_750_);
v_toPure_760_ = lean_ctor_get(v_toApplicative_759_, 1);
lean_inc(v_toPure_760_);
lean_dec_ref(v_toApplicative_759_);
v___x_761_ = lean_apply_2(v_toPure_760_, lean_box(0), v_acc_755_);
return v___x_761_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg___lam__0(lean_object* v_inst_777_, lean_object* v_inst_778_, lean_object* v_inst_779_, lean_object* v_inst_780_, lean_object* v_k_781_, lean_object* v_tail_782_, lean_object* v_fvars_783_, lean_object* v_head_784_, lean_object* v_current_785_, lean_object* v_acc_786_){
_start:
{
lean_object* v___x_787_; lean_object* v___x_788_; 
lean_inc_ref(v_inst_780_);
lean_inc_ref(v_inst_779_);
lean_inc_ref(v_inst_777_);
v___x_787_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg), 9, 7);
lean_closure_set(v___x_787_, 0, v_inst_777_);
lean_closure_set(v___x_787_, 1, v_inst_778_);
lean_closure_set(v___x_787_, 2, v_inst_779_);
lean_closure_set(v___x_787_, 3, v_inst_780_);
lean_closure_set(v___x_787_, 4, v_k_781_);
lean_closure_set(v___x_787_, 5, v_acc_786_);
lean_closure_set(v___x_787_, 6, v_tail_782_);
v___x_788_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewCoordAux___redArg(v_inst_777_, v_inst_779_, v_inst_780_, v___x_787_, v_fvars_783_, v_head_784_, v_current_785_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux(lean_object* v_M_789_, lean_object* v_inst_790_, lean_object* v_inst_791_, lean_object* v_inst_792_, lean_object* v_inst_793_, lean_object* v_00_u03b1_794_, lean_object* v_k_795_, lean_object* v_acc_796_, lean_object* v_address_797_, lean_object* v_fvars_798_, lean_object* v_current_799_){
_start:
{
lean_object* v___x_800_; 
v___x_800_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg(v_inst_790_, v_inst_791_, v_inst_792_, v_inst_793_, v_k_795_, v_acc_796_, v_address_797_, v_fvars_798_, v_current_799_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_foldAncestors___redArg(lean_object* v_inst_801_, lean_object* v_inst_802_, lean_object* v_inst_803_, lean_object* v_inst_804_, lean_object* v_k_805_, lean_object* v_init_806_, lean_object* v_p_807_, lean_object* v_e_808_){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_809_ = l_Lean_SubExpr_Pos_toArray(v_p_807_);
v___x_810_ = lean_array_to_list(v___x_809_);
v___x_811_ = ((lean_object*)(l___private_Lean_Meta_ExprLens_0__Lean_Meta_viewAux___redArg___lam__2___closed__0));
v___x_812_ = l___private_Lean_Meta_ExprLens_0__Lean_Meta_foldAncestorsAux___redArg(v_inst_801_, v_inst_802_, v_inst_803_, v_inst_804_, v_k_805_, v_init_806_, v___x_810_, v___x_811_, v_e_808_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_foldAncestors___redArg___boxed(lean_object* v_inst_813_, lean_object* v_inst_814_, lean_object* v_inst_815_, lean_object* v_inst_816_, lean_object* v_k_817_, lean_object* v_init_818_, lean_object* v_p_819_, lean_object* v_e_820_){
_start:
{
lean_object* v_res_821_; 
v_res_821_ = l_Lean_Meta_foldAncestors___redArg(v_inst_813_, v_inst_814_, v_inst_815_, v_inst_816_, v_k_817_, v_init_818_, v_p_819_, v_e_820_);
lean_dec(v_p_819_);
return v_res_821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_foldAncestors(lean_object* v_M_822_, lean_object* v_inst_823_, lean_object* v_inst_824_, lean_object* v_inst_825_, lean_object* v_inst_826_, lean_object* v_00_u03b1_827_, lean_object* v_k_828_, lean_object* v_init_829_, lean_object* v_p_830_, lean_object* v_e_831_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l_Lean_Meta_foldAncestors___redArg(v_inst_823_, v_inst_824_, v_inst_825_, v_inst_826_, v_k_828_, v_init_829_, v_p_830_, v_e_831_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_foldAncestors___boxed(lean_object* v_M_833_, lean_object* v_inst_834_, lean_object* v_inst_835_, lean_object* v_inst_836_, lean_object* v_inst_837_, lean_object* v_00_u03b1_838_, lean_object* v_k_839_, lean_object* v_init_840_, lean_object* v_p_841_, lean_object* v_e_842_){
_start:
{
lean_object* v_res_843_; 
v_res_843_ = l_Lean_Meta_foldAncestors(v_M_833_, v_inst_834_, v_inst_835_, v_inst_836_, v_inst_837_, v_00_u03b1_838_, v_k_839_, v_init_840_, v_p_841_, v_e_842_);
lean_dec(v_p_841_);
return v_res_843_;
}
}
static lean_object* _init_l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__1(void){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_845_ = ((lean_object*)(l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__0));
v___x_846_ = l_Lean_stringToMessageData(v___x_845_);
return v___x_846_;
}
}
static lean_object* _init_l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__3(void){
_start:
{
lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_848_ = ((lean_object*)(l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__2));
v___x_849_ = l_Lean_stringToMessageData(v___x_848_);
return v___x_849_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg(lean_object* v_inst_850_, lean_object* v_inst_851_, lean_object* v_e_852_, lean_object* v_n_853_){
_start:
{
lean_object* v_e_855_; lean_object* v_c_856_; lean_object* v_toApplicative_867_; lean_object* v_toPure_868_; lean_object* v___x_869_; uint8_t v___x_870_; 
v_toApplicative_867_ = lean_ctor_get(v_inst_850_, 0);
v_toPure_868_ = lean_ctor_get(v_toApplicative_867_, 1);
v___x_869_ = lean_unsigned_to_nat(3u);
v___x_870_ = lean_nat_dec_eq(v_n_853_, v___x_869_);
if (v___x_870_ == 0)
{
lean_object* v___x_871_; uint8_t v___x_872_; 
v___x_871_ = lean_unsigned_to_nat(0u);
v___x_872_ = lean_nat_dec_eq(v_n_853_, v___x_871_);
if (v___x_872_ == 0)
{
lean_object* v___x_873_; uint8_t v___x_874_; 
v___x_873_ = lean_unsigned_to_nat(1u);
v___x_874_ = lean_nat_dec_eq(v_n_853_, v___x_873_);
if (v___x_874_ == 0)
{
lean_object* v___x_875_; uint8_t v___x_876_; 
v___x_875_ = lean_unsigned_to_nat(2u);
v___x_876_ = lean_nat_dec_eq(v_n_853_, v___x_875_);
if (v___x_876_ == 0)
{
if (lean_ptr_tag(v_e_852_) == 10)
{
lean_object* v_expr_877_; 
v_expr_877_ = lean_ctor_get(v_e_852_, 1);
lean_inc_ref(v_expr_877_);
lean_dec_ref_known(v_e_852_, 2);
v_e_852_ = v_expr_877_;
goto _start;
}
else
{
v_e_855_ = v_e_852_;
v_c_856_ = v_n_853_;
goto v___jp_854_;
}
}
else
{
switch(lean_ptr_tag(v_e_852_))
{
case 8:
{
lean_object* v_body_879_; lean_object* v___x_880_; 
lean_inc(v_toPure_868_);
lean_dec_ref(v_inst_851_);
lean_dec_ref(v_inst_850_);
v_body_879_ = lean_ctor_get(v_e_852_, 3);
lean_inc_ref(v_body_879_);
lean_dec_ref_known(v_e_852_, 4);
v___x_880_ = lean_apply_2(v_toPure_868_, lean_box(0), v_body_879_);
return v___x_880_;
}
case 10:
{
lean_object* v_expr_881_; 
v_expr_881_ = lean_ctor_get(v_e_852_, 1);
lean_inc_ref(v_expr_881_);
lean_dec_ref_known(v_e_852_, 2);
v_e_852_ = v_expr_881_;
v_n_853_ = v___x_875_;
goto _start;
}
default: 
{
v_e_855_ = v_e_852_;
v_c_856_ = v___x_875_;
goto v___jp_854_;
}
}
}
}
else
{
switch(lean_ptr_tag(v_e_852_))
{
case 5:
{
lean_object* v_arg_883_; lean_object* v___x_884_; 
lean_inc(v_toPure_868_);
lean_dec_ref(v_inst_851_);
lean_dec_ref(v_inst_850_);
v_arg_883_ = lean_ctor_get(v_e_852_, 1);
lean_inc_ref(v_arg_883_);
lean_dec_ref_known(v_e_852_, 2);
v___x_884_ = lean_apply_2(v_toPure_868_, lean_box(0), v_arg_883_);
return v___x_884_;
}
case 6:
{
lean_object* v_body_885_; lean_object* v___x_886_; 
lean_inc(v_toPure_868_);
lean_dec_ref(v_inst_851_);
lean_dec_ref(v_inst_850_);
v_body_885_ = lean_ctor_get(v_e_852_, 2);
lean_inc_ref(v_body_885_);
lean_dec_ref_known(v_e_852_, 3);
v___x_886_ = lean_apply_2(v_toPure_868_, lean_box(0), v_body_885_);
return v___x_886_;
}
case 7:
{
lean_object* v_body_887_; lean_object* v___x_888_; 
lean_inc(v_toPure_868_);
lean_dec_ref(v_inst_851_);
lean_dec_ref(v_inst_850_);
v_body_887_ = lean_ctor_get(v_e_852_, 2);
lean_inc_ref(v_body_887_);
lean_dec_ref_known(v_e_852_, 3);
v___x_888_ = lean_apply_2(v_toPure_868_, lean_box(0), v_body_887_);
return v___x_888_;
}
case 8:
{
lean_object* v_value_889_; lean_object* v___x_890_; 
lean_inc(v_toPure_868_);
lean_dec_ref(v_inst_851_);
lean_dec_ref(v_inst_850_);
v_value_889_ = lean_ctor_get(v_e_852_, 2);
lean_inc_ref(v_value_889_);
lean_dec_ref_known(v_e_852_, 4);
v___x_890_ = lean_apply_2(v_toPure_868_, lean_box(0), v_value_889_);
return v___x_890_;
}
case 10:
{
lean_object* v_expr_891_; 
v_expr_891_ = lean_ctor_get(v_e_852_, 1);
lean_inc_ref(v_expr_891_);
lean_dec_ref_known(v_e_852_, 2);
v_e_852_ = v_expr_891_;
v_n_853_ = v___x_873_;
goto _start;
}
default: 
{
v_e_855_ = v_e_852_;
v_c_856_ = v___x_873_;
goto v___jp_854_;
}
}
}
}
else
{
switch(lean_ptr_tag(v_e_852_))
{
case 5:
{
lean_object* v_fn_893_; lean_object* v___x_894_; 
lean_inc(v_toPure_868_);
lean_dec_ref(v_inst_851_);
lean_dec_ref(v_inst_850_);
v_fn_893_ = lean_ctor_get(v_e_852_, 0);
lean_inc_ref(v_fn_893_);
lean_dec_ref_known(v_e_852_, 2);
v___x_894_ = lean_apply_2(v_toPure_868_, lean_box(0), v_fn_893_);
return v___x_894_;
}
case 6:
{
lean_object* v_binderType_895_; lean_object* v___x_896_; 
lean_inc(v_toPure_868_);
lean_dec_ref(v_inst_851_);
lean_dec_ref(v_inst_850_);
v_binderType_895_ = lean_ctor_get(v_e_852_, 1);
lean_inc_ref(v_binderType_895_);
lean_dec_ref_known(v_e_852_, 3);
v___x_896_ = lean_apply_2(v_toPure_868_, lean_box(0), v_binderType_895_);
return v___x_896_;
}
case 7:
{
lean_object* v_binderType_897_; lean_object* v___x_898_; 
lean_inc(v_toPure_868_);
lean_dec_ref(v_inst_851_);
lean_dec_ref(v_inst_850_);
v_binderType_897_ = lean_ctor_get(v_e_852_, 1);
lean_inc_ref(v_binderType_897_);
lean_dec_ref_known(v_e_852_, 3);
v___x_898_ = lean_apply_2(v_toPure_868_, lean_box(0), v_binderType_897_);
return v___x_898_;
}
case 8:
{
lean_object* v_type_899_; lean_object* v___x_900_; 
lean_inc(v_toPure_868_);
lean_dec_ref(v_inst_851_);
lean_dec_ref(v_inst_850_);
v_type_899_ = lean_ctor_get(v_e_852_, 1);
lean_inc_ref(v_type_899_);
lean_dec_ref_known(v_e_852_, 4);
v___x_900_ = lean_apply_2(v_toPure_868_, lean_box(0), v_type_899_);
return v___x_900_;
}
case 11:
{
lean_object* v_struct_901_; lean_object* v___x_902_; 
lean_inc(v_toPure_868_);
lean_dec_ref(v_inst_851_);
lean_dec_ref(v_inst_850_);
v_struct_901_ = lean_ctor_get(v_e_852_, 2);
lean_inc_ref(v_struct_901_);
lean_dec_ref_known(v_e_852_, 3);
v___x_902_ = lean_apply_2(v_toPure_868_, lean_box(0), v_struct_901_);
return v___x_902_;
}
case 10:
{
lean_object* v_expr_903_; 
v_expr_903_ = lean_ctor_get(v_e_852_, 1);
lean_inc_ref(v_expr_903_);
lean_dec_ref_known(v_e_852_, 2);
v_e_852_ = v_expr_903_;
v_n_853_ = v___x_871_;
goto _start;
}
default: 
{
v_e_855_ = v_e_852_;
v_c_856_ = v___x_871_;
goto v___jp_854_;
}
}
}
}
else
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_905_ = lean_obj_once(&l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__3, &l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__3_once, _init_l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__3);
v___x_906_ = l_Lean_MessageData_ofExpr(v_e_852_);
v___x_907_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_905_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
v___x_908_ = l_Lean_throwError___redArg(v_inst_850_, v_inst_851_, v___x_907_);
return v___x_908_;
}
v___jp_854_:
{
lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v___x_857_ = lean_obj_once(&l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__1, &l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__1_once, _init_l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___closed__1);
v___x_858_ = l_Nat_reprFast(v_c_856_);
v___x_859_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_859_, 0, v___x_858_);
v___x_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_860_, 0, v___x_859_);
v___x_861_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_861_, 0, v___x_857_);
lean_ctor_set(v___x_861_, 1, v___x_860_);
v___x_862_ = lean_obj_once(&l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3, &l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3_once, _init_l___private_Lean_Meta_ExprLens_0__Lean_Meta_lensCoord___redArg___closed__3);
v___x_863_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_863_, 0, v___x_861_);
lean_ctor_set(v___x_863_, 1, v___x_862_);
v___x_864_ = l_Lean_MessageData_ofExpr(v_e_855_);
v___x_865_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_865_, 0, v___x_863_);
lean_ctor_set(v___x_865_, 1, v___x_864_);
v___x_866_ = l_Lean_throwError___redArg(v_inst_850_, v_inst_851_, v___x_865_);
return v___x_866_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg___boxed(lean_object* v_inst_909_, lean_object* v_inst_910_, lean_object* v_e_911_, lean_object* v_n_912_){
_start:
{
lean_object* v_res_913_; 
v_res_913_ = l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg(v_inst_909_, v_inst_910_, v_e_911_, v_n_912_);
lean_dec(v_n_912_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw(lean_object* v_M_914_, lean_object* v_inst_915_, lean_object* v_inst_916_, lean_object* v_e_917_, lean_object* v_n_918_){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg(v_inst_915_, v_inst_916_, v_e_917_, v_n_918_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___boxed(lean_object* v_M_920_, lean_object* v_inst_921_, lean_object* v_inst_922_, lean_object* v_e_923_, lean_object* v_n_924_){
_start:
{
lean_object* v_res_925_; 
v_res_925_ = l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw(v_M_920_, v_inst_921_, v_inst_922_, v_e_923_, v_n_924_);
lean_dec(v_n_924_);
return v_res_925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_viewSubexpr___redArg(lean_object* v_inst_926_, lean_object* v_inst_927_, lean_object* v_p_928_, lean_object* v_root_929_){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; 
lean_inc_ref(v_inst_926_);
v___x_930_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___boxed), 5, 3);
lean_closure_set(v___x_930_, 0, lean_box(0));
lean_closure_set(v___x_930_, 1, v_inst_926_);
lean_closure_set(v___x_930_, 2, v_inst_927_);
v___x_931_ = l_Lean_SubExpr_Pos_foldlM___redArg(v_inst_926_, v___x_930_, v_root_929_, v_p_928_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_viewSubexpr(lean_object* v_M_932_, lean_object* v_inst_933_, lean_object* v_inst_934_, lean_object* v_p_935_, lean_object* v_root_936_){
_start:
{
lean_object* v___x_937_; 
v___x_937_ = l_Lean_Core_viewSubexpr___redArg(v_inst_933_, v_inst_934_, v_p_935_, v_root_936_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewBindersCoord(lean_object* v_x_938_, lean_object* v_x_939_){
_start:
{
lean_object* v_n_941_; lean_object* v_y_942_; lean_object* v___x_945_; uint8_t v___x_946_; 
v___x_945_ = lean_unsigned_to_nat(1u);
v___x_946_ = lean_nat_dec_eq(v_x_938_, v___x_945_);
if (v___x_946_ == 0)
{
lean_object* v___x_947_; uint8_t v___x_948_; 
v___x_947_ = lean_unsigned_to_nat(2u);
v___x_948_ = lean_nat_dec_eq(v_x_938_, v___x_947_);
if (v___x_948_ == 0)
{
lean_object* v___x_949_; 
lean_dec_ref(v_x_939_);
v___x_949_ = lean_box(0);
return v___x_949_;
}
else
{
if (lean_ptr_tag(v_x_939_) == 8)
{
lean_object* v_declName_950_; lean_object* v_type_951_; lean_object* v___x_952_; lean_object* v___x_953_; 
v_declName_950_ = lean_ctor_get(v_x_939_, 0);
lean_inc(v_declName_950_);
v_type_951_ = lean_ctor_get(v_x_939_, 1);
lean_inc_ref(v_type_951_);
lean_dec_ref_known(v_x_939_, 4);
v___x_952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_952_, 0, v_declName_950_);
lean_ctor_set(v___x_952_, 1, v_type_951_);
v___x_953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_953_, 0, v___x_952_);
return v___x_953_;
}
else
{
lean_object* v___x_954_; 
lean_dec_ref(v_x_939_);
v___x_954_ = lean_box(0);
return v___x_954_;
}
}
}
else
{
switch(lean_ptr_tag(v_x_939_))
{
case 6:
{
lean_object* v_binderName_955_; lean_object* v_binderType_956_; 
v_binderName_955_ = lean_ctor_get(v_x_939_, 0);
lean_inc(v_binderName_955_);
v_binderType_956_ = lean_ctor_get(v_x_939_, 1);
lean_inc_ref(v_binderType_956_);
lean_dec_ref_known(v_x_939_, 3);
v_n_941_ = v_binderName_955_;
v_y_942_ = v_binderType_956_;
goto v___jp_940_;
}
case 7:
{
lean_object* v_binderName_957_; lean_object* v_binderType_958_; 
v_binderName_957_ = lean_ctor_get(v_x_939_, 0);
lean_inc(v_binderName_957_);
v_binderType_958_ = lean_ctor_get(v_x_939_, 1);
lean_inc_ref(v_binderType_958_);
lean_dec_ref_known(v_x_939_, 3);
v_n_941_ = v_binderName_957_;
v_y_942_ = v_binderType_958_;
goto v___jp_940_;
}
default: 
{
lean_object* v___x_959_; 
lean_dec_ref(v_x_939_);
v___x_959_ = lean_box(0);
return v___x_959_;
}
}
}
v___jp_940_:
{
lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_943_, 0, v_n_941_);
lean_ctor_set(v___x_943_, 1, v_y_942_);
v___x_944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_944_, 0, v___x_943_);
return v___x_944_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ExprLens_0__Lean_Core_viewBindersCoord___boxed(lean_object* v_x_960_, lean_object* v_x_961_){
_start:
{
lean_object* v_res_962_; 
v_res_962_ = l___private_Lean_Meta_ExprLens_0__Lean_Core_viewBindersCoord(v_x_960_, v_x_961_);
lean_dec(v_x_960_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders___redArg___lam__0(lean_object* v_toPure_963_, lean_object* v_c_964_, lean_object* v_snd_965_, lean_object* v_fst_966_, lean_object* v_e_u2082_967_){
_start:
{
lean_object* v___y_969_; lean_object* v___x_972_; 
v___x_972_ = l___private_Lean_Meta_ExprLens_0__Lean_Core_viewBindersCoord(v_c_964_, v_snd_965_);
if (!lean_is_scalar(v___x_972_))
{
lean_object* v_val_973_; lean_object* v___x_974_; 
v_val_973_ = lean_ctor_get(v___x_972_, 0);
lean_inc(v_val_973_);
lean_dec_ref_known(v___x_972_, 1);
v___x_974_ = lean_array_push(v_fst_966_, v_val_973_);
v___y_969_ = v___x_974_;
goto v___jp_968_;
}
else
{
v___y_969_ = v_fst_966_;
goto v___jp_968_;
}
v___jp_968_:
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_970_, 0, v___y_969_);
lean_ctor_set(v___x_970_, 1, v_e_u2082_967_);
v___x_971_ = lean_apply_2(v_toPure_963_, lean_box(0), v___x_970_);
return v___x_971_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders___redArg___lam__0___boxed(lean_object* v_toPure_975_, lean_object* v_c_976_, lean_object* v_snd_977_, lean_object* v_fst_978_, lean_object* v_e_u2082_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_Lean_Core_viewBinders___redArg___lam__0(v_toPure_975_, v_c_976_, v_snd_977_, v_fst_978_, v_e_u2082_979_);
lean_dec(v_c_976_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders___redArg___lam__1(lean_object* v_toPure_981_, lean_object* v_inst_982_, lean_object* v_inst_983_, lean_object* v_toBind_984_, lean_object* v_x_985_, lean_object* v_c_986_){
_start:
{
lean_object* v_fst_987_; lean_object* v_snd_988_; lean_object* v___f_989_; lean_object* v___x_990_; lean_object* v___x_991_; 
v_fst_987_ = lean_ctor_get(v_x_985_, 0);
lean_inc(v_fst_987_);
v_snd_988_ = lean_ctor_get(v_x_985_, 1);
lean_inc_n(v_snd_988_, 2);
lean_dec_ref(v_x_985_);
lean_inc(v_c_986_);
v___f_989_ = lean_alloc_closure((void*)(l_Lean_Core_viewBinders___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_989_, 0, v_toPure_981_);
lean_closure_set(v___f_989_, 1, v_c_986_);
lean_closure_set(v___f_989_, 2, v_snd_988_);
lean_closure_set(v___f_989_, 3, v_fst_987_);
v___x_990_ = l___private_Lean_Meta_ExprLens_0__Lean_Core_viewCoordRaw___redArg(v_inst_982_, v_inst_983_, v_snd_988_, v_c_986_);
lean_dec(v_c_986_);
v___x_991_ = lean_apply_4(v_toBind_984_, lean_box(0), lean_box(0), v___x_990_, v___f_989_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders___redArg___lam__2(lean_object* v_toPure_992_, lean_object* v_____x_993_){
_start:
{
lean_object* v_fst_994_; lean_object* v___x_995_; 
v_fst_994_ = lean_ctor_get(v_____x_993_, 0);
lean_inc(v_fst_994_);
lean_dec_ref(v_____x_993_);
v___x_995_ = lean_apply_2(v_toPure_992_, lean_box(0), v_fst_994_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders___redArg(lean_object* v_inst_998_, lean_object* v_inst_999_, lean_object* v_p_1000_, lean_object* v_root_1001_){
_start:
{
lean_object* v_toApplicative_1002_; lean_object* v_toBind_1003_; lean_object* v_toPure_1004_; lean_object* v___f_1005_; lean_object* v___f_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v_toApplicative_1002_ = lean_ctor_get(v_inst_998_, 0);
v_toBind_1003_ = lean_ctor_get(v_inst_998_, 1);
lean_inc_n(v_toBind_1003_, 2);
v_toPure_1004_ = lean_ctor_get(v_toApplicative_1002_, 1);
lean_inc_ref(v_inst_998_);
lean_inc_n(v_toPure_1004_, 2);
v___f_1005_ = lean_alloc_closure((void*)(l_Lean_Core_viewBinders___redArg___lam__1), 6, 4);
lean_closure_set(v___f_1005_, 0, v_toPure_1004_);
lean_closure_set(v___f_1005_, 1, v_inst_998_);
lean_closure_set(v___f_1005_, 2, v_inst_999_);
lean_closure_set(v___f_1005_, 3, v_toBind_1003_);
v___f_1006_ = lean_alloc_closure((void*)(l_Lean_Core_viewBinders___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1006_, 0, v_toPure_1004_);
v___x_1007_ = ((lean_object*)(l_Lean_Core_viewBinders___redArg___closed__0));
v___x_1008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1007_);
lean_ctor_set(v___x_1008_, 1, v_root_1001_);
v___x_1009_ = l_Lean_SubExpr_Pos_foldlM___redArg(v_inst_998_, v___f_1005_, v___x_1008_, v_p_1000_);
v___x_1010_ = lean_apply_4(v_toBind_1003_, lean_box(0), lean_box(0), v___x_1009_, v___f_1006_);
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_viewBinders(lean_object* v_M_1011_, lean_object* v_inst_1012_, lean_object* v_inst_1013_, lean_object* v_p_1014_, lean_object* v_root_1015_){
_start:
{
lean_object* v___x_1016_; 
v___x_1016_ = l_Lean_Core_viewBinders___redArg(v_inst_1012_, v_inst_1013_, v_p_1014_, v_root_1015_);
return v___x_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_numBinders___redArg(lean_object* v_inst_1018_, lean_object* v_inst_1019_, lean_object* v_p_1020_, lean_object* v_e_1021_){
_start:
{
lean_object* v_toApplicative_1022_; lean_object* v_toFunctor_1023_; lean_object* v_map_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; 
v_toApplicative_1022_ = lean_ctor_get(v_inst_1018_, 0);
v_toFunctor_1023_ = lean_ctor_get(v_toApplicative_1022_, 0);
v_map_1024_ = lean_ctor_get(v_toFunctor_1023_, 0);
lean_inc(v_map_1024_);
v___x_1025_ = ((lean_object*)(l_Lean_Core_numBinders___redArg___closed__0));
v___x_1026_ = l_Lean_Core_viewBinders___redArg(v_inst_1018_, v_inst_1019_, v_p_1020_, v_e_1021_);
v___x_1027_ = lean_apply_4(v_map_1024_, lean_box(0), lean_box(0), v___x_1025_, v___x_1026_);
return v___x_1027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_numBinders(lean_object* v_M_1028_, lean_object* v_inst_1029_, lean_object* v_inst_1030_, lean_object* v_p_1031_, lean_object* v_e_1032_){
_start:
{
lean_object* v___x_1033_; 
v___x_1033_ = l_Lean_Core_numBinders___redArg(v_inst_1029_, v_inst_1030_, v_p_1031_, v_e_1032_);
return v___x_1033_;
}
}
lean_object* runtime_initialize_Lean_SubExpr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_ExprLens(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_SubExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_ExprLens(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_SubExpr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_ExprLens(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_SubExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ExprLens(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_ExprLens(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_ExprLens(builtin);
}
#ifdef __cplusplus
}
#endif
