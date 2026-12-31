// Lean compiler output
// Module: Lean.Meta.Sym.Arith.Classify
// Imports: public import Lean.Meta.Sym.Arith.Insts import Lean.Meta.Sym.SynthInstance import Lean.Meta.Sym.Canon import Lean.Meta.DecLevel import Init.Grind.Ring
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
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getDecLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_getArithState___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Sym_Arith_arithExt;
struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_getCharInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_registerInstance___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
extern lean_object* l_Lean_Nat_mkType;
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default;
extern lean_object* l_Lean_Meta_Sym_Arith_instInhabitedRing_default;
extern lean_object* l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default;
extern lean_object* l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default;
struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "CommRing"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "OfCommSemiring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "ofCommSemiring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(205, 3, 54, 198, 92, 149, 38, 227)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(219, 56, 247, 159, 186, 83, 86, 251)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(36, 61, 219, 203, 190, 113, 236, 200)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toRing"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(205, 3, 54, 198, 92, 149, 38, 227)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(247, 129, 99, 43, 16, 237, 154, 169)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Ring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "toSemiring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(155, 231, 134, 53, 190, 181, 242, 194)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "toCommSemiring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__11 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(205, 3, 54, 198, 92, 149, 38, 227)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__11_value),LEAN_SCALAR_PTR_LITERAL(134, 95, 181, 253, 18, 104, 213, 131)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__13_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__13_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(205, 3, 54, 198, 92, 149, 38, 227)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__13 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__14_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__14 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Semiring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__15 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__16 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "CommSemiring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__17 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__18_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(69, 110, 106, 77, 169, 45, 119, 219)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__18 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "NatModule"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__19 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__19_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__20_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__20_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__19_value),LEAN_SCALAR_PTR_LITERAL(134, 252, 171, 186, 15, 174, 251, 179)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__20 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "toNatModule"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__21 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__21_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__22_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__22_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__22_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__21_value),LEAN_SCALAR_PTR_LITERAL(156, 107, 255, 119, 73, 35, 26, 237)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__22 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__22_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__23 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__23_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__23_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__24 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__24_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHAdd"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__25 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__25_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__25_value),LEAN_SCALAR_PTR_LITERAL(229, 81, 239, 34, 203, 244, 36, 133)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__26 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__26_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toAdd"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__27 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__27_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__28_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__28_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__28_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__28_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__27_value),LEAN_SCALAR_PTR_LITERAL(7, 205, 186, 60, 7, 38, 135, 75)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__28 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__28_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__29 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__29_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__29_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__30 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__30_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__31 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__31_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__31_value),LEAN_SCALAR_PTR_LITERAL(177, 107, 107, 59, 202, 230, 169, 251)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__32 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__32_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__33 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__33_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__34_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__34_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__34_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__34_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__34_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__34_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__33_value),LEAN_SCALAR_PTR_LITERAL(232, 23, 103, 115, 5, 120, 143, 98)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__34 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__34_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__35 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__35_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__35_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__36 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__36_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHSub"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__37 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__37_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__37_value),LEAN_SCALAR_PTR_LITERAL(32, 225, 92, 14, 170, 61, 170, 140)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__38 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__38_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toSub"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__39 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__39_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__40_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__40_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__40_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__40_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__40_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__40_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__39_value),LEAN_SCALAR_PTR_LITERAL(8, 241, 181, 204, 215, 46, 40, 252)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__40 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__40_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__41 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__41_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__41_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__42 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__42_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNeg"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__43 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__43_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__44_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__44_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__44_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__44_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__44_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__44_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__43_value),LEAN_SCALAR_PTR_LITERAL(100, 233, 103, 154, 53, 22, 86, 139)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__44 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__44_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__45 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__45_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__45_value),LEAN_SCALAR_PTR_LITERAL(155, 188, 136, 200, 106, 253, 76, 178)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__46 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__46_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__47;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "npow"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__48 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__48_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__49_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__49_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__49_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__49_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__49_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__49_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__48_value),LEAN_SCALAR_PTR_LITERAL(227, 91, 39, 101, 227, 157, 49, 255)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__49 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__49_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NatCast"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__50 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__50_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__50_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__51 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__51_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "natCast"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__52 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__52_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__53_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__53_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__53_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__53_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__53_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__53_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__52_value),LEAN_SCALAR_PTR_LITERAL(84, 97, 73, 37, 143, 22, 233, 204)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__53 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__53_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "IntCast"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__54 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__54_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__54_value),LEAN_SCALAR_PTR_LITERAL(63, 186, 193, 83, 149, 255, 18, 69)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__55 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__55_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "intCast"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__56 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__56_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__57_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__57_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__57_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__57_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__57_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__57_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__56_value),LEAN_SCALAR_PTR_LITERAL(1, 189, 244, 99, 68, 50, 19, 202)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__57 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__57_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__58 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__58_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__59 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__59_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__60_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__58_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__60_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__59_value),LEAN_SCALAR_PTR_LITERAL(17, 56, 209, 254, 185, 203, 153, 57)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__60 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__60_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "PowIdentity available: false"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__62 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__62_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__63_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__63;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "NoNatZeroDivisors available: "};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__64 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__64_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__65_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__65;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__66 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__66_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__67 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__67_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "OfSemiring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__68 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__68_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "instNoNatZeroDivisorsQOfAddRightCancel"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__69 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__69_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__68_value),LEAN_SCALAR_PTR_LITERAL(214, 53, 64, 113, 205, 30, 141, 114)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70_value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__69_value),LEAN_SCALAR_PTR_LITERAL(221, 130, 167, 21, 145, 237, 132, 218)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "instIsCharPQOfAddRightCancel"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__71 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__71_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__68_value),LEAN_SCALAR_PTR_LITERAL(214, 53, 64, 113, 205, 30, 141, 114)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72_value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__71_value),LEAN_SCALAR_PTR_LITERAL(194, 21, 126, 159, 192, 171, 59, 180)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Add"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__73 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__73_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__73_value),LEAN_SCALAR_PTR_LITERAL(123, 91, 0, 102, 155, 93, 69, 240)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__74 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__74_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "AddRightCancel"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__75 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__75_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__76_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__76_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__76_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__76_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__75_value),LEAN_SCALAR_PTR_LITERAL(33, 101, 175, 31, 110, 234, 168, 33)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__76 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__76_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "new ring: "};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__77 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__77_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Field"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 164, 44, 189, 207, 226, 143, 119)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "PowIdentity available: "};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "Q"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__68_value),LEAN_SCALAR_PTR_LITERAL(214, 53, 64, 113, 205, 30, 141, 114)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(184, 238, 182, 216, 107, 45, 243, 168)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(69, 110, 106, 77, 169, 45, 119, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(134, 3, 13, 60, 96, 160, 201, 59)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommRing_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommRing_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommRing_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___lam__1(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "unexpected failure initializing ring"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommSemiring_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommSemiring_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommSemiring_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_homoType_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_homoType_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_classify_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_classify_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classify_x3f___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_classify_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classify_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_canonFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_canonFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "OrderedRing"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 123, 155, 51, 122, 17, 247, 247)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___lam__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyOrder_x3f___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_classifyOrder_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyOrder_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__0(lean_object* v___x_1_, lean_object* v_s_2_){
_start:
{
lean_object* v_exp_3_; lean_object* v_rings_4_; lean_object* v_semirings_5_; lean_object* v_ncRings_6_; lean_object* v_ncSemirings_7_; lean_object* v_typeClassify_8_; lean_object* v_orders_9_; lean_object* v_typeOrderClassify_10_; lean_object* v_modules_11_; lean_object* v_typeModuleClassify_12_; lean_object* v___x_14_; uint8_t v_isShared_15_; uint8_t v_isSharedCheck_20_; 
v_exp_3_ = lean_ctor_get(v_s_2_, 0);
v_rings_4_ = lean_ctor_get(v_s_2_, 1);
v_semirings_5_ = lean_ctor_get(v_s_2_, 2);
v_ncRings_6_ = lean_ctor_get(v_s_2_, 3);
v_ncSemirings_7_ = lean_ctor_get(v_s_2_, 4);
v_typeClassify_8_ = lean_ctor_get(v_s_2_, 5);
v_orders_9_ = lean_ctor_get(v_s_2_, 6);
v_typeOrderClassify_10_ = lean_ctor_get(v_s_2_, 7);
v_modules_11_ = lean_ctor_get(v_s_2_, 8);
v_typeModuleClassify_12_ = lean_ctor_get(v_s_2_, 9);
v_isSharedCheck_20_ = !lean_is_exclusive(v_s_2_);
if (v_isSharedCheck_20_ == 0)
{
v___x_14_ = v_s_2_;
v_isShared_15_ = v_isSharedCheck_20_;
goto v_resetjp_13_;
}
else
{
lean_inc(v_typeModuleClassify_12_);
lean_inc(v_modules_11_);
lean_inc(v_typeOrderClassify_10_);
lean_inc(v_orders_9_);
lean_inc(v_typeClassify_8_);
lean_inc(v_ncSemirings_7_);
lean_inc(v_ncRings_6_);
lean_inc(v_semirings_5_);
lean_inc(v_rings_4_);
lean_inc(v_exp_3_);
lean_dec(v_s_2_);
v___x_14_ = lean_box(0);
v_isShared_15_ = v_isSharedCheck_20_;
goto v_resetjp_13_;
}
v_resetjp_13_:
{
lean_object* v___x_16_; lean_object* v___x_18_; 
v___x_16_ = lean_array_push(v_rings_4_, v___x_1_);
if (v_isShared_15_ == 0)
{
lean_ctor_set(v___x_14_, 1, v___x_16_);
v___x_18_ = v___x_14_;
goto v_reusejp_17_;
}
else
{
lean_object* v_reuseFailAlloc_19_; 
v_reuseFailAlloc_19_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_19_, 0, v_exp_3_);
lean_ctor_set(v_reuseFailAlloc_19_, 1, v___x_16_);
lean_ctor_set(v_reuseFailAlloc_19_, 2, v_semirings_5_);
lean_ctor_set(v_reuseFailAlloc_19_, 3, v_ncRings_6_);
lean_ctor_set(v_reuseFailAlloc_19_, 4, v_ncSemirings_7_);
lean_ctor_set(v_reuseFailAlloc_19_, 5, v_typeClassify_8_);
lean_ctor_set(v_reuseFailAlloc_19_, 6, v_orders_9_);
lean_ctor_set(v_reuseFailAlloc_19_, 7, v_typeOrderClassify_10_);
lean_ctor_set(v_reuseFailAlloc_19_, 8, v_modules_11_);
lean_ctor_set(v_reuseFailAlloc_19_, 9, v_typeModuleClassify_12_);
v___x_18_ = v_reuseFailAlloc_19_;
goto v_reusejp_17_;
}
v_reusejp_17_:
{
return v___x_18_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1(lean_object* v___x_24_, lean_object* v_____do__lift_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v_toCold_33_; lean_object* v_options_34_; uint8_t v_hasTrace_35_; 
v_toCold_33_ = lean_ctor_get(v___y_30_, 0);
v_options_34_ = lean_ctor_get(v_toCold_33_, 2);
v_hasTrace_35_ = lean_ctor_get_uint8(v_options_34_, sizeof(void*)*1);
if (v_hasTrace_35_ == 0)
{
uint8_t v_tag_36_; lean_object* v___x_37_; 
lean_dec(v___x_24_);
v_tag_36_ = 0;
v___x_37_ = lean_box(v_hasTrace_35_);
struct lean_results_1 _res = {v___x_37_, v_tag_36_};
return _res;
}
else
{
lean_object* v___x_38_; lean_object* v___x_39_; uint8_t v___x_40_; uint8_t v_tag_41_; lean_object* v___x_42_; 
v___x_38_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___closed__1));
v___x_39_ = l_Lean_Name_append(v___x_38_, v___x_24_);
v___x_40_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_25_, v_options_34_, v___x_39_);
lean_dec(v___x_39_);
v_tag_41_ = 0;
v___x_42_ = lean_box(v___x_40_);
struct lean_results_1 _res = {v___x_42_, v_tag_41_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___boxed(lean_object* v___x_43_, lean_object* v_____do__lift_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_){
_start:
{
lean_object* v_res_52_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1(v___x_43_, v_____do__lift_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_);
v_res_52_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_52_, 0, _res.v0);
}
lean_dec(v___y_50_);
lean_dec_ref(v___y_49_);
lean_dec(v___y_48_);
lean_dec_ref(v___y_47_);
lean_dec(v___y_46_);
lean_dec_ref(v___y_45_);
lean_dec_ref(v_____do__lift_44_);
return v_res_52_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0_spec__0(lean_object* v_msgData_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
uint32_t v_idx_59_; lean_object* v_env_60_; uint8_t v___x_61_; lean_object* v_env_62_; lean_object* v___x_63_; lean_object* v_toCold_64_; lean_object* v_mctx_65_; lean_object* v_lctx_66_; lean_object* v_options_67_; lean_object* v___x_68_; lean_object* v___x_69_; uint8_t v_tag_70_; 
v_idx_59_ = 0;
v_env_60_ = lean_st_ref_get_field(v___y_57_, v_idx_59_);
v___x_61_ = 0;
v_env_62_ = l_Lean_Environment_setRecordingDeps(v_env_60_, v___x_61_);
v___x_63_ = lean_st_ref_get(v___y_55_);
v_toCold_64_ = lean_ctor_get(v___y_56_, 0);
v_mctx_65_ = lean_ctor_get(v___x_63_, 0);
lean_inc_ref(v_mctx_65_);
lean_dec(v___x_63_);
v_lctx_66_ = lean_ctor_get(v___y_54_, 2);
v_options_67_ = lean_ctor_get(v_toCold_64_, 2);
lean_inc_ref(v_options_67_);
lean_inc_ref(v_lctx_66_);
v___x_68_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_68_, 0, v_env_62_);
lean_ctor_set(v___x_68_, 1, v_mctx_65_);
lean_ctor_set(v___x_68_, 2, v_lctx_66_);
lean_ctor_set(v___x_68_, 3, v_options_67_);
v___x_69_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set(v___x_69_, 1, v_msgData_53_);
v_tag_70_ = 0;
struct lean_results_1 _res = {v___x_69_, v_tag_70_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0_spec__0___boxed(lean_object* v_msgData_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
lean_object* v_res_77_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0_spec__0(v_msgData_71_, v___y_72_, v___y_73_, v___y_74_, v___y_75_);
v_res_77_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_77_, 0, _res.v0);
}
lean_dec(v___y_75_);
lean_dec_ref(v___y_74_);
lean_dec(v___y_73_);
lean_dec_ref(v___y_72_);
return v_res_77_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(lean_object* v_cls_81_, lean_object* v_msg_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
lean_object* v_ref_88_; lean_object* v___y_89_; uint8_t v___y_90_; lean_object* v___x_91_; lean_object* v_traceState_92_; lean_object* v_env_93_; lean_object* v_nextMacroScope_94_; lean_object* v_ngen_95_; lean_object* v_auxDeclNGen_96_; lean_object* v_cache_97_; lean_object* v_recordedDeps_98_; lean_object* v_messages_99_; lean_object* v_infoState_100_; lean_object* v_snapshotTasks_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_129_; 
v_ref_88_ = lean_ctor_get(v___y_85_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0_spec__0(v_msg_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_);
v___y_89_ = _res.v0;
v___y_90_ = _res.v1;
}
v___x_91_ = lean_st_ref_take(v___y_86_);
v_traceState_92_ = lean_ctor_get(v___x_91_, 4);
v_env_93_ = lean_ctor_get(v___x_91_, 0);
v_nextMacroScope_94_ = lean_ctor_get(v___x_91_, 1);
v_ngen_95_ = lean_ctor_get(v___x_91_, 2);
v_auxDeclNGen_96_ = lean_ctor_get(v___x_91_, 3);
v_cache_97_ = lean_ctor_get(v___x_91_, 5);
v_recordedDeps_98_ = lean_ctor_get(v___x_91_, 6);
v_messages_99_ = lean_ctor_get(v___x_91_, 7);
v_infoState_100_ = lean_ctor_get(v___x_91_, 8);
v_snapshotTasks_101_ = lean_ctor_get(v___x_91_, 9);
v_isSharedCheck_129_ = !lean_is_exclusive(v___x_91_);
if (v_isSharedCheck_129_ == 0)
{
v___x_103_ = v___x_91_;
v_isShared_104_ = v_isSharedCheck_129_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_snapshotTasks_101_);
lean_inc(v_infoState_100_);
lean_inc(v_messages_99_);
lean_inc(v_recordedDeps_98_);
lean_inc(v_cache_97_);
lean_inc(v_traceState_92_);
lean_inc(v_auxDeclNGen_96_);
lean_inc(v_ngen_95_);
lean_inc(v_nextMacroScope_94_);
lean_inc(v_env_93_);
lean_dec(v___x_91_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_129_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
uint64_t v_tid_105_; lean_object* v_traces_106_; lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_128_; 
v_tid_105_ = lean_ctor_get_uint64(v_traceState_92_, sizeof(void*)*1);
v_traces_106_ = lean_ctor_get(v_traceState_92_, 0);
v_isSharedCheck_128_ = !lean_is_exclusive(v_traceState_92_);
if (v_isSharedCheck_128_ == 0)
{
v___x_108_ = v_traceState_92_;
v_isShared_109_ = v_isSharedCheck_128_;
goto v_resetjp_107_;
}
else
{
lean_inc(v_traces_106_);
lean_dec(v_traceState_92_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_128_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v___x_110_; lean_object* v___x_111_; double v___x_112_; uint8_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_121_; 
v___x_110_ = lean_box(0);
v___x_111_ = lean_box(0);
v___x_112_ = lean_float_of_bits(0ULL);
v___x_113_ = 0;
v___x_114_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg___closed__0));
v___x_115_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_115_, 0, v_cls_81_);
lean_ctor_set(v___x_115_, 1, v___x_111_);
lean_ctor_set(v___x_115_, 2, v___x_114_);
lean_ctor_set_float(v___x_115_, sizeof(void*)*3, v___x_112_);
lean_ctor_set_float(v___x_115_, sizeof(void*)*3 + 8, v___x_112_);
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*3 + 16, v___x_113_);
v___x_116_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg___closed__1));
v___x_117_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_117_, 0, v___x_115_);
lean_ctor_set(v___x_117_, 1, v___y_89_);
lean_ctor_set(v___x_117_, 2, v___x_116_);
lean_inc(v_ref_88_);
v___x_118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_118_, 0, v_ref_88_);
lean_ctor_set(v___x_118_, 1, v___x_117_);
v___x_119_ = l_Lean_PersistentArray_push___redArg(v_traces_106_, v___x_118_);
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 0, v___x_119_);
v___x_121_ = v___x_108_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v___x_119_);
lean_ctor_set_uint64(v_reuseFailAlloc_127_, sizeof(void*)*1, v_tid_105_);
v___x_121_ = v_reuseFailAlloc_127_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
lean_object* v___x_123_; 
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 4, v___x_121_);
v___x_123_ = v___x_103_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v_env_93_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v_nextMacroScope_94_);
lean_ctor_set(v_reuseFailAlloc_126_, 2, v_ngen_95_);
lean_ctor_set(v_reuseFailAlloc_126_, 3, v_auxDeclNGen_96_);
lean_ctor_set(v_reuseFailAlloc_126_, 4, v___x_121_);
lean_ctor_set(v_reuseFailAlloc_126_, 5, v_cache_97_);
lean_ctor_set(v_reuseFailAlloc_126_, 6, v_recordedDeps_98_);
lean_ctor_set(v_reuseFailAlloc_126_, 7, v_messages_99_);
lean_ctor_set(v_reuseFailAlloc_126_, 8, v_infoState_100_);
lean_ctor_set(v_reuseFailAlloc_126_, 9, v_snapshotTasks_101_);
v___x_123_ = v_reuseFailAlloc_126_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
lean_object* v___x_124_; uint8_t v_tag_125_; 
v___x_124_ = lean_st_ref_put(v___y_86_, v___x_123_);
v_tag_125_ = 0;
struct lean_results_1 _res = {v___x_110_, v_tag_125_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg___boxed(lean_object* v_cls_130_, lean_object* v_msg_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
lean_object* v_res_137_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(v_cls_130_, v_msg_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_);
v_res_137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_137_, 0, _res.v0);
}
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
return v_res_137_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__47(void){
_start:
{
lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_245_ = lean_unsigned_to_nat(0u);
v___x_246_ = l_Lean_Level_ofNat(v___x_245_);
return v___x_246_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61(void){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_276_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__60));
v___x_277_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1___closed__1));
v___x_278_ = l_Lean_Name_append(v___x_277_, v___x_276_);
return v___x_278_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__63(void){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_280_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__62));
v___x_281_ = l_Lean_stringToMessageData(v___x_280_);
return v___x_281_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__65(void){
_start:
{
lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_283_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__64));
v___x_284_ = l_Lean_stringToMessageData(v___x_283_);
return v___x_284_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_311_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__77));
v___x_312_ = l_Lean_stringToMessageData(v___x_311_);
return v___x_312_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f(lean_object* v_type_313_, lean_object* v_base_314_, lean_object* v_semiringInst_315_, lean_object* v_commSemiringInst_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v___y_324_; uint8_t v___y_325_; 
lean_inc_ref(v_base_314_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel_x3f(v_base_314_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
v___y_324_ = _res.v0;
v___y_325_ = _res.v1;
}
if (v___y_325_ == 0)
{
if (lean_obj_tag(v___y_324_) == 1)
{
lean_object* v_val_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_647_; 
v_val_326_ = lean_ctor_get(v___y_324_, 0);
v_isSharedCheck_647_ = !lean_is_exclusive(v___y_324_);
if (v_isSharedCheck_647_ == 0)
{
v___x_328_ = v___y_324_;
v_isShared_329_ = v_isSharedCheck_647_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_val_326_);
lean_dec(v___y_324_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_647_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___y_345_; lean_object* v___y_346_; lean_object* v___y_347_; lean_object* v___y_348_; lean_object* v___y_349_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___y_386_; uint8_t v___y_387_; 
v___x_330_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__5));
v___x_331_ = lean_box(0);
lean_inc(v_val_326_);
v___x_332_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_332_, 0, v_val_326_);
lean_ctor_set(v___x_332_, 1, v___x_331_);
lean_inc_ref_n(v___x_332_, 5);
v___x_333_ = l_Lean_mkConst(v___x_330_, v___x_332_);
lean_inc_ref(v_base_314_);
v___x_334_ = l_Lean_mkAppB(v___x_333_, v_base_314_, v_commSemiringInst_316_);
v___x_335_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7));
v___x_336_ = l_Lean_mkConst(v___x_335_, v___x_332_);
lean_inc_ref_n(v___x_334_, 3);
lean_inc_ref_n(v_type_313_, 4);
v___x_337_ = l_Lean_mkAppB(v___x_336_, v_type_313_, v___x_334_);
v___x_338_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10));
v___x_339_ = l_Lean_mkConst(v___x_338_, v___x_332_);
lean_inc_ref(v___x_337_);
v___x_340_ = l_Lean_mkAppB(v___x_339_, v_type_313_, v___x_337_);
v___x_341_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12));
v___x_342_ = l_Lean_mkConst(v___x_341_, v___x_332_);
v___x_343_ = l_Lean_mkAppB(v___x_342_, v_type_313_, v___x_334_);
v___x_383_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__13));
v___x_384_ = l_Lean_mkConst(v___x_383_, v___x_332_);
v___x_385_ = l_Lean_Expr_app___override(v___x_384_, v_type_313_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_385_, v___x_334_, v_a_318_);
v___y_386_ = _res.v0;
v___y_387_ = _res.v1;
}
if (v___y_387_ == 0)
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___y_391_; uint8_t v___y_392_; 
lean_dec(v___y_386_);
v___x_388_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__14));
lean_inc_ref(v___x_332_);
v___x_389_ = l_Lean_mkConst(v___x_388_, v___x_332_);
lean_inc_ref(v_type_313_);
v___x_390_ = l_Lean_Expr_app___override(v___x_389_, v_type_313_);
lean_inc_ref(v___x_337_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_390_, v___x_337_, v_a_318_);
v___y_391_ = _res.v0;
v___y_392_ = _res.v1;
}
if (v___y_392_ == 0)
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___y_396_; uint8_t v___y_397_; 
lean_dec(v___y_391_);
v___x_393_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__16));
lean_inc_ref(v___x_332_);
v___x_394_ = l_Lean_mkConst(v___x_393_, v___x_332_);
lean_inc_ref(v_type_313_);
v___x_395_ = l_Lean_Expr_app___override(v___x_394_, v_type_313_);
lean_inc_ref(v___x_340_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_395_, v___x_340_, v_a_318_);
v___y_396_ = _res.v0;
v___y_397_ = _res.v1;
}
if (v___y_397_ == 0)
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___y_401_; uint8_t v___y_402_; 
lean_dec(v___y_396_);
v___x_398_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__18));
lean_inc_ref(v___x_332_);
v___x_399_ = l_Lean_mkConst(v___x_398_, v___x_332_);
lean_inc_ref(v_type_313_);
v___x_400_ = l_Lean_Expr_app___override(v___x_399_, v_type_313_);
lean_inc_ref(v___x_343_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_400_, v___x_343_, v_a_318_);
v___y_401_ = _res.v0;
v___y_402_ = _res.v1;
}
if (v___y_402_ == 0)
{
lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___y_409_; uint8_t v___y_410_; 
lean_dec(v___y_401_);
v___x_403_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__20));
lean_inc_ref_n(v___x_332_, 2);
v___x_404_ = l_Lean_mkConst(v___x_403_, v___x_332_);
lean_inc_ref_n(v_type_313_, 2);
v___x_405_ = l_Lean_Expr_app___override(v___x_404_, v_type_313_);
v___x_406_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__22));
v___x_407_ = l_Lean_mkConst(v___x_406_, v___x_332_);
lean_inc_ref(v___x_340_);
v___x_408_ = l_Lean_mkAppB(v___x_407_, v_type_313_, v___x_340_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_405_, v___x_408_, v_a_318_);
v___y_409_ = _res.v0;
v___y_410_ = _res.v1;
}
if (v___y_410_ == 0)
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___y_422_; uint8_t v___y_423_; 
lean_dec(v___y_409_);
v___x_411_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__24));
lean_inc_ref_n(v___x_332_, 3);
lean_inc_n(v_val_326_, 2);
v___x_412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_412_, 0, v_val_326_);
lean_ctor_set(v___x_412_, 1, v___x_332_);
v___x_413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_413_, 0, v_val_326_);
lean_ctor_set(v___x_413_, 1, v___x_412_);
lean_inc_ref(v___x_413_);
v___x_414_ = l_Lean_mkConst(v___x_411_, v___x_413_);
lean_inc_ref_n(v_type_313_, 5);
v___x_415_ = l_Lean_mkApp3(v___x_414_, v_type_313_, v_type_313_, v_type_313_);
v___x_416_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__26));
v___x_417_ = l_Lean_mkConst(v___x_416_, v___x_332_);
v___x_418_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__28));
v___x_419_ = l_Lean_mkConst(v___x_418_, v___x_332_);
lean_inc_ref(v___x_340_);
v___x_420_ = l_Lean_mkAppB(v___x_419_, v_type_313_, v___x_340_);
v___x_421_ = l_Lean_mkAppB(v___x_417_, v_type_313_, v___x_420_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_415_, v___x_421_, v_a_318_);
v___y_422_ = _res.v0;
v___y_423_ = _res.v1;
}
if (v___y_423_ == 0)
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___y_433_; uint8_t v___y_434_; 
lean_dec(v___y_422_);
v___x_424_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__30));
lean_inc_ref(v___x_413_);
v___x_425_ = l_Lean_mkConst(v___x_424_, v___x_413_);
lean_inc_ref_n(v_type_313_, 5);
v___x_426_ = l_Lean_mkApp3(v___x_425_, v_type_313_, v_type_313_, v_type_313_);
v___x_427_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__32));
lean_inc_ref_n(v___x_332_, 2);
v___x_428_ = l_Lean_mkConst(v___x_427_, v___x_332_);
v___x_429_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__34));
v___x_430_ = l_Lean_mkConst(v___x_429_, v___x_332_);
lean_inc_ref(v___x_340_);
v___x_431_ = l_Lean_mkAppB(v___x_430_, v_type_313_, v___x_340_);
v___x_432_ = l_Lean_mkAppB(v___x_428_, v_type_313_, v___x_431_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_426_, v___x_432_, v_a_318_);
v___y_433_ = _res.v0;
v___y_434_ = _res.v1;
}
if (v___y_434_ == 0)
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___y_444_; uint8_t v___y_445_; 
lean_dec(v___y_433_);
v___x_435_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__36));
v___x_436_ = l_Lean_mkConst(v___x_435_, v___x_413_);
lean_inc_ref_n(v_type_313_, 5);
v___x_437_ = l_Lean_mkApp3(v___x_436_, v_type_313_, v_type_313_, v_type_313_);
v___x_438_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__38));
lean_inc_ref_n(v___x_332_, 2);
v___x_439_ = l_Lean_mkConst(v___x_438_, v___x_332_);
v___x_440_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__40));
v___x_441_ = l_Lean_mkConst(v___x_440_, v___x_332_);
lean_inc_ref(v___x_337_);
v___x_442_ = l_Lean_mkAppB(v___x_441_, v_type_313_, v___x_337_);
v___x_443_ = l_Lean_mkAppB(v___x_439_, v_type_313_, v___x_442_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_437_, v___x_443_, v_a_318_);
v___y_444_ = _res.v0;
v___y_445_ = _res.v1;
}
if (v___y_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___y_452_; uint8_t v___y_453_; 
lean_dec(v___y_444_);
v___x_446_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__42));
lean_inc_ref_n(v___x_332_, 2);
v___x_447_ = l_Lean_mkConst(v___x_446_, v___x_332_);
lean_inc_ref_n(v_type_313_, 2);
v___x_448_ = l_Lean_Expr_app___override(v___x_447_, v_type_313_);
v___x_449_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__44));
v___x_450_ = l_Lean_mkConst(v___x_449_, v___x_332_);
lean_inc_ref(v___x_337_);
v___x_451_ = l_Lean_mkAppB(v___x_450_, v_type_313_, v___x_337_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_448_, v___x_451_, v_a_318_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
if (v___y_453_ == 0)
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___y_464_; uint8_t v___y_465_; 
lean_dec(v___y_452_);
v___x_454_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__46));
v___x_455_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__47, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__47_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__47);
lean_inc_ref_n(v___x_332_, 2);
v___x_456_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_456_, 0, v___x_455_);
lean_ctor_set(v___x_456_, 1, v___x_332_);
lean_inc(v_val_326_);
v___x_457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_457_, 0, v_val_326_);
lean_ctor_set(v___x_457_, 1, v___x_456_);
v___x_458_ = l_Lean_mkConst(v___x_454_, v___x_457_);
v___x_459_ = l_Lean_Nat_mkType;
lean_inc_ref_n(v_type_313_, 3);
v___x_460_ = l_Lean_mkApp3(v___x_458_, v_type_313_, v___x_459_, v_type_313_);
v___x_461_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__49));
v___x_462_ = l_Lean_mkConst(v___x_461_, v___x_332_);
lean_inc_ref(v___x_340_);
v___x_463_ = l_Lean_mkAppB(v___x_462_, v_type_313_, v___x_340_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_460_, v___x_463_, v_a_318_);
v___y_464_ = _res.v0;
v___y_465_ = _res.v1;
}
if (v___y_465_ == 0)
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___y_472_; uint8_t v___y_473_; 
lean_dec(v___y_464_);
v___x_466_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__51));
lean_inc_ref_n(v___x_332_, 2);
v___x_467_ = l_Lean_mkConst(v___x_466_, v___x_332_);
lean_inc_ref_n(v_type_313_, 2);
v___x_468_ = l_Lean_Expr_app___override(v___x_467_, v_type_313_);
v___x_469_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__53));
v___x_470_ = l_Lean_mkConst(v___x_469_, v___x_332_);
lean_inc_ref(v___x_340_);
v___x_471_ = l_Lean_mkAppB(v___x_470_, v_type_313_, v___x_340_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_468_, v___x_471_, v_a_318_);
v___y_472_ = _res.v0;
v___y_473_ = _res.v1;
}
if (v___y_473_ == 0)
{
lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___y_480_; uint8_t v___y_481_; 
lean_dec(v___y_472_);
v___x_474_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__55));
lean_inc_ref_n(v___x_332_, 2);
v___x_475_ = l_Lean_mkConst(v___x_474_, v___x_332_);
lean_inc_ref_n(v_type_313_, 2);
v___x_476_ = l_Lean_Expr_app___override(v___x_475_, v_type_313_);
v___x_477_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__57));
v___x_478_ = l_Lean_mkConst(v___x_477_, v___x_332_);
lean_inc_ref(v___x_337_);
v___x_479_ = l_Lean_mkAppB(v___x_478_, v_type_313_, v___x_337_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_476_, v___x_479_, v_a_318_);
v___y_480_ = _res.v0;
v___y_481_ = _res.v1;
}
if (v___y_481_ == 0)
{
lean_object* v_toCold_482_; lean_object* v_inheritedTraceOptions_483_; lean_object* v___x_484_; lean_object* v___y_486_; lean_object* v___y_487_; lean_object* v___y_488_; lean_object* v___y_489_; lean_object* v___y_490_; lean_object* v___y_491_; lean_object* v___y_492_; lean_object* v_options_493_; lean_object* v_inheritedTraceOptions_494_; lean_object* v___y_495_; lean_object* v___y_504_; lean_object* v___y_505_; lean_object* v___y_506_; lean_object* v___y_507_; lean_object* v___y_508_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_512_; lean_object* v___y_513_; lean_object* v___y_524_; lean_object* v___y_525_; lean_object* v_noZeroDivInst_x3f_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v___y_529_; lean_object* v___y_530_; lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_543_; lean_object* v_val_544_; lean_object* v_charInst_x3f_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v_addRightCancelInst_x3f_568_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_606_; lean_object* v___y_607_; lean_object* v___y_608_; lean_object* v___y_609_; lean_object* v___y_610_; lean_object* v___y_611_; lean_object* v___y_626_; uint8_t v___y_627_; uint8_t v___x_628_; 
lean_dec(v___y_480_);
v_toCold_482_ = lean_ctor_get(v_a_321_, 0);
v_inheritedTraceOptions_483_ = lean_ctor_get(v_toCold_482_, 11);
v___x_484_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__60));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1(v___x_484_, v_inheritedTraceOptions_483_, v_a_317_, v_a_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
v___y_626_ = _res.v0;
v___y_627_ = _res.v1;
}
v___x_628_ = lean_unbox(v___y_626_);
lean_dec(v___y_626_);
if (v___x_628_ == 0)
{
v___y_606_ = v_a_317_;
v___y_607_ = v_a_318_;
v___y_608_ = v_a_319_;
v___y_609_ = v_a_320_;
v___y_610_ = v_a_321_;
v___y_611_ = v_a_322_;
goto v___jp_605_;
}
else
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___y_632_; uint8_t v___y_633_; 
v___x_629_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78);
lean_inc_ref(v_type_313_);
v___x_630_ = l_Lean_MessageData_ofExpr(v_type_313_);
v___x_631_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_631_, 0, v___x_629_);
lean_ctor_set(v___x_631_, 1, v___x_630_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(v___x_484_, v___x_631_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
if (v___y_633_ == 0)
{
lean_dec(v___y_632_);
v___y_606_ = v_a_317_;
v___y_607_ = v_a_318_;
v___y_608_ = v_a_319_;
v___y_609_ = v_a_320_;
v___y_610_ = v_a_321_;
v___y_611_ = v_a_322_;
goto v___jp_605_;
}
else
{
uint8_t v_tag_634_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_634_ = 1;
struct lean_results_1 _res = {v___y_632_, v_tag_634_};
return _res;
}
}
v___jp_485_:
{
uint8_t v_hasTrace_496_; 
v_hasTrace_496_ = lean_ctor_get_uint8(v_options_493_, sizeof(void*)*1);
if (v_hasTrace_496_ == 0)
{
v___y_345_ = v___y_486_;
v___y_346_ = v___y_487_;
v___y_347_ = v___y_488_;
v___y_348_ = v___y_489_;
v___y_349_ = v___y_492_;
goto v___jp_344_;
}
else
{
lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_497_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61);
v___x_498_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_494_, v_options_493_, v___x_497_);
if (v___x_498_ == 0)
{
v___y_345_ = v___y_486_;
v___y_346_ = v___y_487_;
v___y_347_ = v___y_488_;
v___y_348_ = v___y_489_;
v___y_349_ = v___y_492_;
goto v___jp_344_;
}
else
{
lean_object* v___x_499_; lean_object* v___y_500_; uint8_t v___y_501_; 
v___x_499_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__63, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__63_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__63);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(v___x_484_, v___x_499_, v___y_490_, v___y_491_, v___y_492_, v___y_495_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
lean_dec(v___y_500_);
v___y_345_ = v___y_486_;
v___y_346_ = v___y_487_;
v___y_347_ = v___y_488_;
v___y_348_ = v___y_489_;
v___y_349_ = v___y_492_;
goto v___jp_344_;
}
else
{
uint8_t v_tag_502_; 
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_type_313_);
v_tag_502_ = 1;
struct lean_results_1 _res = {v___y_500_, v_tag_502_};
return _res;
}
}
}
}
v___jp_503_:
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___y_517_; uint8_t v___y_518_; 
lean_inc_ref(v___y_513_);
v___x_514_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_514_, 0, v___y_513_);
v___x_515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
lean_inc_ref(v___y_506_);
v___x_516_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_516_, 0, v___y_506_);
lean_ctor_set(v___x_516_, 1, v___x_515_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(v___x_484_, v___x_516_, v___y_510_, v___y_508_, v___y_512_, v___y_505_);
v___y_517_ = _res.v0;
v___y_518_ = _res.v1;
}
if (v___y_518_ == 0)
{
lean_object* v_toCold_519_; lean_object* v_options_520_; lean_object* v_inheritedTraceOptions_521_; 
lean_dec(v___y_517_);
v_toCold_519_ = lean_ctor_get(v___y_512_, 0);
v_options_520_ = lean_ctor_get(v_toCold_519_, 2);
v_inheritedTraceOptions_521_ = lean_ctor_get(v_toCold_519_, 11);
v___y_486_ = v___y_504_;
v___y_487_ = v___y_507_;
v___y_488_ = v___y_509_;
v___y_489_ = v___y_511_;
v___y_490_ = v___y_510_;
v___y_491_ = v___y_508_;
v___y_492_ = v___y_512_;
v_options_493_ = v_options_520_;
v_inheritedTraceOptions_494_ = v_inheritedTraceOptions_521_;
v___y_495_ = v___y_505_;
goto v___jp_485_;
}
else
{
uint8_t v_tag_522_; 
lean_dec(v___y_509_);
lean_dec_ref(v___y_507_);
lean_dec(v___y_504_);
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_type_313_);
v_tag_522_ = 1;
struct lean_results_1 _res = {v___y_517_, v_tag_522_};
return _res;
}
}
v___jp_523_:
{
lean_object* v_toCold_533_; lean_object* v_options_534_; lean_object* v_inheritedTraceOptions_535_; lean_object* v___y_536_; uint8_t v___y_537_; uint8_t v___x_538_; 
v_toCold_533_ = lean_ctor_get(v___y_531_, 0);
v_options_534_ = lean_ctor_get(v_toCold_533_, 2);
v_inheritedTraceOptions_535_ = lean_ctor_get(v_toCold_533_, 11);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1(v___x_484_, v_inheritedTraceOptions_535_, v___y_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_);
v___y_536_ = _res.v0;
v___y_537_ = _res.v1;
}
v___x_538_ = lean_unbox(v___y_536_);
lean_dec(v___y_536_);
if (v___x_538_ == 0)
{
v___y_486_ = v___y_524_;
v___y_487_ = v___y_525_;
v___y_488_ = v_noZeroDivInst_x3f_526_;
v___y_489_ = v___y_528_;
v___y_490_ = v___y_529_;
v___y_491_ = v___y_530_;
v___y_492_ = v___y_531_;
v_options_493_ = v_options_534_;
v_inheritedTraceOptions_494_ = v_inheritedTraceOptions_535_;
v___y_495_ = v___y_532_;
goto v___jp_485_;
}
else
{
lean_object* v___x_539_; 
v___x_539_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__65, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__65_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__65);
if (!lean_is_scalar(v_noZeroDivInst_x3f_526_))
{
lean_object* v___x_541_; 
v___x_541_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__67));
v___y_504_ = v___y_524_;
v___y_505_ = v___y_532_;
v___y_506_ = v___x_539_;
v___y_507_ = v___y_525_;
v___y_508_ = v___y_530_;
v___y_509_ = v_noZeroDivInst_x3f_526_;
v___y_510_ = v___y_529_;
v___y_511_ = v___y_528_;
v___y_512_ = v___y_531_;
v___y_513_ = v___x_541_;
goto v___jp_503_;
}
else
{
lean_object* v___x_540_; 
v___x_540_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__66));
v___y_504_ = v___y_524_;
v___y_505_ = v___y_532_;
v___y_506_ = v___x_539_;
v___y_507_ = v___y_525_;
v___y_508_ = v___y_530_;
v___y_509_ = v_noZeroDivInst_x3f_526_;
v___y_510_ = v___y_529_;
v___y_511_ = v___y_528_;
v___y_512_ = v___y_531_;
v___y_513_ = v___x_540_;
goto v___jp_503_;
}
}
}
v___jp_542_:
{
lean_object* v___y_552_; uint8_t v___y_553_; 
lean_inc_ref(v_base_314_);
lean_inc(v_val_326_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg(v_val_326_, v_base_314_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (v___y_553_ == 0)
{
if (lean_obj_tag(v___y_552_) == 1)
{
lean_object* v_val_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_564_; 
v_val_554_ = lean_ctor_get(v___y_552_, 0);
v_isSharedCheck_564_ = !lean_is_exclusive(v___y_552_);
if (v_isSharedCheck_564_ == 0)
{
v___x_556_ = v___y_552_;
v_isShared_557_ = v_isSharedCheck_564_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_val_554_);
lean_dec(v___y_552_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_564_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_562_; 
v___x_558_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__70));
v___x_559_ = l_Lean_mkConst(v___x_558_, v___x_332_);
v___x_560_ = l_Lean_mkApp4(v___x_559_, v_base_314_, v_semiringInst_315_, v_val_544_, v_val_554_);
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 0, v___x_560_);
v___x_562_ = v___x_556_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v___x_560_);
v___x_562_ = v_reuseFailAlloc_563_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
v___y_524_ = v_charInst_x3f_545_;
v___y_525_ = v___y_543_;
v_noZeroDivInst_x3f_526_ = v___x_562_;
v___y_527_ = v___y_546_;
v___y_528_ = v___y_547_;
v___y_529_ = v___y_548_;
v___y_530_ = v___y_549_;
v___y_531_ = v___y_550_;
v___y_532_ = v___y_551_;
goto v___jp_523_;
}
}
}
else
{
lean_object* v___x_565_; 
lean_dec(v___y_552_);
lean_dec_ref(v_val_544_);
lean_dec_ref_known(v___x_332_, 2);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
v___x_565_ = lean_box(0);
v___y_524_ = v_charInst_x3f_545_;
v___y_525_ = v___y_543_;
v_noZeroDivInst_x3f_526_ = v___x_565_;
v___y_527_ = v___y_546_;
v___y_528_ = v___y_547_;
v___y_529_ = v___y_548_;
v___y_530_ = v___y_549_;
v___y_531_ = v___y_550_;
v___y_532_ = v___y_551_;
goto v___jp_523_;
}
}
else
{
uint8_t v_tag_566_; 
lean_dec(v_charInst_x3f_545_);
lean_dec_ref(v_val_544_);
lean_dec_ref(v___y_543_);
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_566_ = 1;
struct lean_results_1 _res = {v___y_552_, v_tag_566_};
return _res;
}
}
v___jp_567_:
{
lean_object* v___y_575_; uint8_t v___y_576_; 
lean_inc_ref(v_semiringInst_315_);
lean_inc_ref(v_base_314_);
lean_inc(v_val_326_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getCharInfo(v_val_326_, v_base_314_, v_semiringInst_315_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_);
v___y_575_ = _res.v0;
v___y_576_ = _res.v1;
}
if (v___y_576_ == 0)
{
if (lean_obj_tag(v_addRightCancelInst_x3f_568_) == 1)
{
lean_object* v_inst_x3f_577_; 
v_inst_x3f_577_ = lean_ctor_get(v___y_575_, 0);
lean_inc(v_inst_x3f_577_);
if (lean_obj_tag(v_inst_x3f_577_) == 1)
{
lean_object* v_val_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_599_; 
v_val_578_ = lean_ctor_get(v_inst_x3f_577_, 0);
v_isSharedCheck_599_ = !lean_is_exclusive(v_inst_x3f_577_);
if (v_isSharedCheck_599_ == 0)
{
v___x_580_ = v_inst_x3f_577_;
v_isShared_581_ = v_isSharedCheck_599_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_val_578_);
lean_dec(v_inst_x3f_577_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_599_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v_val_582_; lean_object* v_fst_583_; lean_object* v_snd_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_598_; 
v_val_582_ = lean_ctor_get(v_addRightCancelInst_x3f_568_, 0);
lean_inc(v_val_582_);
lean_dec_ref_known(v_addRightCancelInst_x3f_568_, 1);
v_fst_583_ = lean_ctor_get(v_val_578_, 0);
v_snd_584_ = lean_ctor_get(v_val_578_, 1);
v_isSharedCheck_598_ = !lean_is_exclusive(v_val_578_);
if (v_isSharedCheck_598_ == 0)
{
v___x_586_ = v_val_578_;
v_isShared_587_ = v_isSharedCheck_598_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_snd_584_);
lean_inc(v_fst_583_);
lean_dec(v_val_578_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_598_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_593_; 
v___x_588_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__72));
lean_inc_ref(v___x_332_);
v___x_589_ = l_Lean_mkConst(v___x_588_, v___x_332_);
lean_inc(v_snd_584_);
v___x_590_ = l_Lean_mkRawNatLit(v_snd_584_);
lean_inc(v_val_582_);
lean_inc_ref(v_semiringInst_315_);
lean_inc_ref(v_base_314_);
v___x_591_ = l_Lean_mkApp5(v___x_589_, v_base_314_, v___x_590_, v_semiringInst_315_, v_val_582_, v_fst_583_);
if (v_isShared_587_ == 0)
{
lean_ctor_set(v___x_586_, 0, v___x_591_);
v___x_593_ = v___x_586_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v___x_591_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v_snd_584_);
v___x_593_ = v_reuseFailAlloc_597_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
lean_object* v___x_595_; 
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 0, v___x_593_);
v___x_595_ = v___x_580_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_596_, 0, v___x_593_);
v___x_595_ = v_reuseFailAlloc_596_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
v___y_543_ = v___y_575_;
v_val_544_ = v_val_582_;
v_charInst_x3f_545_ = v___x_595_;
v___y_546_ = v___y_569_;
v___y_547_ = v___y_570_;
v___y_548_ = v___y_571_;
v___y_549_ = v___y_572_;
v___y_550_ = v___y_573_;
v___y_551_ = v___y_574_;
goto v___jp_542_;
}
}
}
}
}
else
{
lean_object* v_val_600_; lean_object* v___x_601_; 
lean_dec(v_inst_x3f_577_);
v_val_600_ = lean_ctor_get(v_addRightCancelInst_x3f_568_, 0);
lean_inc(v_val_600_);
lean_dec_ref_known(v_addRightCancelInst_x3f_568_, 1);
v___x_601_ = lean_box(0);
v___y_543_ = v___y_575_;
v_val_544_ = v_val_600_;
v_charInst_x3f_545_ = v___x_601_;
v___y_546_ = v___y_569_;
v___y_547_ = v___y_570_;
v___y_548_ = v___y_571_;
v___y_549_ = v___y_572_;
v___y_550_ = v___y_573_;
v___y_551_ = v___y_574_;
goto v___jp_542_;
}
}
else
{
lean_object* v___x_602_; 
v___x_602_ = lean_box(0);
if (lean_obj_tag(v_addRightCancelInst_x3f_568_) == 1)
{
lean_object* v_val_603_; 
v_val_603_ = lean_ctor_get(v_addRightCancelInst_x3f_568_, 0);
lean_inc(v_val_603_);
lean_dec_ref_known(v_addRightCancelInst_x3f_568_, 1);
v___y_543_ = v___y_575_;
v_val_544_ = v_val_603_;
v_charInst_x3f_545_ = v___x_602_;
v___y_546_ = v___y_569_;
v___y_547_ = v___y_570_;
v___y_548_ = v___y_571_;
v___y_549_ = v___y_572_;
v___y_550_ = v___y_573_;
v___y_551_ = v___y_574_;
goto v___jp_542_;
}
else
{
lean_dec(v_addRightCancelInst_x3f_568_);
lean_dec_ref_known(v___x_332_, 2);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
v___y_524_ = v___x_602_;
v___y_525_ = v___y_575_;
v_noZeroDivInst_x3f_526_ = v___x_602_;
v___y_527_ = v___y_569_;
v___y_528_ = v___y_570_;
v___y_529_ = v___y_571_;
v___y_530_ = v___y_572_;
v___y_531_ = v___y_573_;
v___y_532_ = v___y_574_;
goto v___jp_523_;
}
}
}
else
{
uint8_t v_tag_604_; 
lean_dec(v_addRightCancelInst_x3f_568_);
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_604_ = 1;
struct lean_results_1 _res = {v___y_575_, v_tag_604_};
return _res;
}
}
v___jp_605_:
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___y_615_; uint8_t v___y_616_; 
v___x_612_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__74));
lean_inc_ref(v___x_332_);
v___x_613_ = l_Lean_mkConst(v___x_612_, v___x_332_);
lean_inc_ref(v_base_314_);
v___x_614_ = l_Lean_Expr_app___override(v___x_613_, v_base_314_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_614_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
if (v___y_616_ == 0)
{
if (lean_obj_tag(v___y_615_) == 1)
{
lean_object* v_val_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___y_621_; uint8_t v___y_622_; 
v_val_617_ = lean_ctor_get(v___y_615_, 0);
lean_inc(v_val_617_);
lean_dec_ref_known(v___y_615_, 1);
v___x_618_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__76));
lean_inc_ref(v___x_332_);
v___x_619_ = l_Lean_mkConst(v___x_618_, v___x_332_);
lean_inc_ref(v_base_314_);
v___x_620_ = l_Lean_mkAppB(v___x_619_, v_base_314_, v_val_617_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_620_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
if (v___y_622_ == 0)
{
v_addRightCancelInst_x3f_568_ = v___y_621_;
v___y_569_ = v___y_606_;
v___y_570_ = v___y_607_;
v___y_571_ = v___y_608_;
v___y_572_ = v___y_609_;
v___y_573_ = v___y_610_;
v___y_574_ = v___y_611_;
goto v___jp_567_;
}
else
{
uint8_t v_tag_623_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_623_ = 1;
struct lean_results_1 _res = {v___y_621_, v_tag_623_};
return _res;
}
}
else
{
lean_object* v___x_624_; 
lean_dec(v___y_615_);
v___x_624_ = lean_box(0);
v_addRightCancelInst_x3f_568_ = v___x_624_;
v___y_569_ = v___y_606_;
v___y_570_ = v___y_607_;
v___y_571_ = v___y_608_;
v___y_572_ = v___y_609_;
v___y_573_ = v___y_610_;
v___y_574_ = v___y_611_;
goto v___jp_567_;
}
}
else
{
uint8_t v_tag_625_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_625_ = 1;
struct lean_results_1 _res = {v___y_615_, v_tag_625_};
return _res;
}
}
}
else
{
uint8_t v_tag_635_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_635_ = 1;
struct lean_results_1 _res = {v___y_480_, v_tag_635_};
return _res;
}
}
else
{
uint8_t v_tag_636_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_636_ = 1;
struct lean_results_1 _res = {v___y_472_, v_tag_636_};
return _res;
}
}
else
{
uint8_t v_tag_637_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_637_ = 1;
struct lean_results_1 _res = {v___y_464_, v_tag_637_};
return _res;
}
}
else
{
uint8_t v_tag_638_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_638_ = 1;
struct lean_results_1 _res = {v___y_452_, v_tag_638_};
return _res;
}
}
else
{
uint8_t v_tag_639_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_639_ = 1;
struct lean_results_1 _res = {v___y_444_, v_tag_639_};
return _res;
}
}
else
{
uint8_t v_tag_640_; 
lean_dec_ref_known(v___x_413_, 2);
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_640_ = 1;
struct lean_results_1 _res = {v___y_433_, v_tag_640_};
return _res;
}
}
else
{
uint8_t v_tag_641_; 
lean_dec_ref_known(v___x_413_, 2);
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_641_ = 1;
struct lean_results_1 _res = {v___y_422_, v_tag_641_};
return _res;
}
}
else
{
uint8_t v_tag_642_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_642_ = 1;
struct lean_results_1 _res = {v___y_409_, v_tag_642_};
return _res;
}
}
else
{
uint8_t v_tag_643_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_643_ = 1;
struct lean_results_1 _res = {v___y_401_, v_tag_643_};
return _res;
}
}
else
{
uint8_t v_tag_644_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_644_ = 1;
struct lean_results_1 _res = {v___y_396_, v_tag_644_};
return _res;
}
}
else
{
uint8_t v_tag_645_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_645_ = 1;
struct lean_results_1 _res = {v___y_391_, v_tag_645_};
return _res;
}
}
else
{
uint8_t v_tag_646_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_dec_ref_known(v___x_332_, 2);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_646_ = 1;
struct lean_results_1 _res = {v___y_386_, v_tag_646_};
return _res;
}
v___jp_344_:
{
lean_object* v___y_350_; uint8_t v___y_351_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_348_, v___y_349_);
v___y_350_ = _res.v0;
v___y_351_ = _res.v1;
}
if (v___y_351_ == 0)
{
lean_object* v_rings_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_372_; 
v_rings_352_ = lean_ctor_get(v___y_350_, 1);
v_isSharedCheck_372_ = !lean_is_exclusive(v___y_350_);
if (v_isSharedCheck_372_ == 0)
{
lean_object* v_unused_373_; lean_object* v_unused_374_; lean_object* v_unused_375_; lean_object* v_unused_376_; lean_object* v_unused_377_; lean_object* v_unused_378_; lean_object* v_unused_379_; lean_object* v_unused_380_; lean_object* v_unused_381_; 
v_unused_373_ = lean_ctor_get(v___y_350_, 9);
lean_dec(v_unused_373_);
v_unused_374_ = lean_ctor_get(v___y_350_, 8);
lean_dec(v_unused_374_);
v_unused_375_ = lean_ctor_get(v___y_350_, 7);
lean_dec(v_unused_375_);
v_unused_376_ = lean_ctor_get(v___y_350_, 6);
lean_dec(v_unused_376_);
v_unused_377_ = lean_ctor_get(v___y_350_, 5);
lean_dec(v_unused_377_);
v_unused_378_ = lean_ctor_get(v___y_350_, 4);
lean_dec(v_unused_378_);
v_unused_379_ = lean_ctor_get(v___y_350_, 3);
lean_dec(v_unused_379_);
v_unused_380_ = lean_ctor_get(v___y_350_, 2);
lean_dec(v_unused_380_);
v_unused_381_ = lean_ctor_get(v___y_350_, 0);
lean_dec(v_unused_381_);
v___x_354_ = v___y_350_;
v_isShared_355_ = v_isSharedCheck_372_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_rings_352_);
lean_dec(v___y_350_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_372_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
uint8_t v_symbolic_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_361_; 
v_symbolic_356_ = lean_ctor_get_uint8(v___y_346_, sizeof(void*)*1);
lean_dec_ref(v___y_346_);
v___x_357_ = lean_array_get_size(v_rings_352_);
lean_dec_ref(v_rings_352_);
v___x_358_ = lean_box(0);
v___x_359_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v___x_359_, 0, v___x_357_);
lean_ctor_set(v___x_359_, 1, v_type_313_);
lean_ctor_set(v___x_359_, 2, v_val_326_);
lean_ctor_set(v___x_359_, 3, v___x_337_);
lean_ctor_set(v___x_359_, 4, v___x_340_);
lean_ctor_set(v___x_359_, 5, v___y_345_);
lean_ctor_set(v___x_359_, 6, v___x_358_);
lean_ctor_set(v___x_359_, 7, v___x_358_);
lean_ctor_set(v___x_359_, 8, v___x_358_);
lean_ctor_set(v___x_359_, 9, v___x_358_);
lean_ctor_set(v___x_359_, 10, v___x_358_);
lean_ctor_set(v___x_359_, 11, v___x_358_);
lean_ctor_set(v___x_359_, 12, v___x_358_);
lean_ctor_set(v___x_359_, 13, v___x_358_);
lean_ctor_set(v___x_359_, 14, v___x_358_);
lean_ctor_set(v___x_359_, 15, v___x_358_);
lean_ctor_set_uint8(v___x_359_, sizeof(void*)*16, v_symbolic_356_);
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 9, v___x_358_);
lean_ctor_set(v___x_354_, 8, v___x_358_);
lean_ctor_set(v___x_354_, 7, v___y_347_);
lean_ctor_set(v___x_354_, 6, v___x_334_);
lean_ctor_set(v___x_354_, 5, v___x_343_);
lean_ctor_set(v___x_354_, 4, v___x_358_);
lean_ctor_set(v___x_354_, 3, v___x_358_);
lean_ctor_set(v___x_354_, 2, v___x_358_);
lean_ctor_set(v___x_354_, 1, v___x_358_);
lean_ctor_set(v___x_354_, 0, v___x_359_);
v___x_361_ = v___x_354_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v___x_359_);
lean_ctor_set(v_reuseFailAlloc_371_, 1, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_371_, 2, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_371_, 3, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_371_, 4, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_371_, 5, v___x_343_);
lean_ctor_set(v_reuseFailAlloc_371_, 6, v___x_334_);
lean_ctor_set(v_reuseFailAlloc_371_, 7, v___y_347_);
lean_ctor_set(v_reuseFailAlloc_371_, 8, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_371_, 9, v___x_358_);
v___x_361_ = v_reuseFailAlloc_371_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
lean_object* v___f_362_; lean_object* v___x_363_; lean_object* v___y_364_; uint8_t v___y_365_; 
v___f_362_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__0), 2, 1);
lean_closure_set(v___f_362_, 0, v___x_361_);
v___x_363_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_363_, v___f_362_, v___y_348_);
v___y_364_ = _res.v0;
v___y_365_ = _res.v1;
}
if (v___y_365_ == 0)
{
lean_object* v___x_367_; 
lean_dec(v___y_364_);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 0, v___x_357_);
v___x_367_ = v___x_328_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v___x_357_);
v___x_367_ = v_reuseFailAlloc_369_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
uint8_t v_tag_368_; 
v_tag_368_ = 0;
struct lean_results_1 _res = {v___x_367_, v_tag_368_};
return _res;
}
}
else
{
uint8_t v_tag_370_; 
lean_del_object(v___x_328_);
v_tag_370_ = 1;
struct lean_results_1 _res = {v___y_364_, v_tag_370_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_382_; 
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___x_343_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_337_);
lean_dec_ref(v___x_334_);
lean_del_object(v___x_328_);
lean_dec(v_val_326_);
lean_dec_ref(v_type_313_);
v_tag_382_ = 1;
struct lean_results_1 _res = {v___y_350_, v_tag_382_};
return _res;
}
}
}
}
else
{
lean_object* v___x_648_; uint8_t v_tag_649_; 
lean_dec(v___y_324_);
lean_dec_ref(v_commSemiringInst_316_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v___x_648_ = lean_box(0);
v_tag_649_ = 0;
struct lean_results_1 _res = {v___x_648_, v_tag_649_};
return _res;
}
}
else
{
uint8_t v_tag_650_; 
lean_dec_ref(v_commSemiringInst_316_);
lean_dec_ref(v_semiringInst_315_);
lean_dec_ref(v_base_314_);
lean_dec_ref(v_type_313_);
v_tag_650_ = 1;
struct lean_results_1 _res = {v___y_324_, v_tag_650_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___boxed(lean_object* v_type_651_, lean_object* v_base_652_, lean_object* v_semiringInst_653_, lean_object* v_commSemiringInst_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_){
_start:
{
lean_object* v_res_662_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f(v_type_651_, v_base_652_, v_semiringInst_653_, v_commSemiringInst_654_, v_a_655_, v_a_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_);
v_res_662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_662_, 0, _res.v0);
}
lean_dec(v_a_660_);
lean_dec_ref(v_a_659_);
lean_dec(v_a_658_);
lean_dec_ref(v_a_657_);
lean_dec(v_a_656_);
lean_dec_ref(v_a_655_);
return v_res_662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0(lean_object* v_cls_663_, lean_object* v_msg_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(v_cls_663_, v_msg_664_, v___y_667_, v___y_668_, v___y_669_, v___y_670_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___boxed(lean_object* v_cls_674_, lean_object* v_msg_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_){
_start:
{
lean_object* v_res_683_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0(v_cls_674_, v_msg_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_);
v_res_683_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_683_, 0, _res.v0);
}
lean_dec(v___y_681_);
lean_dec_ref(v___y_680_);
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
return v_res_683_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__3(void){
_start:
{
lean_object* v___x_690_; lean_object* v___x_691_; 
v___x_690_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__2));
v___x_691_ = l_Lean_stringToMessageData(v___x_690_);
return v___x_691_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f(lean_object* v_type_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_){
_start:
{
lean_object* v___y_700_; uint8_t v___y_701_; 
lean_inc_ref(v_type_692_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel_x3f(v_type_692_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
v___y_700_ = _res.v0;
v___y_701_ = _res.v1;
}
if (v___y_701_ == 0)
{
if (lean_obj_tag(v___y_700_) == 1)
{
lean_object* v_val_702_; lean_object* v___x_704_; uint8_t v_isShared_705_; uint8_t v_isSharedCheck_868_; 
v_val_702_ = lean_ctor_get(v___y_700_, 0);
v_isSharedCheck_868_ = !lean_is_exclusive(v___y_700_);
if (v_isSharedCheck_868_ == 0)
{
v___x_704_ = v___y_700_;
v_isShared_705_ = v_isSharedCheck_868_;
goto v_resetjp_703_;
}
else
{
lean_inc(v_val_702_);
lean_dec(v___y_700_);
v___x_704_ = lean_box(0);
v_isShared_705_ = v_isSharedCheck_868_;
goto v_resetjp_703_;
}
v_resetjp_703_:
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___y_711_; uint8_t v___y_712_; 
v___x_706_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__13));
v___x_707_ = lean_box(0);
lean_inc(v_val_702_);
v___x_708_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_708_, 0, v_val_702_);
lean_ctor_set(v___x_708_, 1, v___x_707_);
lean_inc_ref(v___x_708_);
v___x_709_ = l_Lean_mkConst(v___x_706_, v___x_708_);
lean_inc_ref(v_type_692_);
v___x_710_ = l_Lean_Expr_app___override(v___x_709_, v_type_692_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_710_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
if (v___y_712_ == 0)
{
if (lean_obj_tag(v___y_711_) == 1)
{
lean_object* v_val_713_; lean_object* v___x_715_; uint8_t v_isShared_716_; uint8_t v_isSharedCheck_864_; 
v_val_713_ = lean_ctor_get(v___y_711_, 0);
v_isSharedCheck_864_ = !lean_is_exclusive(v___y_711_);
if (v_isSharedCheck_864_ == 0)
{
v___x_715_ = v___y_711_;
v_isShared_716_ = v_isSharedCheck_864_;
goto v_resetjp_714_;
}
else
{
lean_inc(v_val_713_);
lean_dec(v___y_711_);
v___x_715_ = lean_box(0);
v_isShared_716_ = v_isSharedCheck_864_;
goto v_resetjp_714_;
}
v_resetjp_714_:
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v_toCold_720_; lean_object* v_inheritedTraceOptions_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; lean_object* v___y_732_; lean_object* v___y_733_; lean_object* v___y_734_; lean_object* v___x_769_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v___y_773_; lean_object* v___y_774_; lean_object* v___y_775_; lean_object* v___y_776_; lean_object* v___y_777_; lean_object* v___y_778_; lean_object* v___y_779_; lean_object* v___y_780_; lean_object* v___y_781_; lean_object* v___y_791_; lean_object* v___y_792_; lean_object* v___y_793_; lean_object* v___y_794_; lean_object* v___y_795_; lean_object* v___y_796_; lean_object* v___y_797_; lean_object* v___y_798_; lean_object* v___y_818_; lean_object* v___y_819_; lean_object* v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___y_826_; lean_object* v___y_827_; lean_object* v___y_835_; lean_object* v___y_836_; lean_object* v___y_837_; lean_object* v___y_838_; lean_object* v___y_839_; lean_object* v___y_840_; lean_object* v___y_855_; uint8_t v___y_856_; uint8_t v___x_857_; 
v___x_717_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__7));
lean_inc_ref_n(v___x_708_, 3);
v___x_718_ = l_Lean_mkConst(v___x_717_, v___x_708_);
lean_inc_n(v_val_713_, 2);
lean_inc_ref_n(v_type_692_, 3);
v___x_719_ = l_Lean_mkAppB(v___x_718_, v_type_692_, v_val_713_);
v_toCold_720_ = lean_ctor_get(v_a_697_, 0);
v_inheritedTraceOptions_721_ = lean_ctor_get(v_toCold_720_, 11);
v___x_722_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10));
v___x_723_ = l_Lean_mkConst(v___x_722_, v___x_708_);
lean_inc_ref(v___x_719_);
v___x_724_ = l_Lean_mkAppB(v___x_723_, v_type_692_, v___x_719_);
v___x_725_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__12));
v___x_726_ = l_Lean_mkConst(v___x_725_, v___x_708_);
v___x_727_ = l_Lean_mkAppB(v___x_726_, v_type_692_, v_val_713_);
v___x_769_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__60));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1(v___x_769_, v_inheritedTraceOptions_721_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
v___y_855_ = _res.v0;
v___y_856_ = _res.v1;
}
v___x_857_ = lean_unbox(v___y_855_);
lean_dec(v___y_855_);
if (v___x_857_ == 0)
{
v___y_835_ = v_a_693_;
v___y_836_ = v_a_694_;
v___y_837_ = v_a_695_;
v___y_838_ = v_a_696_;
v___y_839_ = v_a_697_;
v___y_840_ = v_a_698_;
goto v___jp_834_;
}
else
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___y_861_; uint8_t v___y_862_; 
v___x_858_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78);
lean_inc_ref(v_type_692_);
v___x_859_ = l_Lean_MessageData_ofExpr(v_type_692_);
v___x_860_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_860_, 0, v___x_858_);
lean_ctor_set(v___x_860_, 1, v___x_859_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(v___x_769_, v___x_860_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
v___y_861_ = _res.v0;
v___y_862_ = _res.v1;
}
if (v___y_862_ == 0)
{
lean_dec(v___y_861_);
v___y_835_ = v_a_693_;
v___y_836_ = v_a_694_;
v___y_837_ = v_a_695_;
v___y_838_ = v_a_696_;
v___y_839_ = v_a_697_;
v___y_840_ = v_a_698_;
goto v___jp_834_;
}
else
{
uint8_t v_tag_863_; 
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec_ref(v___x_719_);
lean_del_object(v___x_715_);
lean_dec(v_val_713_);
lean_dec_ref_known(v___x_708_, 2);
lean_del_object(v___x_704_);
lean_dec(v_val_702_);
lean_dec_ref(v_type_692_);
v_tag_863_ = 1;
struct lean_results_1 _res = {v___y_861_, v_tag_863_};
return _res;
}
}
v___jp_728_:
{
lean_object* v___x_735_; lean_object* v___y_736_; uint8_t v___y_737_; 
v___x_735_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_733_, v___y_734_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
if (v___y_737_ == 0)
{
lean_object* v_rings_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_758_; 
v_rings_738_ = lean_ctor_get(v___y_736_, 1);
v_isSharedCheck_758_ = !lean_is_exclusive(v___y_736_);
if (v_isSharedCheck_758_ == 0)
{
lean_object* v_unused_759_; lean_object* v_unused_760_; lean_object* v_unused_761_; lean_object* v_unused_762_; lean_object* v_unused_763_; lean_object* v_unused_764_; lean_object* v_unused_765_; lean_object* v_unused_766_; lean_object* v_unused_767_; 
v_unused_759_ = lean_ctor_get(v___y_736_, 9);
lean_dec(v_unused_759_);
v_unused_760_ = lean_ctor_get(v___y_736_, 8);
lean_dec(v_unused_760_);
v_unused_761_ = lean_ctor_get(v___y_736_, 7);
lean_dec(v_unused_761_);
v_unused_762_ = lean_ctor_get(v___y_736_, 6);
lean_dec(v_unused_762_);
v_unused_763_ = lean_ctor_get(v___y_736_, 5);
lean_dec(v_unused_763_);
v_unused_764_ = lean_ctor_get(v___y_736_, 4);
lean_dec(v_unused_764_);
v_unused_765_ = lean_ctor_get(v___y_736_, 3);
lean_dec(v_unused_765_);
v_unused_766_ = lean_ctor_get(v___y_736_, 2);
lean_dec(v_unused_766_);
v_unused_767_ = lean_ctor_get(v___y_736_, 0);
lean_dec(v_unused_767_);
v___x_740_ = v___y_736_;
v_isShared_741_ = v_isSharedCheck_758_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_rings_738_);
lean_dec(v___y_736_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_758_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
lean_object* v_inst_x3f_742_; uint8_t v_symbolic_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_747_; 
v_inst_x3f_742_ = lean_ctor_get(v___y_732_, 0);
lean_inc(v_inst_x3f_742_);
v_symbolic_743_ = lean_ctor_get_uint8(v___y_732_, sizeof(void*)*1);
lean_dec_ref(v___y_732_);
v___x_744_ = lean_array_get_size(v_rings_738_);
lean_dec_ref(v_rings_738_);
v___x_745_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v___x_745_, 0, v___x_744_);
lean_ctor_set(v___x_745_, 1, v_type_692_);
lean_ctor_set(v___x_745_, 2, v_val_702_);
lean_ctor_set(v___x_745_, 3, v___x_719_);
lean_ctor_set(v___x_745_, 4, v___x_724_);
lean_ctor_set(v___x_745_, 5, v_inst_x3f_742_);
lean_ctor_set(v___x_745_, 6, v___x_735_);
lean_ctor_set(v___x_745_, 7, v___x_735_);
lean_ctor_set(v___x_745_, 8, v___x_735_);
lean_ctor_set(v___x_745_, 9, v___x_735_);
lean_ctor_set(v___x_745_, 10, v___x_735_);
lean_ctor_set(v___x_745_, 11, v___x_735_);
lean_ctor_set(v___x_745_, 12, v___x_735_);
lean_ctor_set(v___x_745_, 13, v___x_735_);
lean_ctor_set(v___x_745_, 14, v___x_735_);
lean_ctor_set(v___x_745_, 15, v___x_735_);
lean_ctor_set_uint8(v___x_745_, sizeof(void*)*16, v_symbolic_743_);
if (v_isShared_741_ == 0)
{
lean_ctor_set(v___x_740_, 9, v___y_730_);
lean_ctor_set(v___x_740_, 8, v___y_729_);
lean_ctor_set(v___x_740_, 7, v___y_731_);
lean_ctor_set(v___x_740_, 6, v_val_713_);
lean_ctor_set(v___x_740_, 5, v___x_727_);
lean_ctor_set(v___x_740_, 4, v___x_735_);
lean_ctor_set(v___x_740_, 3, v___x_735_);
lean_ctor_set(v___x_740_, 2, v___x_735_);
lean_ctor_set(v___x_740_, 1, v___x_735_);
lean_ctor_set(v___x_740_, 0, v___x_745_);
v___x_747_ = v___x_740_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v___x_745_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v___x_735_);
lean_ctor_set(v_reuseFailAlloc_757_, 2, v___x_735_);
lean_ctor_set(v_reuseFailAlloc_757_, 3, v___x_735_);
lean_ctor_set(v_reuseFailAlloc_757_, 4, v___x_735_);
lean_ctor_set(v_reuseFailAlloc_757_, 5, v___x_727_);
lean_ctor_set(v_reuseFailAlloc_757_, 6, v_val_713_);
lean_ctor_set(v_reuseFailAlloc_757_, 7, v___y_731_);
lean_ctor_set(v_reuseFailAlloc_757_, 8, v___y_729_);
lean_ctor_set(v_reuseFailAlloc_757_, 9, v___y_730_);
v___x_747_ = v_reuseFailAlloc_757_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
lean_object* v___f_748_; lean_object* v___x_749_; lean_object* v___y_750_; uint8_t v___y_751_; 
v___f_748_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__0), 2, 1);
lean_closure_set(v___f_748_, 0, v___x_747_);
v___x_749_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_749_, v___f_748_, v___y_733_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
if (v___y_751_ == 0)
{
lean_object* v___x_753_; 
lean_dec(v___y_750_);
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 0, v___x_744_);
v___x_753_ = v___x_715_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v___x_744_);
v___x_753_ = v_reuseFailAlloc_755_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
uint8_t v_tag_754_; 
v_tag_754_ = 0;
struct lean_results_1 _res = {v___x_753_, v_tag_754_};
return _res;
}
}
else
{
uint8_t v_tag_756_; 
lean_del_object(v___x_715_);
v_tag_756_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_756_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_768_; 
lean_dec_ref(v___y_732_);
lean_dec(v___y_731_);
lean_dec(v___y_730_);
lean_dec(v___y_729_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec_ref(v___x_719_);
lean_del_object(v___x_715_);
lean_dec(v_val_713_);
lean_dec(v_val_702_);
lean_dec_ref(v_type_692_);
v_tag_768_ = 1;
struct lean_results_1 _res = {v___y_736_, v_tag_768_};
return _res;
}
}
v___jp_770_:
{
lean_object* v___x_783_; 
lean_inc_ref(v___y_781_);
if (v_isShared_705_ == 0)
{
lean_ctor_set_tag(v___x_704_, 3);
lean_ctor_set(v___x_704_, 0, v___y_781_);
v___x_783_ = v___x_704_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___y_781_);
v___x_783_ = v_reuseFailAlloc_789_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___y_786_; uint8_t v___y_787_; 
v___x_784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_784_, 0, v___x_783_);
lean_inc_ref(v___y_778_);
v___x_785_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_785_, 0, v___y_778_);
lean_ctor_set(v___x_785_, 1, v___x_784_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(v___x_769_, v___x_785_, v___y_773_, v___y_775_, v___y_774_, v___y_777_);
v___y_786_ = _res.v0;
v___y_787_ = _res.v1;
}
if (v___y_787_ == 0)
{
lean_dec(v___y_786_);
v___y_729_ = v___y_771_;
v___y_730_ = v___y_772_;
v___y_731_ = v___y_776_;
v___y_732_ = v___y_780_;
v___y_733_ = v___y_779_;
v___y_734_ = v___y_774_;
goto v___jp_728_;
}
else
{
uint8_t v_tag_788_; 
lean_dec_ref(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_771_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec_ref(v___x_719_);
lean_del_object(v___x_715_);
lean_dec(v_val_713_);
lean_dec(v_val_702_);
lean_dec_ref(v_type_692_);
v_tag_788_ = 1;
struct lean_results_1 _res = {v___y_786_, v_tag_788_};
return _res;
}
}
}
v___jp_790_:
{
lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___y_802_; uint8_t v___y_803_; 
v___x_799_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__1));
v___x_800_ = l_Lean_mkConst(v___x_799_, v___x_708_);
lean_inc_ref(v_type_692_);
v___x_801_ = l_Lean_Expr_app___override(v___x_800_, v_type_692_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_801_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_);
v___y_802_ = _res.v0;
v___y_803_ = _res.v1;
}
if (v___y_803_ == 0)
{
lean_object* v___y_804_; uint8_t v___y_805_; 
lean_inc_ref(v_type_692_);
lean_inc(v_val_702_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getPowIdentityInst_x3f(v_val_702_, v_type_692_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_);
v___y_804_ = _res.v0;
v___y_805_ = _res.v1;
}
if (v___y_805_ == 0)
{
lean_object* v_toCold_806_; lean_object* v_options_807_; uint8_t v_hasTrace_808_; 
v_toCold_806_ = lean_ctor_get(v___y_797_, 0);
v_options_807_ = lean_ctor_get(v_toCold_806_, 2);
v_hasTrace_808_ = lean_ctor_get_uint8(v_options_807_, sizeof(void*)*1);
if (v_hasTrace_808_ == 0)
{
lean_del_object(v___x_704_);
v___y_729_ = v___y_802_;
v___y_730_ = v___y_804_;
v___y_731_ = v___y_791_;
v___y_732_ = v___y_792_;
v___y_733_ = v___y_794_;
v___y_734_ = v___y_797_;
goto v___jp_728_;
}
else
{
lean_object* v_inheritedTraceOptions_809_; lean_object* v___x_810_; uint8_t v___x_811_; 
v_inheritedTraceOptions_809_ = lean_ctor_get(v_toCold_806_, 11);
v___x_810_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61);
v___x_811_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_809_, v_options_807_, v___x_810_);
if (v___x_811_ == 0)
{
lean_del_object(v___x_704_);
v___y_729_ = v___y_802_;
v___y_730_ = v___y_804_;
v___y_731_ = v___y_791_;
v___y_732_ = v___y_792_;
v___y_733_ = v___y_794_;
v___y_734_ = v___y_797_;
goto v___jp_728_;
}
else
{
lean_object* v___x_812_; 
v___x_812_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__3, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___closed__3);
if (!lean_is_scalar(v___y_804_))
{
lean_object* v___x_814_; 
v___x_814_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__67));
v___y_771_ = v___y_802_;
v___y_772_ = v___y_804_;
v___y_773_ = v___y_795_;
v___y_774_ = v___y_797_;
v___y_775_ = v___y_796_;
v___y_776_ = v___y_791_;
v___y_777_ = v___y_798_;
v___y_778_ = v___x_812_;
v___y_779_ = v___y_794_;
v___y_780_ = v___y_792_;
v___y_781_ = v___x_814_;
goto v___jp_770_;
}
else
{
lean_object* v___x_813_; 
v___x_813_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__66));
v___y_771_ = v___y_802_;
v___y_772_ = v___y_804_;
v___y_773_ = v___y_795_;
v___y_774_ = v___y_797_;
v___y_775_ = v___y_796_;
v___y_776_ = v___y_791_;
v___y_777_ = v___y_798_;
v___y_778_ = v___x_812_;
v___y_779_ = v___y_794_;
v___y_780_ = v___y_792_;
v___y_781_ = v___x_813_;
goto v___jp_770_;
}
}
}
}
else
{
uint8_t v_tag_815_; 
lean_dec(v___y_802_);
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec_ref(v___x_719_);
lean_del_object(v___x_715_);
lean_dec(v_val_713_);
lean_del_object(v___x_704_);
lean_dec(v_val_702_);
lean_dec_ref(v_type_692_);
v_tag_815_ = 1;
struct lean_results_1 _res = {v___y_804_, v_tag_815_};
return _res;
}
}
else
{
uint8_t v_tag_816_; 
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec_ref(v___x_719_);
lean_del_object(v___x_715_);
lean_dec(v_val_713_);
lean_del_object(v___x_704_);
lean_dec(v_val_702_);
lean_dec_ref(v_type_692_);
v_tag_816_ = 1;
struct lean_results_1 _res = {v___y_802_, v_tag_816_};
return _res;
}
}
v___jp_817_:
{
lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___y_831_; uint8_t v___y_832_; 
lean_inc_ref(v___y_827_);
v___x_828_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_828_, 0, v___y_827_);
v___x_829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
lean_inc_ref(v___y_822_);
v___x_830_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_830_, 0, v___y_822_);
lean_ctor_set(v___x_830_, 1, v___x_829_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(v___x_769_, v___x_830_, v___y_821_, v___y_826_, v___y_819_, v___y_818_);
v___y_831_ = _res.v0;
v___y_832_ = _res.v1;
}
if (v___y_832_ == 0)
{
lean_dec(v___y_831_);
v___y_791_ = v___y_820_;
v___y_792_ = v___y_824_;
v___y_793_ = v___y_825_;
v___y_794_ = v___y_823_;
v___y_795_ = v___y_821_;
v___y_796_ = v___y_826_;
v___y_797_ = v___y_819_;
v___y_798_ = v___y_818_;
goto v___jp_790_;
}
else
{
uint8_t v_tag_833_; 
lean_dec_ref(v___y_824_);
lean_dec(v___y_820_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec_ref(v___x_719_);
lean_del_object(v___x_715_);
lean_dec(v_val_713_);
lean_dec_ref_known(v___x_708_, 2);
lean_del_object(v___x_704_);
lean_dec(v_val_702_);
lean_dec_ref(v_type_692_);
v_tag_833_ = 1;
struct lean_results_1 _res = {v___y_831_, v_tag_833_};
return _res;
}
}
v___jp_834_:
{
lean_object* v___y_841_; uint8_t v___y_842_; 
lean_inc_ref(v___x_724_);
lean_inc_ref(v_type_692_);
lean_inc(v_val_702_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getCharInfo(v_val_702_, v_type_692_, v___x_724_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_);
v___y_841_ = _res.v0;
v___y_842_ = _res.v1;
}
if (v___y_842_ == 0)
{
lean_object* v___y_843_; uint8_t v___y_844_; 
lean_inc_ref(v_type_692_);
lean_inc(v_val_702_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getNoZeroDivInst_x3f___redArg(v_val_702_, v_type_692_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_);
v___y_843_ = _res.v0;
v___y_844_ = _res.v1;
}
if (v___y_844_ == 0)
{
lean_object* v_toCold_845_; lean_object* v_inheritedTraceOptions_846_; lean_object* v___y_847_; uint8_t v___y_848_; uint8_t v___x_849_; 
v_toCold_845_ = lean_ctor_get(v___y_839_, 0);
v_inheritedTraceOptions_846_ = lean_ctor_get(v_toCold_845_, 11);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___lam__1(v___x_769_, v_inheritedTraceOptions_846_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_);
v___y_847_ = _res.v0;
v___y_848_ = _res.v1;
}
v___x_849_ = lean_unbox(v___y_847_);
lean_dec(v___y_847_);
if (v___x_849_ == 0)
{
v___y_791_ = v___y_843_;
v___y_792_ = v___y_841_;
v___y_793_ = v___y_835_;
v___y_794_ = v___y_836_;
v___y_795_ = v___y_837_;
v___y_796_ = v___y_838_;
v___y_797_ = v___y_839_;
v___y_798_ = v___y_840_;
goto v___jp_790_;
}
else
{
lean_object* v___x_850_; 
v___x_850_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__65, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__65_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__65);
if (!lean_is_scalar(v___y_843_))
{
lean_object* v___x_852_; 
v___x_852_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__67));
v___y_818_ = v___y_840_;
v___y_819_ = v___y_839_;
v___y_820_ = v___y_843_;
v___y_821_ = v___y_837_;
v___y_822_ = v___x_850_;
v___y_823_ = v___y_836_;
v___y_824_ = v___y_841_;
v___y_825_ = v___y_835_;
v___y_826_ = v___y_838_;
v___y_827_ = v___x_852_;
goto v___jp_817_;
}
else
{
lean_object* v___x_851_; 
v___x_851_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__66));
v___y_818_ = v___y_840_;
v___y_819_ = v___y_839_;
v___y_820_ = v___y_843_;
v___y_821_ = v___y_837_;
v___y_822_ = v___x_850_;
v___y_823_ = v___y_836_;
v___y_824_ = v___y_841_;
v___y_825_ = v___y_835_;
v___y_826_ = v___y_838_;
v___y_827_ = v___x_851_;
goto v___jp_817_;
}
}
}
else
{
uint8_t v_tag_853_; 
lean_dec(v___y_841_);
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec_ref(v___x_719_);
lean_del_object(v___x_715_);
lean_dec(v_val_713_);
lean_dec_ref_known(v___x_708_, 2);
lean_del_object(v___x_704_);
lean_dec(v_val_702_);
lean_dec_ref(v_type_692_);
v_tag_853_ = 1;
struct lean_results_1 _res = {v___y_843_, v_tag_853_};
return _res;
}
}
else
{
uint8_t v_tag_854_; 
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_724_);
lean_dec_ref(v___x_719_);
lean_del_object(v___x_715_);
lean_dec(v_val_713_);
lean_dec_ref_known(v___x_708_, 2);
lean_del_object(v___x_704_);
lean_dec(v_val_702_);
lean_dec_ref(v_type_692_);
v_tag_854_ = 1;
struct lean_results_1 _res = {v___y_841_, v_tag_854_};
return _res;
}
}
}
}
else
{
lean_object* v___x_865_; uint8_t v_tag_866_; 
lean_dec(v___y_711_);
lean_dec_ref_known(v___x_708_, 2);
lean_del_object(v___x_704_);
lean_dec(v_val_702_);
lean_dec_ref(v_type_692_);
v___x_865_ = lean_box(0);
v_tag_866_ = 0;
struct lean_results_1 _res = {v___x_865_, v_tag_866_};
return _res;
}
}
else
{
uint8_t v_tag_867_; 
lean_dec_ref_known(v___x_708_, 2);
lean_del_object(v___x_704_);
lean_dec(v_val_702_);
lean_dec_ref(v_type_692_);
v_tag_867_ = 1;
struct lean_results_1 _res = {v___y_711_, v_tag_867_};
return _res;
}
}
}
else
{
lean_object* v___x_869_; uint8_t v_tag_870_; 
lean_dec(v___y_700_);
lean_dec_ref(v_type_692_);
v___x_869_ = lean_box(0);
v_tag_870_ = 0;
struct lean_results_1 _res = {v___x_869_, v_tag_870_};
return _res;
}
}
else
{
uint8_t v_tag_871_; 
lean_dec_ref(v_type_692_);
v_tag_871_ = 1;
struct lean_results_1 _res = {v___y_700_, v_tag_871_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f___boxed(lean_object* v_type_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_){
_start:
{
lean_object* v_res_880_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f(v_type_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_);
v_res_880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_880_, 0, _res.v0);
}
lean_dec(v_a_878_);
lean_dec_ref(v_a_877_);
lean_dec(v_a_876_);
lean_dec_ref(v_a_875_);
lean_dec(v_a_874_);
lean_dec_ref(v_a_873_);
return v_res_880_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f(lean_object* v_type_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_){
_start:
{
lean_object* v___x_901_; uint8_t v___x_902_; 
v___x_901_ = l_Lean_Expr_cleanupAnnotations(v_type_893_);
v___x_902_ = l_Lean_Expr_isApp(v___x_901_);
if (v___x_902_ == 0)
{
lean_dec_ref(v___x_901_);
return l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f(v_type_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_);
}
else
{
lean_object* v___x_905_; uint8_t v___x_906_; 
v___x_905_ = l_Lean_Expr_appFnCleanup___redArg(v___x_901_);
v___x_906_ = l_Lean_Expr_isApp(v___x_905_);
if (v___x_906_ == 0)
{
lean_dec_ref(v___x_905_);
lean_dec_ref(v___x_901_);
return l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f(v_type_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_);
}
else
{
lean_object* v___x_909_; lean_object* v___x_910_; uint8_t v___x_911_; 
v___x_909_ = l_Lean_Expr_appFnCleanup___redArg(v___x_905_);
v___x_910_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1));
v___x_911_ = l_Lean_Expr_isConstOf(v___x_909_, v___x_910_);
lean_dec_ref(v___x_909_);
if (v___x_911_ == 0)
{
lean_dec_ref(v___x_905_);
lean_dec_ref(v___x_901_);
return l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f(v_type_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_);
}
else
{
lean_object* v_arg_914_; lean_object* v___x_915_; uint8_t v___x_916_; 
v_arg_914_ = lean_ctor_get(v___x_901_, 1);
lean_inc_ref(v_arg_914_);
lean_dec_ref(v___x_901_);
v___x_915_ = l_Lean_Expr_cleanupAnnotations(v_arg_914_);
v___x_916_ = l_Lean_Expr_isApp(v___x_915_);
if (v___x_916_ == 0)
{
lean_dec_ref(v___x_915_);
lean_dec_ref(v_arg_914_);
lean_dec_ref(v___x_905_);
return l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f(v_type_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_);
}
else
{
lean_object* v___x_919_; uint8_t v___x_920_; 
v___x_919_ = l_Lean_Expr_appFnCleanup___redArg(v___x_915_);
v___x_920_ = l_Lean_Expr_isApp(v___x_919_);
if (v___x_920_ == 0)
{
lean_dec_ref(v___x_919_);
lean_dec_ref(v___x_915_);
lean_dec_ref(v_arg_914_);
lean_dec_ref(v___x_905_);
return l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f(v_type_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_);
}
else
{
lean_object* v___x_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_923_ = l_Lean_Expr_appFnCleanup___redArg(v___x_919_);
lean_dec_ref(v___x_919_);
v___x_924_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2));
v___x_925_ = l_Lean_Expr_isConstOf(v___x_923_, v___x_924_);
lean_dec_ref(v___x_923_);
if (v___x_925_ == 0)
{
lean_dec_ref(v___x_915_);
lean_dec_ref(v_arg_914_);
lean_dec_ref(v___x_905_);
return l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingCore_x3f(v_type_893_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_);
}
else
{
lean_object* v_arg_928_; lean_object* v_arg_929_; 
v_arg_928_ = lean_ctor_get(v___x_905_, 1);
lean_inc_ref(v_arg_928_);
lean_dec_ref(v___x_905_);
v_arg_929_ = lean_ctor_get(v___x_915_, 1);
lean_inc_ref(v_arg_929_);
lean_dec_ref(v___x_915_);
return l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f(v_type_893_, v_arg_928_, v_arg_914_, v_arg_929_, v_a_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_);
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___boxed(lean_object* v_type_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_){
_start:
{
lean_object* v_res_940_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f(v_type_932_, v_a_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_);
v_res_940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_940_, 0, _res.v0);
}
lean_dec(v_a_938_);
lean_dec_ref(v_a_937_);
lean_dec(v_a_936_);
lean_dec_ref(v_a_935_);
lean_dec(v_a_934_);
lean_dec_ref(v_a_933_);
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommRing_x3f___lam__0(lean_object* v___x_941_, lean_object* v_s_942_){
_start:
{
lean_object* v_exp_943_; lean_object* v_rings_944_; lean_object* v_semirings_945_; lean_object* v_ncRings_946_; lean_object* v_ncSemirings_947_; lean_object* v_typeClassify_948_; lean_object* v_orders_949_; lean_object* v_typeOrderClassify_950_; lean_object* v_modules_951_; lean_object* v_typeModuleClassify_952_; lean_object* v___x_954_; uint8_t v_isShared_955_; uint8_t v_isSharedCheck_960_; 
v_exp_943_ = lean_ctor_get(v_s_942_, 0);
v_rings_944_ = lean_ctor_get(v_s_942_, 1);
v_semirings_945_ = lean_ctor_get(v_s_942_, 2);
v_ncRings_946_ = lean_ctor_get(v_s_942_, 3);
v_ncSemirings_947_ = lean_ctor_get(v_s_942_, 4);
v_typeClassify_948_ = lean_ctor_get(v_s_942_, 5);
v_orders_949_ = lean_ctor_get(v_s_942_, 6);
v_typeOrderClassify_950_ = lean_ctor_get(v_s_942_, 7);
v_modules_951_ = lean_ctor_get(v_s_942_, 8);
v_typeModuleClassify_952_ = lean_ctor_get(v_s_942_, 9);
v_isSharedCheck_960_ = !lean_is_exclusive(v_s_942_);
if (v_isSharedCheck_960_ == 0)
{
v___x_954_ = v_s_942_;
v_isShared_955_ = v_isSharedCheck_960_;
goto v_resetjp_953_;
}
else
{
lean_inc(v_typeModuleClassify_952_);
lean_inc(v_modules_951_);
lean_inc(v_typeOrderClassify_950_);
lean_inc(v_orders_949_);
lean_inc(v_typeClassify_948_);
lean_inc(v_ncSemirings_947_);
lean_inc(v_ncRings_946_);
lean_inc(v_semirings_945_);
lean_inc(v_rings_944_);
lean_inc(v_exp_943_);
lean_dec(v_s_942_);
v___x_954_ = lean_box(0);
v_isShared_955_ = v_isSharedCheck_960_;
goto v_resetjp_953_;
}
v_resetjp_953_:
{
lean_object* v___x_956_; lean_object* v___x_958_; 
v___x_956_ = lean_array_push(v_ncRings_946_, v___x_941_);
if (v_isShared_955_ == 0)
{
lean_ctor_set(v___x_954_, 3, v___x_956_);
v___x_958_ = v___x_954_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v_exp_943_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v_rings_944_);
lean_ctor_set(v_reuseFailAlloc_959_, 2, v_semirings_945_);
lean_ctor_set(v_reuseFailAlloc_959_, 3, v___x_956_);
lean_ctor_set(v_reuseFailAlloc_959_, 4, v_ncSemirings_947_);
lean_ctor_set(v_reuseFailAlloc_959_, 5, v_typeClassify_948_);
lean_ctor_set(v_reuseFailAlloc_959_, 6, v_orders_949_);
lean_ctor_set(v_reuseFailAlloc_959_, 7, v_typeOrderClassify_950_);
lean_ctor_set(v_reuseFailAlloc_959_, 8, v_modules_951_);
lean_ctor_set(v_reuseFailAlloc_959_, 9, v_typeModuleClassify_952_);
v___x_958_ = v_reuseFailAlloc_959_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
return v___x_958_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommRing_x3f(lean_object* v_type_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_){
_start:
{
lean_object* v___y_969_; uint8_t v___y_970_; 
lean_inc_ref(v_type_961_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel_x3f(v_type_961_, v_a_964_, v_a_965_, v_a_966_, v_a_967_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
if (v___y_970_ == 0)
{
if (lean_obj_tag(v___y_969_) == 1)
{
lean_object* v_val_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___y_977_; uint8_t v___y_978_; 
v_val_971_ = lean_ctor_get(v___y_969_, 0);
lean_inc_n(v_val_971_, 2);
lean_dec_ref_known(v___y_969_, 1);
v___x_972_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__14));
v___x_973_ = lean_box(0);
v___x_974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_974_, 0, v_val_971_);
lean_ctor_set(v___x_974_, 1, v___x_973_);
lean_inc_ref(v___x_974_);
v___x_975_ = l_Lean_mkConst(v___x_972_, v___x_974_);
lean_inc_ref(v_type_961_);
v___x_976_ = l_Lean_Expr_app___override(v___x_975_, v_type_961_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_976_, v_a_963_, v_a_964_, v_a_965_, v_a_966_, v_a_967_);
v___y_977_ = _res.v0;
v___y_978_ = _res.v1;
}
if (v___y_978_ == 0)
{
if (lean_obj_tag(v___y_977_) == 1)
{
lean_object* v_toCold_979_; lean_object* v_options_980_; lean_object* v_val_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_1027_; 
v_toCold_979_ = lean_ctor_get(v_a_966_, 0);
v_options_980_ = lean_ctor_get(v_toCold_979_, 2);
v_val_981_ = lean_ctor_get(v___y_977_, 0);
v_isSharedCheck_1027_ = !lean_is_exclusive(v___y_977_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_983_ = v___y_977_;
v_isShared_984_ = v_isSharedCheck_1027_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_val_981_);
lean_dec(v___y_977_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_1027_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v_inheritedTraceOptions_985_; uint8_t v_hasTrace_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v___y_993_; lean_object* v___y_994_; lean_object* v___y_995_; lean_object* v___y_996_; 
v_inheritedTraceOptions_985_ = lean_ctor_get(v_toCold_979_, 11);
v_hasTrace_986_ = lean_ctor_get_uint8(v_options_980_, sizeof(void*)*1);
v___x_987_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__10));
v___x_988_ = l_Lean_mkConst(v___x_987_, v___x_974_);
lean_inc(v_val_981_);
lean_inc_ref(v_type_961_);
v___x_989_ = l_Lean_mkAppB(v___x_988_, v_type_961_, v_val_981_);
if (v_hasTrace_986_ == 0)
{
v___y_991_ = v_a_962_;
v___y_992_ = v_a_963_;
v___y_993_ = v_a_964_;
v___y_994_ = v_a_965_;
v___y_995_ = v_a_966_;
v___y_996_ = v_a_967_;
goto v___jp_990_;
}
else
{
lean_object* v___x_1018_; lean_object* v___x_1019_; uint8_t v___x_1020_; 
v___x_1018_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__60));
v___x_1019_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__61);
v___x_1020_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_985_, v_options_980_, v___x_1019_);
if (v___x_1020_ == 0)
{
v___y_991_ = v_a_962_;
v___y_992_ = v_a_963_;
v___y_993_ = v_a_964_;
v___y_994_ = v_a_965_;
v___y_995_ = v_a_966_;
v___y_996_ = v_a_967_;
goto v___jp_990_;
}
else
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___y_1024_; uint8_t v___y_1025_; 
v___x_1021_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__78);
lean_inc_ref(v_type_961_);
v___x_1022_ = l_Lean_MessageData_ofExpr(v_type_961_);
v___x_1023_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1021_);
lean_ctor_set(v___x_1023_, 1, v___x_1022_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f_spec__0___redArg(v___x_1018_, v___x_1023_, v_a_964_, v_a_965_, v_a_966_, v_a_967_);
v___y_1024_ = _res.v0;
v___y_1025_ = _res.v1;
}
if (v___y_1025_ == 0)
{
lean_dec(v___y_1024_);
v___y_991_ = v_a_962_;
v___y_992_ = v_a_963_;
v___y_993_ = v_a_964_;
v___y_994_ = v_a_965_;
v___y_995_ = v_a_966_;
v___y_996_ = v_a_967_;
goto v___jp_990_;
}
else
{
uint8_t v_tag_1026_; 
lean_dec_ref(v___x_989_);
lean_del_object(v___x_983_);
lean_dec(v_val_981_);
lean_dec(v_val_971_);
lean_dec_ref(v_type_961_);
v_tag_1026_ = 1;
struct lean_results_1 _res = {v___y_1024_, v_tag_1026_};
return _res;
}
}
}
v___jp_990_:
{
lean_object* v___y_997_; uint8_t v___y_998_; 
lean_inc_ref(v___x_989_);
lean_inc_ref(v_type_961_);
lean_inc(v_val_971_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getCharInfo(v_val_971_, v_type_961_, v___x_989_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
v___y_997_ = _res.v0;
v___y_998_ = _res.v1;
}
if (v___y_998_ == 0)
{
lean_object* v___y_999_; uint8_t v___y_1000_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_992_, v___y_995_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
if (v___y_1000_ == 0)
{
lean_object* v_ncRings_1001_; lean_object* v_inst_x3f_1002_; uint8_t v_symbolic_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___f_1007_; lean_object* v___x_1008_; lean_object* v___y_1009_; uint8_t v___y_1010_; 
v_ncRings_1001_ = lean_ctor_get(v___y_999_, 3);
lean_inc_ref(v_ncRings_1001_);
lean_dec(v___y_999_);
v_inst_x3f_1002_ = lean_ctor_get(v___y_997_, 0);
lean_inc(v_inst_x3f_1002_);
v_symbolic_1003_ = lean_ctor_get_uint8(v___y_997_, sizeof(void*)*1);
lean_dec(v___y_997_);
v___x_1004_ = lean_array_get_size(v_ncRings_1001_);
lean_dec_ref(v_ncRings_1001_);
v___x_1005_ = lean_box(0);
v___x_1006_ = lean_alloc_ctor(0, 16, 1);
lean_ctor_set(v___x_1006_, 0, v___x_1004_);
lean_ctor_set(v___x_1006_, 1, v_type_961_);
lean_ctor_set(v___x_1006_, 2, v_val_971_);
lean_ctor_set(v___x_1006_, 3, v_val_981_);
lean_ctor_set(v___x_1006_, 4, v___x_989_);
lean_ctor_set(v___x_1006_, 5, v_inst_x3f_1002_);
lean_ctor_set(v___x_1006_, 6, v___x_1005_);
lean_ctor_set(v___x_1006_, 7, v___x_1005_);
lean_ctor_set(v___x_1006_, 8, v___x_1005_);
lean_ctor_set(v___x_1006_, 9, v___x_1005_);
lean_ctor_set(v___x_1006_, 10, v___x_1005_);
lean_ctor_set(v___x_1006_, 11, v___x_1005_);
lean_ctor_set(v___x_1006_, 12, v___x_1005_);
lean_ctor_set(v___x_1006_, 13, v___x_1005_);
lean_ctor_set(v___x_1006_, 14, v___x_1005_);
lean_ctor_set(v___x_1006_, 15, v___x_1005_);
lean_ctor_set_uint8(v___x_1006_, sizeof(void*)*16, v_symbolic_1003_);
v___f_1007_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommRing_x3f___lam__0), 2, 1);
lean_closure_set(v___f_1007_, 0, v___x_1006_);
v___x_1008_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_1008_, v___f_1007_, v___y_992_);
v___y_1009_ = _res.v0;
v___y_1010_ = _res.v1;
}
if (v___y_1010_ == 0)
{
lean_object* v___x_1012_; 
lean_dec(v___y_1009_);
if (v_isShared_984_ == 0)
{
lean_ctor_set(v___x_983_, 0, v___x_1004_);
v___x_1012_ = v___x_983_;
goto v_reusejp_1011_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v___x_1004_);
v___x_1012_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1011_;
}
v_reusejp_1011_:
{
uint8_t v_tag_1013_; 
v_tag_1013_ = 0;
struct lean_results_1 _res = {v___x_1012_, v_tag_1013_};
return _res;
}
}
else
{
uint8_t v_tag_1015_; 
lean_del_object(v___x_983_);
v_tag_1015_ = 1;
struct lean_results_1 _res = {v___y_1009_, v_tag_1015_};
return _res;
}
}
else
{
uint8_t v_tag_1016_; 
lean_dec(v___y_997_);
lean_dec_ref(v___x_989_);
lean_del_object(v___x_983_);
lean_dec(v_val_981_);
lean_dec(v_val_971_);
lean_dec_ref(v_type_961_);
v_tag_1016_ = 1;
struct lean_results_1 _res = {v___y_999_, v_tag_1016_};
return _res;
}
}
else
{
uint8_t v_tag_1017_; 
lean_dec_ref(v___x_989_);
lean_del_object(v___x_983_);
lean_dec(v_val_981_);
lean_dec(v_val_971_);
lean_dec_ref(v_type_961_);
v_tag_1017_ = 1;
struct lean_results_1 _res = {v___y_997_, v_tag_1017_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1028_; uint8_t v_tag_1029_; 
lean_dec(v___y_977_);
lean_dec_ref_known(v___x_974_, 2);
lean_dec(v_val_971_);
lean_dec_ref(v_type_961_);
v___x_1028_ = lean_box(0);
v_tag_1029_ = 0;
struct lean_results_1 _res = {v___x_1028_, v_tag_1029_};
return _res;
}
}
else
{
uint8_t v_tag_1030_; 
lean_dec_ref_known(v___x_974_, 2);
lean_dec(v_val_971_);
lean_dec_ref(v_type_961_);
v_tag_1030_ = 1;
struct lean_results_1 _res = {v___y_977_, v_tag_1030_};
return _res;
}
}
else
{
lean_object* v___x_1031_; uint8_t v_tag_1032_; 
lean_dec(v___y_969_);
lean_dec_ref(v_type_961_);
v___x_1031_ = lean_box(0);
v_tag_1032_ = 0;
struct lean_results_1 _res = {v___x_1031_, v_tag_1032_};
return _res;
}
}
else
{
uint8_t v_tag_1033_; 
lean_dec_ref(v_type_961_);
v_tag_1033_ = 1;
struct lean_results_1 _res = {v___y_969_, v_tag_1033_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommRing_x3f___boxed(lean_object* v_type_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_){
_start:
{
lean_object* v_res_1042_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommRing_x3f(v_type_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_, v_a_1039_, v_a_1040_);
v_res_1042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1042_, 0, _res.v0);
}
lean_dec(v_a_1040_);
lean_dec_ref(v_a_1039_);
lean_dec(v_a_1038_);
lean_dec_ref(v_a_1037_);
lean_dec(v_a_1036_);
lean_dec_ref(v_a_1035_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_1043_, lean_object* v_x_1044_, lean_object* v_x_1045_, lean_object* v_x_1046_){
_start:
{
lean_object* v_ks_1047_; lean_object* v_vs_1048_; lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1074_; 
v_ks_1047_ = lean_ctor_get(v_x_1043_, 0);
v_vs_1048_ = lean_ctor_get(v_x_1043_, 1);
v_isSharedCheck_1074_ = !lean_is_exclusive(v_x_1043_);
if (v_isSharedCheck_1074_ == 0)
{
v___x_1050_ = v_x_1043_;
v_isShared_1051_ = v_isSharedCheck_1074_;
goto v_resetjp_1049_;
}
else
{
lean_inc(v_vs_1048_);
lean_inc(v_ks_1047_);
lean_dec(v_x_1043_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1074_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
lean_object* v___x_1052_; uint8_t v___x_1053_; 
v___x_1052_ = lean_array_get_size(v_ks_1047_);
v___x_1053_ = lean_nat_dec_lt(v_x_1044_, v___x_1052_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1057_; 
lean_dec(v_x_1044_);
v___x_1054_ = lean_array_push(v_ks_1047_, v_x_1045_);
v___x_1055_ = lean_array_push(v_vs_1048_, v_x_1046_);
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 1, v___x_1055_);
lean_ctor_set(v___x_1050_, 0, v___x_1054_);
v___x_1057_ = v___x_1050_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v___x_1054_);
lean_ctor_set(v_reuseFailAlloc_1058_, 1, v___x_1055_);
v___x_1057_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
return v___x_1057_;
}
}
else
{
lean_object* v_k_x27_1059_; size_t v___x_1060_; size_t v___x_1061_; uint8_t v___x_1062_; 
v_k_x27_1059_ = lean_array_fget_borrowed(v_ks_1047_, v_x_1044_);
v___x_1060_ = lean_ptr_addr(v_x_1045_);
v___x_1061_ = lean_ptr_addr(v_k_x27_1059_);
v___x_1062_ = lean_usize_dec_eq(v___x_1060_, v___x_1061_);
if (v___x_1062_ == 0)
{
lean_object* v___x_1064_; 
if (v_isShared_1051_ == 0)
{
v___x_1064_ = v___x_1050_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_ks_1047_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v_vs_1048_);
v___x_1064_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = lean_unsigned_to_nat(1u);
v___x_1066_ = lean_nat_add(v_x_1044_, v___x_1065_);
lean_dec(v_x_1044_);
v_x_1043_ = v___x_1064_;
v_x_1044_ = v___x_1066_;
goto _start;
}
}
else
{
lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1072_; 
v___x_1069_ = lean_array_fset(v_ks_1047_, v_x_1044_, v_x_1045_);
v___x_1070_ = lean_array_fset(v_vs_1048_, v_x_1044_, v_x_1046_);
lean_dec(v_x_1044_);
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 1, v___x_1070_);
lean_ctor_set(v___x_1050_, 0, v___x_1069_);
v___x_1072_ = v___x_1050_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v___x_1069_);
lean_ctor_set(v_reuseFailAlloc_1073_, 1, v___x_1070_);
v___x_1072_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
return v___x_1072_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4___redArg(lean_object* v_n_1075_, lean_object* v_k_1076_, lean_object* v_v_1077_){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1078_ = lean_unsigned_to_nat(0u);
v___x_1079_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_n_1075_, v___x_1078_, v_k_1076_, v_v_1077_);
return v___x_1079_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1080_; 
v___x_1080_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg(lean_object* v_x_1081_, size_t v_x_1082_, size_t v_x_1083_, lean_object* v_x_1084_, lean_object* v_x_1085_){
_start:
{
if (lean_ptr_tag(v_x_1081_) == 0)
{
lean_object* v_es_1086_; size_t v___x_1087_; size_t v___x_1088_; lean_object* v_j_1089_; lean_object* v___x_1090_; uint8_t v___x_1091_; 
v_es_1086_ = lean_ctor_get(v_x_1081_, 0);
v___x_1087_ = ((size_t)31ULL);
v___x_1088_ = lean_usize_land(v_x_1082_, v___x_1087_);
v_j_1089_ = lean_usize_to_nat(v___x_1088_);
v___x_1090_ = lean_array_get_size(v_es_1086_);
v___x_1091_ = lean_nat_dec_lt(v_j_1089_, v___x_1090_);
if (v___x_1091_ == 0)
{
lean_dec(v_j_1089_);
lean_dec(v_x_1085_);
lean_dec_ref(v_x_1084_);
return v_x_1081_;
}
else
{
lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1133_; 
lean_inc_ref(v_es_1086_);
v_isSharedCheck_1133_ = !lean_is_exclusive(v_x_1081_);
if (v_isSharedCheck_1133_ == 0)
{
lean_object* v_unused_1134_; 
v_unused_1134_ = lean_ctor_get(v_x_1081_, 0);
lean_dec(v_unused_1134_);
v___x_1093_ = v_x_1081_;
v_isShared_1094_ = v_isSharedCheck_1133_;
goto v_resetjp_1092_;
}
else
{
lean_dec(v_x_1081_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1133_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v_xs_1095_; lean_object* v_v_1096_; lean_object* v___x_1097_; lean_object* v_xs_x27_1098_; lean_object* v___y_1100_; 
v_xs_1095_ = lean_ensure_exclusive_array(v_es_1086_);
v_v_1096_ = lean_array_fget_borrowed(v_xs_1095_, v_j_1089_);
v___x_1097_ = lean_box(0);
v_xs_x27_1098_ = lean_array_fset_exclusive_no_dec(v_xs_1095_, v_j_1089_, v___x_1097_);
switch(lean_obj_tag(v_v_1096_))
{
case 0:
{
lean_object* v_key_1105_; lean_object* v_val_1106_; lean_object* v___x_1108_; uint8_t v_isShared_1109_; uint8_t v_isSharedCheck_1118_; 
v_key_1105_ = lean_ctor_get(v_v_1096_, 0);
v_val_1106_ = lean_ctor_get(v_v_1096_, 1);
v_isSharedCheck_1118_ = !lean_is_exclusive(v_v_1096_);
if (v_isSharedCheck_1118_ == 0)
{
v___x_1108_ = v_v_1096_;
v_isShared_1109_ = v_isSharedCheck_1118_;
goto v_resetjp_1107_;
}
else
{
lean_inc(v_val_1106_);
lean_inc(v_key_1105_);
lean_dec(v_v_1096_);
v___x_1108_ = lean_box(0);
v_isShared_1109_ = v_isSharedCheck_1118_;
goto v_resetjp_1107_;
}
v_resetjp_1107_:
{
size_t v___x_1110_; size_t v___x_1111_; uint8_t v___x_1112_; 
v___x_1110_ = lean_ptr_addr(v_x_1084_);
v___x_1111_ = lean_ptr_addr(v_key_1105_);
v___x_1112_ = lean_usize_dec_eq(v___x_1110_, v___x_1111_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
lean_del_object(v___x_1108_);
v___x_1113_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1105_, v_val_1106_, v_x_1084_, v_x_1085_);
v___x_1114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1114_, 0, v___x_1113_);
v___y_1100_ = v___x_1114_;
goto v___jp_1099_;
}
else
{
lean_object* v___x_1116_; 
lean_dec(v_val_1106_);
lean_dec(v_key_1105_);
if (v_isShared_1109_ == 0)
{
lean_ctor_set(v___x_1108_, 1, v_x_1085_);
lean_ctor_set(v___x_1108_, 0, v_x_1084_);
v___x_1116_ = v___x_1108_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1117_; 
v_reuseFailAlloc_1117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1117_, 0, v_x_1084_);
lean_ctor_set(v_reuseFailAlloc_1117_, 1, v_x_1085_);
v___x_1116_ = v_reuseFailAlloc_1117_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
v___y_1100_ = v___x_1116_;
goto v___jp_1099_;
}
}
}
}
case 1:
{
lean_object* v_node_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1131_; 
v_node_1119_ = lean_ctor_get(v_v_1096_, 0);
v_isSharedCheck_1131_ = !lean_is_exclusive(v_v_1096_);
if (v_isSharedCheck_1131_ == 0)
{
v___x_1121_ = v_v_1096_;
v_isShared_1122_ = v_isSharedCheck_1131_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_node_1119_);
lean_dec(v_v_1096_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1131_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
size_t v___x_1123_; size_t v___x_1124_; size_t v___x_1125_; size_t v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1129_; 
v___x_1123_ = ((size_t)5ULL);
v___x_1124_ = lean_usize_shift_right(v_x_1082_, v___x_1123_);
v___x_1125_ = ((size_t)1ULL);
v___x_1126_ = lean_usize_add(v_x_1083_, v___x_1125_);
v___x_1127_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg(v_node_1119_, v___x_1124_, v___x_1126_, v_x_1084_, v_x_1085_);
if (v_isShared_1122_ == 0)
{
lean_ctor_set(v___x_1121_, 0, v___x_1127_);
v___x_1129_ = v___x_1121_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v___x_1127_);
v___x_1129_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
v___y_1100_ = v___x_1129_;
goto v___jp_1099_;
}
}
}
case 2:
{
lean_object* v___x_1132_; 
v___x_1132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1132_, 0, v_x_1084_);
lean_ctor_set(v___x_1132_, 1, v_x_1085_);
v___y_1100_ = v___x_1132_;
goto v___jp_1099_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1099_:
{
lean_object* v___x_1101_; lean_object* v___x_1103_; 
v___x_1101_ = lean_array_fset(v_xs_x27_1098_, v_j_1089_, v___y_1100_);
lean_dec(v_j_1089_);
if (v_isShared_1094_ == 0)
{
lean_ctor_set(v___x_1093_, 0, v___x_1101_);
v___x_1103_ = v___x_1093_;
goto v_reusejp_1102_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v___x_1101_);
v___x_1103_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1102_;
}
v_reusejp_1102_:
{
return v___x_1103_;
}
}
}
}
}
else
{
lean_object* v_ks_1135_; lean_object* v_vs_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1154_; 
v_ks_1135_ = lean_ctor_get(v_x_1081_, 0);
v_vs_1136_ = lean_ctor_get(v_x_1081_, 1);
v_isSharedCheck_1154_ = !lean_is_exclusive(v_x_1081_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1138_ = v_x_1081_;
v_isShared_1139_ = v_isSharedCheck_1154_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_vs_1136_);
lean_inc(v_ks_1135_);
lean_dec(v_x_1081_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1154_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v___x_1141_; 
if (v_isShared_1139_ == 0)
{
v___x_1141_ = v___x_1138_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v_ks_1135_);
lean_ctor_set(v_reuseFailAlloc_1153_, 1, v_vs_1136_);
v___x_1141_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
lean_object* v_newNode_1142_; size_t v___x_1143_; uint8_t v___x_1144_; 
v_newNode_1142_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4___redArg(v___x_1141_, v_x_1084_, v_x_1085_);
v___x_1143_ = ((size_t)7ULL);
v___x_1144_ = lean_usize_dec_le(v___x_1143_, v_x_1083_);
if (v___x_1144_ == 0)
{
lean_object* v___x_1145_; lean_object* v___x_1146_; uint8_t v___x_1147_; 
v___x_1145_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1142_);
v___x_1146_ = lean_unsigned_to_nat(4u);
v___x_1147_ = lean_nat_dec_lt(v___x_1145_, v___x_1146_);
lean_dec(v___x_1145_);
if (v___x_1147_ == 0)
{
lean_object* v_ks_1148_; lean_object* v_vs_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; 
v_ks_1148_ = lean_ctor_get(v_newNode_1142_, 0);
lean_inc_ref(v_ks_1148_);
v_vs_1149_ = lean_ctor_get(v_newNode_1142_, 1);
lean_inc_ref(v_vs_1149_);
lean_dec_ref(v_newNode_1142_);
v___x_1150_ = lean_unsigned_to_nat(0u);
v___x_1151_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg___closed__0);
v___x_1152_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5___redArg(v_x_1083_, v_ks_1148_, v_vs_1149_, v___x_1150_, v___x_1151_);
lean_dec_ref(v_vs_1149_);
lean_dec_ref(v_ks_1148_);
return v___x_1152_;
}
else
{
return v_newNode_1142_;
}
}
else
{
return v_newNode_1142_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5___redArg(size_t v_depth_1155_, lean_object* v_keys_1156_, lean_object* v_vals_1157_, lean_object* v_i_1158_, lean_object* v_entries_1159_){
_start:
{
lean_object* v___x_1160_; uint8_t v___x_1161_; 
v___x_1160_ = lean_array_get_size(v_keys_1156_);
v___x_1161_ = lean_nat_dec_lt(v_i_1158_, v___x_1160_);
if (v___x_1161_ == 0)
{
lean_dec(v_i_1158_);
return v_entries_1159_;
}
else
{
lean_object* v_k_1162_; lean_object* v_v_1163_; size_t v___x_1164_; size_t v___x_1165_; size_t v___x_1166_; uint64_t v___x_1167_; size_t v_h_1168_; size_t v___x_1169_; lean_object* v___x_1170_; size_t v___x_1171_; size_t v___x_1172_; size_t v___x_1173_; size_t v_h_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; 
v_k_1162_ = lean_array_fget_borrowed(v_keys_1156_, v_i_1158_);
v_v_1163_ = lean_array_fget_borrowed(v_vals_1157_, v_i_1158_);
v___x_1164_ = lean_ptr_addr(v_k_1162_);
v___x_1165_ = ((size_t)3ULL);
v___x_1166_ = lean_usize_shift_right(v___x_1164_, v___x_1165_);
v___x_1167_ = lean_usize_to_uint64(v___x_1166_);
v_h_1168_ = lean_uint64_to_usize(v___x_1167_);
v___x_1169_ = ((size_t)5ULL);
v___x_1170_ = lean_unsigned_to_nat(1u);
v___x_1171_ = ((size_t)1ULL);
v___x_1172_ = lean_usize_sub(v_depth_1155_, v___x_1171_);
v___x_1173_ = lean_usize_mul(v___x_1169_, v___x_1172_);
v_h_1174_ = lean_usize_shift_right(v_h_1168_, v___x_1173_);
v___x_1175_ = lean_nat_add(v_i_1158_, v___x_1170_);
lean_dec(v_i_1158_);
lean_inc(v_v_1163_);
lean_inc(v_k_1162_);
v___x_1176_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg(v_entries_1159_, v_h_1174_, v_depth_1155_, v_k_1162_, v_v_1163_);
v_i_1158_ = v___x_1175_;
v_entries_1159_ = v___x_1176_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_1178_, lean_object* v_keys_1179_, lean_object* v_vals_1180_, lean_object* v_i_1181_, lean_object* v_entries_1182_){
_start:
{
size_t v_depth_boxed_1183_; lean_object* v_res_1184_; 
v_depth_boxed_1183_ = lean_unbox_usize(v_depth_1178_);
lean_dec(v_depth_1178_);
v_res_1184_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5___redArg(v_depth_boxed_1183_, v_keys_1179_, v_vals_1180_, v_i_1181_, v_entries_1182_);
lean_dec_ref(v_vals_1180_);
lean_dec_ref(v_keys_1179_);
return v_res_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg___boxed(lean_object* v_x_1185_, lean_object* v_x_1186_, lean_object* v_x_1187_, lean_object* v_x_1188_, lean_object* v_x_1189_){
_start:
{
size_t v_x_1890__boxed_1190_; size_t v_x_1891__boxed_1191_; lean_object* v_res_1192_; 
v_x_1890__boxed_1190_ = lean_unbox_usize(v_x_1186_);
lean_dec(v_x_1186_);
v_x_1891__boxed_1191_ = lean_unbox_usize(v_x_1187_);
lean_dec(v_x_1187_);
v_res_1192_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg(v_x_1185_, v_x_1890__boxed_1190_, v_x_1891__boxed_1191_, v_x_1188_, v_x_1189_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1___redArg(lean_object* v_x_1193_, lean_object* v_x_1194_, lean_object* v_x_1195_){
_start:
{
size_t v___x_1196_; size_t v___x_1197_; size_t v___x_1198_; uint64_t v___x_1199_; size_t v___x_1200_; size_t v___x_1201_; lean_object* v___x_1202_; 
v___x_1196_ = lean_ptr_addr(v_x_1194_);
v___x_1197_ = ((size_t)3ULL);
v___x_1198_ = lean_usize_shift_right(v___x_1196_, v___x_1197_);
v___x_1199_ = lean_usize_to_uint64(v___x_1198_);
v___x_1200_ = lean_uint64_to_usize(v___x_1199_);
v___x_1201_ = ((size_t)1ULL);
v___x_1202_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg(v_x_1193_, v___x_1200_, v___x_1201_, v_x_1194_, v_x_1195_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f___lam__0(lean_object* v_type_1203_, lean_object* v___y_1204_, lean_object* v_s_1205_){
_start:
{
lean_object* v_exp_1206_; lean_object* v_rings_1207_; lean_object* v_semirings_1208_; lean_object* v_ncRings_1209_; lean_object* v_ncSemirings_1210_; lean_object* v_typeClassify_1211_; lean_object* v_orders_1212_; lean_object* v_typeOrderClassify_1213_; lean_object* v_modules_1214_; lean_object* v_typeModuleClassify_1215_; lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1223_; 
v_exp_1206_ = lean_ctor_get(v_s_1205_, 0);
v_rings_1207_ = lean_ctor_get(v_s_1205_, 1);
v_semirings_1208_ = lean_ctor_get(v_s_1205_, 2);
v_ncRings_1209_ = lean_ctor_get(v_s_1205_, 3);
v_ncSemirings_1210_ = lean_ctor_get(v_s_1205_, 4);
v_typeClassify_1211_ = lean_ctor_get(v_s_1205_, 5);
v_orders_1212_ = lean_ctor_get(v_s_1205_, 6);
v_typeOrderClassify_1213_ = lean_ctor_get(v_s_1205_, 7);
v_modules_1214_ = lean_ctor_get(v_s_1205_, 8);
v_typeModuleClassify_1215_ = lean_ctor_get(v_s_1205_, 9);
v_isSharedCheck_1223_ = !lean_is_exclusive(v_s_1205_);
if (v_isSharedCheck_1223_ == 0)
{
v___x_1217_ = v_s_1205_;
v_isShared_1218_ = v_isSharedCheck_1223_;
goto v_resetjp_1216_;
}
else
{
lean_inc(v_typeModuleClassify_1215_);
lean_inc(v_modules_1214_);
lean_inc(v_typeOrderClassify_1213_);
lean_inc(v_orders_1212_);
lean_inc(v_typeClassify_1211_);
lean_inc(v_ncSemirings_1210_);
lean_inc(v_ncRings_1209_);
lean_inc(v_semirings_1208_);
lean_inc(v_rings_1207_);
lean_inc(v_exp_1206_);
lean_dec(v_s_1205_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1223_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v___x_1219_; lean_object* v___x_1221_; 
v___x_1219_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1___redArg(v_typeClassify_1211_, v_type_1203_, v___y_1204_);
if (v_isShared_1218_ == 0)
{
lean_ctor_set(v___x_1217_, 5, v___x_1219_);
v___x_1221_ = v___x_1217_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v_exp_1206_);
lean_ctor_set(v_reuseFailAlloc_1222_, 1, v_rings_1207_);
lean_ctor_set(v_reuseFailAlloc_1222_, 2, v_semirings_1208_);
lean_ctor_set(v_reuseFailAlloc_1222_, 3, v_ncRings_1209_);
lean_ctor_set(v_reuseFailAlloc_1222_, 4, v_ncSemirings_1210_);
lean_ctor_set(v_reuseFailAlloc_1222_, 5, v___x_1219_);
lean_ctor_set(v_reuseFailAlloc_1222_, 6, v_orders_1212_);
lean_ctor_set(v_reuseFailAlloc_1222_, 7, v_typeOrderClassify_1213_);
lean_ctor_set(v_reuseFailAlloc_1222_, 8, v_modules_1214_);
lean_ctor_set(v_reuseFailAlloc_1222_, 9, v_typeModuleClassify_1215_);
v___x_1221_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
return v___x_1221_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1224_, lean_object* v_vals_1225_, lean_object* v_k_1226_, lean_object* v_miss_1227_, size_t v_i_1228_){
_start:
{
size_t v___x_1229_; uint8_t v___x_1230_; 
v___x_1229_ = lean_array_size(v_keys_1224_);
v___x_1230_ = lean_usize_dec_lt(v_i_1228_, v___x_1229_);
if (v___x_1230_ == 0)
{
lean_inc(v_miss_1227_);
return v_miss_1227_;
}
else
{
lean_object* v_key_1231_; size_t v___x_1232_; size_t v___x_1233_; uint8_t v___x_1234_; 
v_key_1231_ = lean_array_uget_borrowed(v_keys_1224_, v_i_1228_);
v___x_1232_ = lean_ptr_addr(v_k_1226_);
v___x_1233_ = lean_ptr_addr(v_key_1231_);
v___x_1234_ = lean_usize_dec_eq(v___x_1232_, v___x_1233_);
if (v___x_1234_ == 0)
{
size_t v___x_1235_; size_t v___x_1236_; 
v___x_1235_ = ((size_t)1ULL);
v___x_1236_ = lean_usize_add(v_i_1228_, v___x_1235_);
v_i_1228_ = v___x_1236_;
goto _start;
}
else
{
lean_object* v___x_1238_; lean_object* v___x_1239_; 
v___x_1238_ = lean_array_uget_borrowed(v_vals_1225_, v_i_1228_);
lean_inc(v___x_1238_);
v___x_1239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1238_);
return v___x_1239_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1240_, lean_object* v_vals_1241_, lean_object* v_k_1242_, lean_object* v_miss_1243_, lean_object* v_i_1244_){
_start:
{
size_t v_i_boxed_1245_; lean_object* v_res_1246_; 
v_i_boxed_1245_ = lean_unbox_usize(v_i_1244_);
lean_dec(v_i_1244_);
v_res_1246_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1240_, v_vals_1241_, v_k_1242_, v_miss_1243_, v_i_boxed_1245_);
lean_dec(v_miss_1243_);
lean_dec_ref(v_k_1242_);
lean_dec_ref(v_vals_1241_);
lean_dec_ref(v_keys_1240_);
return v_res_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0___redArg(lean_object* v_x_1247_, size_t v_x_1248_, lean_object* v_x_1249_){
_start:
{
if (lean_ptr_tag(v_x_1247_) == 0)
{
lean_object* v_es_1250_; lean_object* v___x_1251_; size_t v___x_1252_; size_t v___x_1253_; lean_object* v_j_1254_; lean_object* v___x_1255_; 
v_es_1250_ = lean_ctor_get(v_x_1247_, 0);
v___x_1251_ = lean_box(2);
v___x_1252_ = ((size_t)31ULL);
v___x_1253_ = lean_usize_land(v_x_1248_, v___x_1252_);
v_j_1254_ = lean_usize_to_nat(v___x_1253_);
v___x_1255_ = lean_array_get_borrowed(v___x_1251_, v_es_1250_, v_j_1254_);
lean_dec(v_j_1254_);
switch(lean_obj_tag(v___x_1255_))
{
case 0:
{
lean_object* v_key_1256_; lean_object* v_val_1257_; size_t v___x_1258_; size_t v___x_1259_; uint8_t v___x_1260_; 
v_key_1256_ = lean_ctor_get(v___x_1255_, 0);
v_val_1257_ = lean_ctor_get(v___x_1255_, 1);
v___x_1258_ = lean_ptr_addr(v_x_1249_);
v___x_1259_ = lean_ptr_addr(v_key_1256_);
v___x_1260_ = lean_usize_dec_eq(v___x_1258_, v___x_1259_);
if (v___x_1260_ == 0)
{
lean_object* v___x_1261_; 
v___x_1261_ = lean_box(0);
return v___x_1261_;
}
else
{
lean_object* v___x_1262_; 
lean_inc(v_val_1257_);
v___x_1262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1262_, 0, v_val_1257_);
return v___x_1262_;
}
}
case 1:
{
lean_object* v_node_1263_; size_t v___x_1264_; size_t v___x_1265_; 
v_node_1263_ = lean_ctor_get(v___x_1255_, 0);
v___x_1264_ = ((size_t)5ULL);
v___x_1265_ = lean_usize_shift_right(v_x_1248_, v___x_1264_);
v_x_1247_ = v_node_1263_;
v_x_1248_ = v___x_1265_;
goto _start;
}
case 2:
{
lean_object* v___x_1267_; 
v___x_1267_ = lean_box(0);
return v___x_1267_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1268_; lean_object* v_vs_1269_; lean_object* v___x_1270_; size_t v_i_1271_; lean_object* v___x_1272_; 
v_ks_1268_ = lean_ctor_get(v_x_1247_, 0);
v_vs_1269_ = lean_ctor_get(v_x_1247_, 1);
v___x_1270_ = lean_box(0);
v_i_1271_ = ((size_t)0ULL);
v___x_1272_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1___redArg(v_ks_1268_, v_vs_1269_, v_x_1249_, v___x_1270_, v_i_1271_);
return v___x_1272_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_1273_, lean_object* v_x_1274_, lean_object* v_x_1275_){
_start:
{
size_t v_x_2109__boxed_1276_; lean_object* v_res_1277_; 
v_x_2109__boxed_1276_ = lean_unbox_usize(v_x_1274_);
lean_dec(v_x_1274_);
v_res_1277_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0___redArg(v_x_1273_, v_x_2109__boxed_1276_, v_x_1275_);
lean_dec_ref(v_x_1275_);
lean_dec_ref(v_x_1273_);
return v_res_1277_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___redArg(lean_object* v_x_1278_, lean_object* v_x_1279_){
_start:
{
size_t v___x_1280_; size_t v___x_1281_; size_t v___x_1282_; uint64_t v___x_1283_; size_t v___x_1284_; lean_object* v___x_1285_; 
v___x_1280_ = lean_ptr_addr(v_x_1279_);
v___x_1281_ = ((size_t)3ULL);
v___x_1282_ = lean_usize_shift_right(v___x_1280_, v___x_1281_);
v___x_1283_ = lean_usize_to_uint64(v___x_1282_);
v___x_1284_ = lean_uint64_to_usize(v___x_1283_);
v___x_1285_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0___redArg(v_x_1278_, v___x_1284_, v_x_1279_);
return v___x_1285_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___redArg___boxed(lean_object* v_x_1286_, lean_object* v_x_1287_){
_start:
{
lean_object* v_res_1288_; 
v_res_1288_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___redArg(v_x_1286_, v_x_1287_);
lean_dec_ref(v_x_1287_);
lean_dec_ref(v_x_1286_);
return v_res_1288_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f(lean_object* v_type_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_){
_start:
{
lean_object* v___y_1297_; uint8_t v___y_1298_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1291_, v_a_1294_);
v___y_1297_ = _res.v0;
v___y_1298_ = _res.v1;
}
if (v___y_1298_ == 0)
{
lean_object* v_typeClassify_1299_; lean_object* v___x_1300_; 
v_typeClassify_1299_ = lean_ctor_get(v___y_1297_, 5);
lean_inc_ref(v_typeClassify_1299_);
lean_dec(v___y_1297_);
v___x_1300_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___redArg(v_typeClassify_1299_, v_type_1289_);
lean_dec_ref(v_typeClassify_1299_);
if (lean_obj_tag(v___x_1300_) == 1)
{
lean_object* v_val_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1312_; 
lean_dec_ref(v_type_1289_);
v_val_1301_ = lean_ctor_get(v___x_1300_, 0);
v_isSharedCheck_1312_ = !lean_is_exclusive(v___x_1300_);
if (v_isSharedCheck_1312_ == 0)
{
v___x_1303_ = v___x_1300_;
v_isShared_1304_ = v_isSharedCheck_1312_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_val_1301_);
lean_dec(v___x_1300_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1312_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
if (lean_obj_tag(v_val_1301_) == 0)
{
lean_object* v_id_1305_; lean_object* v___x_1307_; 
v_id_1305_ = lean_ctor_get(v_val_1301_, 0);
lean_inc(v_id_1305_);
lean_dec_ref_known(v_val_1301_, 1);
if (v_isShared_1304_ == 0)
{
lean_ctor_set(v___x_1303_, 0, v_id_1305_);
v___x_1307_ = v___x_1303_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1309_; 
v_reuseFailAlloc_1309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1309_, 0, v_id_1305_);
v___x_1307_ = v_reuseFailAlloc_1309_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
uint8_t v_tag_1308_; 
v_tag_1308_ = 0;
struct lean_results_1 _res = {v___x_1307_, v_tag_1308_};
return _res;
}
}
else
{
lean_object* v___x_1310_; uint8_t v_tag_1311_; 
lean_del_object(v___x_1303_);
lean_dec(v_val_1301_);
v___x_1310_ = lean_box(0);
v_tag_1311_ = 0;
struct lean_results_1 _res = {v___x_1310_, v_tag_1311_};
return _res;
}
}
}
else
{
lean_object* v___y_1313_; uint8_t v___y_1314_; 
lean_dec(v___x_1300_);
lean_inc_ref(v_type_1289_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f(v_type_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_);
v___y_1313_ = _res.v0;
v___y_1314_ = _res.v1;
}
if (v___y_1314_ == 0)
{
lean_object* v___y_1316_; 
if (!lean_is_scalar(v___y_1313_))
{
lean_object* v_val_1324_; lean_object* v___x_1325_; 
v_val_1324_ = lean_ctor_get(v___y_1313_, 0);
lean_inc(v_val_1324_);
v___x_1325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1325_, 0, v_val_1324_);
v___y_1316_ = v___x_1325_;
goto v___jp_1315_;
}
else
{
lean_object* v___x_1323_; 
v___x_1323_ = lean_box(4);
v___y_1316_ = v___x_1323_;
goto v___jp_1315_;
}
v___jp_1315_:
{
lean_object* v___f_1317_; lean_object* v___x_1318_; lean_object* v___y_1319_; uint8_t v___y_1320_; 
v___f_1317_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f___lam__0), 3, 2);
lean_closure_set(v___f_1317_, 0, v_type_1289_);
lean_closure_set(v___f_1317_, 1, v___y_1316_);
v___x_1318_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_1318_, v___f_1317_, v_a_1291_);
v___y_1319_ = _res.v0;
v___y_1320_ = _res.v1;
}
if (v___y_1320_ == 0)
{
uint8_t v_tag_1321_; 
lean_dec(v___y_1319_);
v_tag_1321_ = 0;
struct lean_results_1 _res = {v___y_1313_, v_tag_1321_};
return _res;
}
else
{
uint8_t v_tag_1322_; 
lean_dec(v___y_1313_);
v_tag_1322_ = 1;
struct lean_results_1 _res = {v___y_1319_, v_tag_1322_};
return _res;
}
}
}
else
{
lean_dec_ref(v_type_1289_);
struct lean_results_1 _res = {v___y_1313_, v___y_1314_};
return _res;
}
}
}
else
{
uint8_t v_tag_1326_; 
lean_dec_ref(v_type_1289_);
v_tag_1326_ = 1;
struct lean_results_1 _res = {v___y_1297_, v_tag_1326_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f___boxed(lean_object* v_type_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_){
_start:
{
lean_object* v_res_1335_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f(v_type_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_);
v_res_1335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1335_, 0, _res.v0);
}
lean_dec(v_a_1333_);
lean_dec_ref(v_a_1332_);
lean_dec(v_a_1331_);
lean_dec_ref(v_a_1330_);
lean_dec(v_a_1329_);
lean_dec_ref(v_a_1328_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0(lean_object* v_00_u03b2_1336_, lean_object* v_x_1337_, lean_object* v_x_1338_){
_start:
{
lean_object* v___x_1339_; 
v___x_1339_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___redArg(v_x_1337_, v_x_1338_);
return v___x_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___boxed(lean_object* v_00_u03b2_1340_, lean_object* v_x_1341_, lean_object* v_x_1342_){
_start:
{
lean_object* v_res_1343_; 
v_res_1343_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0(v_00_u03b2_1340_, v_x_1341_, v_x_1342_);
lean_dec_ref(v_x_1342_);
lean_dec_ref(v_x_1341_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1(lean_object* v_00_u03b2_1344_, lean_object* v_x_1345_, lean_object* v_x_1346_, lean_object* v_x_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1___redArg(v_x_1345_, v_x_1346_, v_x_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0(lean_object* v_00_u03b2_1349_, lean_object* v_x_1350_, size_t v_x_1351_, lean_object* v_x_1352_){
_start:
{
lean_object* v___x_1353_; 
v___x_1353_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0___redArg(v_x_1350_, v_x_1351_, v_x_1352_);
return v___x_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1354_, lean_object* v_x_1355_, lean_object* v_x_1356_, lean_object* v_x_1357_){
_start:
{
size_t v_x_2266__boxed_1358_; lean_object* v_res_1359_; 
v_x_2266__boxed_1358_ = lean_unbox_usize(v_x_1356_);
lean_dec(v_x_1356_);
v_res_1359_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0(v_00_u03b2_1354_, v_x_1355_, v_x_2266__boxed_1358_, v_x_1357_);
lean_dec_ref(v_x_1357_);
lean_dec_ref(v_x_1355_);
return v_res_1359_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2(lean_object* v_00_u03b2_1360_, lean_object* v_x_1361_, size_t v_x_1362_, size_t v_x_1363_, lean_object* v_x_1364_, lean_object* v_x_1365_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___redArg(v_x_1361_, v_x_1362_, v_x_1363_, v_x_1364_, v_x_1365_);
return v___x_1366_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1367_, lean_object* v_x_1368_, lean_object* v_x_1369_, lean_object* v_x_1370_, lean_object* v_x_1371_, lean_object* v_x_1372_){
_start:
{
size_t v_x_2277__boxed_1373_; size_t v_x_2278__boxed_1374_; lean_object* v_res_1375_; 
v_x_2277__boxed_1373_ = lean_unbox_usize(v_x_1369_);
lean_dec(v_x_1369_);
v_x_2278__boxed_1374_ = lean_unbox_usize(v_x_1370_);
lean_dec(v_x_1370_);
v_res_1375_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2(v_00_u03b2_1367_, v_x_1368_, v_x_2277__boxed_1373_, v_x_2278__boxed_1374_, v_x_1371_, v_x_1372_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1376_, lean_object* v_keys_1377_, lean_object* v_vals_1378_, lean_object* v_heq_1379_, lean_object* v_k_1380_, lean_object* v_miss_1381_, size_t v_i_1382_){
_start:
{
lean_object* v___x_1383_; 
v___x_1383_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1377_, v_vals_1378_, v_k_1380_, v_miss_1381_, v_i_1382_);
return v___x_1383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1384_, lean_object* v_keys_1385_, lean_object* v_vals_1386_, lean_object* v_heq_1387_, lean_object* v_k_1388_, lean_object* v_miss_1389_, lean_object* v_i_1390_){
_start:
{
size_t v_i_boxed_1391_; lean_object* v_res_1392_; 
v_i_boxed_1391_ = lean_unbox_usize(v_i_1390_);
lean_dec(v_i_1390_);
v_res_1392_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1384_, v_keys_1385_, v_vals_1386_, v_heq_1387_, v_k_1388_, v_miss_1389_, v_i_boxed_1391_);
lean_dec(v_miss_1389_);
lean_dec_ref(v_k_1388_);
lean_dec_ref(v_vals_1386_);
lean_dec_ref(v_keys_1385_);
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1393_, lean_object* v_n_1394_, lean_object* v_k_1395_, lean_object* v_v_1396_){
_start:
{
lean_object* v___x_1397_; 
v___x_1397_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4___redArg(v_n_1394_, v_k_1395_, v_v_1396_);
return v___x_1397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1398_, size_t v_depth_1399_, lean_object* v_keys_1400_, lean_object* v_vals_1401_, lean_object* v_heq_1402_, lean_object* v_i_1403_, lean_object* v_entries_1404_){
_start:
{
lean_object* v___x_1405_; 
v___x_1405_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5___redArg(v_depth_1399_, v_keys_1400_, v_vals_1401_, v_i_1403_, v_entries_1404_);
return v___x_1405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1406_, lean_object* v_depth_1407_, lean_object* v_keys_1408_, lean_object* v_vals_1409_, lean_object* v_heq_1410_, lean_object* v_i_1411_, lean_object* v_entries_1412_){
_start:
{
size_t v_depth_boxed_1413_; lean_object* v_res_1414_; 
v_depth_boxed_1413_ = lean_unbox_usize(v_depth_1407_);
lean_dec(v_depth_1407_);
v_res_1414_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__5(v_00_u03b2_1406_, v_depth_boxed_1413_, v_keys_1408_, v_vals_1409_, v_heq_1410_, v_i_1411_, v_entries_1412_);
lean_dec_ref(v_vals_1409_);
lean_dec_ref(v_keys_1408_);
return v_res_1414_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1415_, lean_object* v_x_1416_, lean_object* v_x_1417_, lean_object* v_x_1418_, lean_object* v_x_1419_){
_start:
{
lean_object* v___x_1420_; 
v___x_1420_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_x_1416_, v_x_1417_, v_x_1418_, v_x_1419_);
return v___x_1420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___lam__0(lean_object* v_val_1421_, lean_object* v___x_1422_, lean_object* v_s_1423_){
_start:
{
lean_object* v_exp_1424_; lean_object* v_rings_1425_; lean_object* v_semirings_1426_; lean_object* v_ncRings_1427_; lean_object* v_ncSemirings_1428_; lean_object* v_typeClassify_1429_; lean_object* v_orders_1430_; lean_object* v_typeOrderClassify_1431_; lean_object* v_modules_1432_; lean_object* v_typeModuleClassify_1433_; lean_object* v___x_1434_; uint8_t v___x_1435_; 
v_exp_1424_ = lean_ctor_get(v_s_1423_, 0);
v_rings_1425_ = lean_ctor_get(v_s_1423_, 1);
v_semirings_1426_ = lean_ctor_get(v_s_1423_, 2);
v_ncRings_1427_ = lean_ctor_get(v_s_1423_, 3);
v_ncSemirings_1428_ = lean_ctor_get(v_s_1423_, 4);
v_typeClassify_1429_ = lean_ctor_get(v_s_1423_, 5);
v_orders_1430_ = lean_ctor_get(v_s_1423_, 6);
v_typeOrderClassify_1431_ = lean_ctor_get(v_s_1423_, 7);
v_modules_1432_ = lean_ctor_get(v_s_1423_, 8);
v_typeModuleClassify_1433_ = lean_ctor_get(v_s_1423_, 9);
v___x_1434_ = lean_array_get_size(v_rings_1425_);
v___x_1435_ = lean_nat_dec_lt(v_val_1421_, v___x_1434_);
if (v___x_1435_ == 0)
{
lean_dec(v___x_1422_);
return v_s_1423_;
}
else
{
lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1464_; 
lean_inc_ref(v_typeModuleClassify_1433_);
lean_inc_ref(v_modules_1432_);
lean_inc_ref(v_typeOrderClassify_1431_);
lean_inc_ref(v_orders_1430_);
lean_inc_ref(v_typeClassify_1429_);
lean_inc_ref(v_ncSemirings_1428_);
lean_inc_ref(v_ncRings_1427_);
lean_inc_ref(v_semirings_1426_);
lean_inc_ref(v_rings_1425_);
lean_inc(v_exp_1424_);
v_isSharedCheck_1464_ = !lean_is_exclusive(v_s_1423_);
if (v_isSharedCheck_1464_ == 0)
{
lean_object* v_unused_1465_; lean_object* v_unused_1466_; lean_object* v_unused_1467_; lean_object* v_unused_1468_; lean_object* v_unused_1469_; lean_object* v_unused_1470_; lean_object* v_unused_1471_; lean_object* v_unused_1472_; lean_object* v_unused_1473_; lean_object* v_unused_1474_; 
v_unused_1465_ = lean_ctor_get(v_s_1423_, 9);
lean_dec(v_unused_1465_);
v_unused_1466_ = lean_ctor_get(v_s_1423_, 8);
lean_dec(v_unused_1466_);
v_unused_1467_ = lean_ctor_get(v_s_1423_, 7);
lean_dec(v_unused_1467_);
v_unused_1468_ = lean_ctor_get(v_s_1423_, 6);
lean_dec(v_unused_1468_);
v_unused_1469_ = lean_ctor_get(v_s_1423_, 5);
lean_dec(v_unused_1469_);
v_unused_1470_ = lean_ctor_get(v_s_1423_, 4);
lean_dec(v_unused_1470_);
v_unused_1471_ = lean_ctor_get(v_s_1423_, 3);
lean_dec(v_unused_1471_);
v_unused_1472_ = lean_ctor_get(v_s_1423_, 2);
lean_dec(v_unused_1472_);
v_unused_1473_ = lean_ctor_get(v_s_1423_, 1);
lean_dec(v_unused_1473_);
v_unused_1474_ = lean_ctor_get(v_s_1423_, 0);
lean_dec(v_unused_1474_);
v___x_1437_ = v_s_1423_;
v_isShared_1438_ = v_isSharedCheck_1464_;
goto v_resetjp_1436_;
}
else
{
lean_dec(v_s_1423_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1464_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
lean_object* v_v_1439_; lean_object* v_toRing_1440_; lean_object* v_invFn_x3f_1441_; lean_object* v_divFn_x3f_1442_; lean_object* v_zpowFn_x3f_1443_; lean_object* v_commSemiringInst_1444_; lean_object* v_commRingInst_1445_; lean_object* v_noZeroDivInst_x3f_1446_; lean_object* v_fieldInst_x3f_1447_; lean_object* v_powIdentityInst_x3f_1448_; lean_object* v___x_1450_; uint8_t v_isShared_1451_; uint8_t v_isSharedCheck_1462_; 
v_v_1439_ = lean_array_fget(v_rings_1425_, v_val_1421_);
v_toRing_1440_ = lean_ctor_get(v_v_1439_, 0);
v_invFn_x3f_1441_ = lean_ctor_get(v_v_1439_, 1);
v_divFn_x3f_1442_ = lean_ctor_get(v_v_1439_, 2);
v_zpowFn_x3f_1443_ = lean_ctor_get(v_v_1439_, 3);
v_commSemiringInst_1444_ = lean_ctor_get(v_v_1439_, 5);
v_commRingInst_1445_ = lean_ctor_get(v_v_1439_, 6);
v_noZeroDivInst_x3f_1446_ = lean_ctor_get(v_v_1439_, 7);
v_fieldInst_x3f_1447_ = lean_ctor_get(v_v_1439_, 8);
v_powIdentityInst_x3f_1448_ = lean_ctor_get(v_v_1439_, 9);
v_isSharedCheck_1462_ = !lean_is_exclusive(v_v_1439_);
if (v_isSharedCheck_1462_ == 0)
{
lean_object* v_unused_1463_; 
v_unused_1463_ = lean_ctor_get(v_v_1439_, 4);
lean_dec(v_unused_1463_);
v___x_1450_ = v_v_1439_;
v_isShared_1451_ = v_isSharedCheck_1462_;
goto v_resetjp_1449_;
}
else
{
lean_inc(v_powIdentityInst_x3f_1448_);
lean_inc(v_fieldInst_x3f_1447_);
lean_inc(v_noZeroDivInst_x3f_1446_);
lean_inc(v_commRingInst_1445_);
lean_inc(v_commSemiringInst_1444_);
lean_inc(v_zpowFn_x3f_1443_);
lean_inc(v_divFn_x3f_1442_);
lean_inc(v_invFn_x3f_1441_);
lean_inc(v_toRing_1440_);
lean_dec(v_v_1439_);
v___x_1450_ = lean_box(0);
v_isShared_1451_ = v_isSharedCheck_1462_;
goto v_resetjp_1449_;
}
v_resetjp_1449_:
{
lean_object* v___x_1452_; lean_object* v_xs_x27_1453_; lean_object* v___x_1454_; lean_object* v___x_1456_; 
v___x_1452_ = lean_box(0);
v_xs_x27_1453_ = lean_array_fset(v_rings_1425_, v_val_1421_, v___x_1452_);
v___x_1454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1454_, 0, v___x_1422_);
if (v_isShared_1451_ == 0)
{
lean_ctor_set(v___x_1450_, 4, v___x_1454_);
v___x_1456_ = v___x_1450_;
goto v_reusejp_1455_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v_toRing_1440_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v_invFn_x3f_1441_);
lean_ctor_set(v_reuseFailAlloc_1461_, 2, v_divFn_x3f_1442_);
lean_ctor_set(v_reuseFailAlloc_1461_, 3, v_zpowFn_x3f_1443_);
lean_ctor_set(v_reuseFailAlloc_1461_, 4, v___x_1454_);
lean_ctor_set(v_reuseFailAlloc_1461_, 5, v_commSemiringInst_1444_);
lean_ctor_set(v_reuseFailAlloc_1461_, 6, v_commRingInst_1445_);
lean_ctor_set(v_reuseFailAlloc_1461_, 7, v_noZeroDivInst_x3f_1446_);
lean_ctor_set(v_reuseFailAlloc_1461_, 8, v_fieldInst_x3f_1447_);
lean_ctor_set(v_reuseFailAlloc_1461_, 9, v_powIdentityInst_x3f_1448_);
v___x_1456_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1455_;
}
v_reusejp_1455_:
{
lean_object* v___x_1457_; lean_object* v___x_1459_; 
v___x_1457_ = lean_array_fset(v_xs_x27_1453_, v_val_1421_, v___x_1456_);
if (v_isShared_1438_ == 0)
{
lean_ctor_set(v___x_1437_, 1, v___x_1457_);
v___x_1459_ = v___x_1437_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v_exp_1424_);
lean_ctor_set(v_reuseFailAlloc_1460_, 1, v___x_1457_);
lean_ctor_set(v_reuseFailAlloc_1460_, 2, v_semirings_1426_);
lean_ctor_set(v_reuseFailAlloc_1460_, 3, v_ncRings_1427_);
lean_ctor_set(v_reuseFailAlloc_1460_, 4, v_ncSemirings_1428_);
lean_ctor_set(v_reuseFailAlloc_1460_, 5, v_typeClassify_1429_);
lean_ctor_set(v_reuseFailAlloc_1460_, 6, v_orders_1430_);
lean_ctor_set(v_reuseFailAlloc_1460_, 7, v_typeOrderClassify_1431_);
lean_ctor_set(v_reuseFailAlloc_1460_, 8, v_modules_1432_);
lean_ctor_set(v_reuseFailAlloc_1460_, 9, v_typeModuleClassify_1433_);
v___x_1459_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
return v___x_1459_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___lam__0___boxed(lean_object* v_val_1475_, lean_object* v___x_1476_, lean_object* v_s_1477_){
_start:
{
lean_object* v_res_1478_; 
v_res_1478_ = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___lam__0(v_val_1475_, v___x_1476_, v_s_1477_);
lean_dec(v_val_1475_);
return v_res_1478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___lam__1(lean_object* v___x_1479_, lean_object* v_s_1480_){
_start:
{
lean_object* v_exp_1481_; lean_object* v_rings_1482_; lean_object* v_semirings_1483_; lean_object* v_ncRings_1484_; lean_object* v_ncSemirings_1485_; lean_object* v_typeClassify_1486_; lean_object* v_orders_1487_; lean_object* v_typeOrderClassify_1488_; lean_object* v_modules_1489_; lean_object* v_typeModuleClassify_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1498_; 
v_exp_1481_ = lean_ctor_get(v_s_1480_, 0);
v_rings_1482_ = lean_ctor_get(v_s_1480_, 1);
v_semirings_1483_ = lean_ctor_get(v_s_1480_, 2);
v_ncRings_1484_ = lean_ctor_get(v_s_1480_, 3);
v_ncSemirings_1485_ = lean_ctor_get(v_s_1480_, 4);
v_typeClassify_1486_ = lean_ctor_get(v_s_1480_, 5);
v_orders_1487_ = lean_ctor_get(v_s_1480_, 6);
v_typeOrderClassify_1488_ = lean_ctor_get(v_s_1480_, 7);
v_modules_1489_ = lean_ctor_get(v_s_1480_, 8);
v_typeModuleClassify_1490_ = lean_ctor_get(v_s_1480_, 9);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_s_1480_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1492_ = v_s_1480_;
v_isShared_1493_ = v_isSharedCheck_1498_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_typeModuleClassify_1490_);
lean_inc(v_modules_1489_);
lean_inc(v_typeOrderClassify_1488_);
lean_inc(v_orders_1487_);
lean_inc(v_typeClassify_1486_);
lean_inc(v_ncSemirings_1485_);
lean_inc(v_ncRings_1484_);
lean_inc(v_semirings_1483_);
lean_inc(v_rings_1482_);
lean_inc(v_exp_1481_);
lean_dec(v_s_1480_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1498_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1494_; lean_object* v___x_1496_; 
v___x_1494_ = lean_array_push(v_semirings_1483_, v___x_1479_);
if (v_isShared_1493_ == 0)
{
lean_ctor_set(v___x_1492_, 2, v___x_1494_);
v___x_1496_ = v___x_1492_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v_exp_1481_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v_rings_1482_);
lean_ctor_set(v_reuseFailAlloc_1497_, 2, v___x_1494_);
lean_ctor_set(v_reuseFailAlloc_1497_, 3, v_ncRings_1484_);
lean_ctor_set(v_reuseFailAlloc_1497_, 4, v_ncSemirings_1485_);
lean_ctor_set(v_reuseFailAlloc_1497_, 5, v_typeClassify_1486_);
lean_ctor_set(v_reuseFailAlloc_1497_, 6, v_orders_1487_);
lean_ctor_set(v_reuseFailAlloc_1497_, 7, v_typeOrderClassify_1488_);
lean_ctor_set(v_reuseFailAlloc_1497_, 8, v_modules_1489_);
lean_ctor_set(v_reuseFailAlloc_1497_, 9, v_typeModuleClassify_1490_);
v___x_1496_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
return v___x_1496_;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___closed__1(void){
_start:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1500_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___closed__0));
v___x_1501_ = l_Lean_stringToMessageData(v___x_1500_);
return v___x_1501_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f(lean_object* v_type_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_){
_start:
{
lean_object* v___y_1513_; uint8_t v___y_1514_; 
lean_inc_ref(v_type_1502_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel_x3f(v_type_1502_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_);
v___y_1513_ = _res.v0;
v___y_1514_ = _res.v1;
}
if (v___y_1514_ == 0)
{
if (lean_obj_tag(v___y_1513_) == 1)
{
lean_object* v_val_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___y_1521_; uint8_t v___y_1522_; 
v_val_1515_ = lean_ctor_get(v___y_1513_, 0);
lean_inc_n(v_val_1515_, 2);
lean_dec_ref_known(v___y_1513_, 1);
v___x_1516_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__18));
v___x_1517_ = lean_box(0);
v___x_1518_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1518_, 0, v_val_1515_);
lean_ctor_set(v___x_1518_, 1, v___x_1517_);
lean_inc_ref(v___x_1518_);
v___x_1519_ = l_Lean_mkConst(v___x_1516_, v___x_1518_);
lean_inc_ref(v_type_1502_);
v___x_1520_ = l_Lean_Expr_app___override(v___x_1519_, v_type_1502_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1520_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_);
v___y_1521_ = _res.v0;
v___y_1522_ = _res.v1;
}
if (v___y_1522_ == 0)
{
if (lean_obj_tag(v___y_1521_) == 1)
{
lean_object* v_val_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___y_1530_; uint8_t v___y_1531_; 
v_val_1523_ = lean_ctor_get(v___y_1521_, 0);
lean_inc_n(v_val_1523_, 2);
lean_dec_ref_known(v___y_1521_, 1);
v___x_1524_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__2));
lean_inc_ref(v___x_1518_);
v___x_1525_ = l_Lean_mkConst(v___x_1524_, v___x_1518_);
lean_inc_ref_n(v_type_1502_, 2);
v___x_1526_ = l_Lean_mkAppB(v___x_1525_, v_type_1502_, v_val_1523_);
v___x_1527_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f___closed__1));
v___x_1528_ = l_Lean_mkConst(v___x_1527_, v___x_1518_);
lean_inc_ref(v___x_1526_);
v___x_1529_ = l_Lean_mkAppB(v___x_1528_, v_type_1502_, v___x_1526_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_1529_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_);
v___y_1530_ = _res.v0;
v___y_1531_ = _res.v1;
}
if (v___y_1531_ == 0)
{
lean_object* v___y_1532_; uint8_t v___y_1533_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_1530_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_);
v___y_1532_ = _res.v0;
v___y_1533_ = _res.v1;
}
if (v___y_1533_ == 0)
{
lean_object* v___y_1534_; uint8_t v___y_1535_; 
lean_inc(v___y_1532_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f(v___y_1532_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
if (v___y_1535_ == 0)
{
if (lean_obj_tag(v___y_1534_) == 1)
{
lean_object* v_val_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1562_; 
lean_dec(v___y_1532_);
v_val_1536_ = lean_ctor_get(v___y_1534_, 0);
v_isSharedCheck_1562_ = !lean_is_exclusive(v___y_1534_);
if (v_isSharedCheck_1562_ == 0)
{
v___x_1538_ = v___y_1534_;
v_isShared_1539_ = v_isSharedCheck_1562_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_val_1536_);
lean_dec(v___y_1534_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1562_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v___y_1540_; uint8_t v___y_1541_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1504_, v_a_1507_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
if (v___y_1541_ == 0)
{
lean_object* v_semirings_1542_; lean_object* v___x_1543_; lean_object* v___f_1544_; lean_object* v___x_1545_; uint8_t v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___f_1549_; lean_object* v___x_1550_; lean_object* v___y_1551_; uint8_t v___y_1552_; 
v_semirings_1542_ = lean_ctor_get(v___y_1540_, 2);
lean_inc_ref(v_semirings_1542_);
lean_dec(v___y_1540_);
v___x_1543_ = lean_array_get_size(v_semirings_1542_);
lean_dec_ref(v_semirings_1542_);
lean_inc(v_val_1536_);
v___f_1544_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1544_, 0, v_val_1536_);
lean_closure_set(v___f_1544_, 1, v___x_1543_);
v___x_1545_ = lean_box(0);
v___x_1546_ = 0;
v___x_1547_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_1547_, 0, v___x_1543_);
lean_ctor_set(v___x_1547_, 1, v_type_1502_);
lean_ctor_set(v___x_1547_, 2, v_val_1515_);
lean_ctor_set(v___x_1547_, 3, v___x_1526_);
lean_ctor_set(v___x_1547_, 4, v___x_1545_);
lean_ctor_set(v___x_1547_, 5, v___x_1545_);
lean_ctor_set(v___x_1547_, 6, v___x_1545_);
lean_ctor_set(v___x_1547_, 7, v___x_1545_);
lean_ctor_set(v___x_1547_, 8, v___x_1545_);
lean_ctor_set(v___x_1547_, 9, v___x_1545_);
lean_ctor_set_uint8(v___x_1547_, sizeof(void*)*10, v___x_1546_);
v___x_1548_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v_val_1536_);
lean_ctor_set(v___x_1548_, 2, v_val_1523_);
lean_ctor_set(v___x_1548_, 3, v___x_1545_);
lean_ctor_set(v___x_1548_, 4, v___x_1545_);
v___f_1549_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___lam__1), 2, 1);
lean_closure_set(v___f_1549_, 0, v___x_1548_);
v___x_1550_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_1550_, v___f_1549_, v_a_1504_);
v___y_1551_ = _res.v0;
v___y_1552_ = _res.v1;
}
if (v___y_1552_ == 0)
{
lean_object* v___y_1553_; uint8_t v___y_1554_; 
lean_dec(v___y_1551_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_1550_, v___f_1544_, v_a_1504_);
v___y_1553_ = _res.v0;
v___y_1554_ = _res.v1;
}
if (v___y_1554_ == 0)
{
lean_object* v___x_1556_; 
lean_dec(v___y_1553_);
if (v_isShared_1539_ == 0)
{
lean_ctor_set(v___x_1538_, 0, v___x_1543_);
v___x_1556_ = v___x_1538_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v___x_1543_);
v___x_1556_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
uint8_t v_tag_1557_; 
v_tag_1557_ = 0;
struct lean_results_1 _res = {v___x_1556_, v_tag_1557_};
return _res;
}
}
else
{
uint8_t v_tag_1559_; 
lean_del_object(v___x_1538_);
v_tag_1559_ = 1;
struct lean_results_1 _res = {v___y_1553_, v_tag_1559_};
return _res;
}
}
else
{
uint8_t v_tag_1560_; 
lean_dec_ref(v___f_1544_);
lean_del_object(v___x_1538_);
v_tag_1560_ = 1;
struct lean_results_1 _res = {v___y_1551_, v_tag_1560_};
return _res;
}
}
else
{
uint8_t v_tag_1561_; 
lean_del_object(v___x_1538_);
lean_dec(v_val_1536_);
lean_dec_ref(v___x_1526_);
lean_dec(v_val_1523_);
lean_dec(v_val_1515_);
lean_dec_ref(v_type_1502_);
v_tag_1561_ = 1;
struct lean_results_1 _res = {v___y_1540_, v_tag_1561_};
return _res;
}
}
}
else
{
lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___y_1566_; uint8_t v___y_1567_; 
lean_dec(v___y_1534_);
lean_dec_ref(v___x_1526_);
lean_dec(v_val_1523_);
lean_dec(v_val_1515_);
lean_dec_ref(v_type_1502_);
v___x_1563_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___closed__1, &l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___closed__1);
v___x_1564_ = l_Lean_indentExpr(v___y_1532_);
v___x_1565_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1563_);
lean_ctor_set(v___x_1565_, 1, v___x_1564_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_1503_);
v___y_1566_ = _res.v0;
v___y_1567_ = _res.v1;
}
if (v___y_1567_ == 0)
{
uint8_t v_verbose_1568_; 
v_verbose_1568_ = lean_ctor_get_uint8(v___y_1566_, 0);
lean_dec(v___y_1566_);
if (v_verbose_1568_ == 0)
{
lean_dec_ref_known(v___x_1565_, 2);
goto v___jp_1510_;
}
else
{
lean_object* v___y_1569_; uint8_t v___y_1570_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_1565_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_);
v___y_1569_ = _res.v0;
v___y_1570_ = _res.v1;
}
if (v___y_1570_ == 0)
{
lean_dec(v___y_1569_);
goto v___jp_1510_;
}
else
{
uint8_t v_tag_1571_; 
v_tag_1571_ = 1;
struct lean_results_1 _res = {v___y_1569_, v_tag_1571_};
return _res;
}
}
}
else
{
uint8_t v_tag_1572_; 
lean_dec_ref_known(v___x_1565_, 2);
v_tag_1572_ = 1;
struct lean_results_1 _res = {v___y_1566_, v_tag_1572_};
return _res;
}
}
}
else
{
lean_dec(v___y_1532_);
lean_dec_ref(v___x_1526_);
lean_dec(v_val_1523_);
lean_dec(v_val_1515_);
lean_dec_ref(v_type_1502_);
struct lean_results_1 _res = {v___y_1534_, v___y_1535_};
return _res;
}
}
else
{
uint8_t v_tag_1573_; 
lean_dec_ref(v___x_1526_);
lean_dec(v_val_1523_);
lean_dec(v_val_1515_);
lean_dec_ref(v_type_1502_);
v_tag_1573_ = 1;
struct lean_results_1 _res = {v___y_1532_, v_tag_1573_};
return _res;
}
}
else
{
uint8_t v_tag_1574_; 
lean_dec_ref(v___x_1526_);
lean_dec(v_val_1523_);
lean_dec(v_val_1515_);
lean_dec_ref(v_type_1502_);
v_tag_1574_ = 1;
struct lean_results_1 _res = {v___y_1530_, v_tag_1574_};
return _res;
}
}
else
{
lean_object* v___x_1575_; uint8_t v_tag_1576_; 
lean_dec(v___y_1521_);
lean_dec_ref_known(v___x_1518_, 2);
lean_dec(v_val_1515_);
lean_dec_ref(v_type_1502_);
v___x_1575_ = lean_box(0);
v_tag_1576_ = 0;
struct lean_results_1 _res = {v___x_1575_, v_tag_1576_};
return _res;
}
}
else
{
uint8_t v_tag_1577_; 
lean_dec_ref_known(v___x_1518_, 2);
lean_dec(v_val_1515_);
lean_dec_ref(v_type_1502_);
v_tag_1577_ = 1;
struct lean_results_1 _res = {v___y_1521_, v_tag_1577_};
return _res;
}
}
else
{
lean_object* v___x_1578_; uint8_t v_tag_1579_; 
lean_dec(v___y_1513_);
lean_dec_ref(v_type_1502_);
v___x_1578_ = lean_box(0);
v_tag_1579_ = 0;
struct lean_results_1 _res = {v___x_1578_, v_tag_1579_};
return _res;
}
}
else
{
uint8_t v_tag_1580_; 
lean_dec_ref(v_type_1502_);
v_tag_1580_ = 1;
struct lean_results_1 _res = {v___y_1513_, v_tag_1580_};
return _res;
}
v___jp_1510_:
{
lean_object* v___x_1511_; uint8_t v_tag_1512_; 
v___x_1511_ = lean_box(0);
v_tag_1512_ = 0;
struct lean_results_1 _res = {v___x_1511_, v_tag_1512_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f___boxed(lean_object* v_type_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_){
_start:
{
lean_object* v_res_1589_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f(v_type_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_, v_a_1587_);
v_res_1589_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1589_, 0, _res.v0);
}
lean_dec(v_a_1587_);
lean_dec_ref(v_a_1586_);
lean_dec(v_a_1585_);
lean_dec_ref(v_a_1584_);
lean_dec(v_a_1583_);
lean_dec_ref(v_a_1582_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommSemiring_x3f___lam__0(lean_object* v___x_1590_, lean_object* v_s_1591_){
_start:
{
lean_object* v_exp_1592_; lean_object* v_rings_1593_; lean_object* v_semirings_1594_; lean_object* v_ncRings_1595_; lean_object* v_ncSemirings_1596_; lean_object* v_typeClassify_1597_; lean_object* v_orders_1598_; lean_object* v_typeOrderClassify_1599_; lean_object* v_modules_1600_; lean_object* v_typeModuleClassify_1601_; lean_object* v___x_1603_; uint8_t v_isShared_1604_; uint8_t v_isSharedCheck_1609_; 
v_exp_1592_ = lean_ctor_get(v_s_1591_, 0);
v_rings_1593_ = lean_ctor_get(v_s_1591_, 1);
v_semirings_1594_ = lean_ctor_get(v_s_1591_, 2);
v_ncRings_1595_ = lean_ctor_get(v_s_1591_, 3);
v_ncSemirings_1596_ = lean_ctor_get(v_s_1591_, 4);
v_typeClassify_1597_ = lean_ctor_get(v_s_1591_, 5);
v_orders_1598_ = lean_ctor_get(v_s_1591_, 6);
v_typeOrderClassify_1599_ = lean_ctor_get(v_s_1591_, 7);
v_modules_1600_ = lean_ctor_get(v_s_1591_, 8);
v_typeModuleClassify_1601_ = lean_ctor_get(v_s_1591_, 9);
v_isSharedCheck_1609_ = !lean_is_exclusive(v_s_1591_);
if (v_isSharedCheck_1609_ == 0)
{
v___x_1603_ = v_s_1591_;
v_isShared_1604_ = v_isSharedCheck_1609_;
goto v_resetjp_1602_;
}
else
{
lean_inc(v_typeModuleClassify_1601_);
lean_inc(v_modules_1600_);
lean_inc(v_typeOrderClassify_1599_);
lean_inc(v_orders_1598_);
lean_inc(v_typeClassify_1597_);
lean_inc(v_ncSemirings_1596_);
lean_inc(v_ncRings_1595_);
lean_inc(v_semirings_1594_);
lean_inc(v_rings_1593_);
lean_inc(v_exp_1592_);
lean_dec(v_s_1591_);
v___x_1603_ = lean_box(0);
v_isShared_1604_ = v_isSharedCheck_1609_;
goto v_resetjp_1602_;
}
v_resetjp_1602_:
{
lean_object* v___x_1605_; lean_object* v___x_1607_; 
v___x_1605_ = lean_array_push(v_ncSemirings_1596_, v___x_1590_);
if (v_isShared_1604_ == 0)
{
lean_ctor_set(v___x_1603_, 4, v___x_1605_);
v___x_1607_ = v___x_1603_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v_exp_1592_);
lean_ctor_set(v_reuseFailAlloc_1608_, 1, v_rings_1593_);
lean_ctor_set(v_reuseFailAlloc_1608_, 2, v_semirings_1594_);
lean_ctor_set(v_reuseFailAlloc_1608_, 3, v_ncRings_1595_);
lean_ctor_set(v_reuseFailAlloc_1608_, 4, v___x_1605_);
lean_ctor_set(v_reuseFailAlloc_1608_, 5, v_typeClassify_1597_);
lean_ctor_set(v_reuseFailAlloc_1608_, 6, v_orders_1598_);
lean_ctor_set(v_reuseFailAlloc_1608_, 7, v_typeOrderClassify_1599_);
lean_ctor_set(v_reuseFailAlloc_1608_, 8, v_modules_1600_);
lean_ctor_set(v_reuseFailAlloc_1608_, 9, v_typeModuleClassify_1601_);
v___x_1607_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
return v___x_1607_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommSemiring_x3f(lean_object* v_type_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_){
_start:
{
lean_object* v___y_1618_; uint8_t v___y_1619_; 
lean_inc_ref(v_type_1610_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel_x3f(v_type_1610_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_);
v___y_1618_ = _res.v0;
v___y_1619_ = _res.v1;
}
if (v___y_1619_ == 0)
{
if (lean_obj_tag(v___y_1618_) == 1)
{
lean_object* v_val_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___y_1626_; uint8_t v___y_1627_; 
v_val_1620_ = lean_ctor_get(v___y_1618_, 0);
lean_inc_n(v_val_1620_, 2);
lean_dec_ref_known(v___y_1618_, 1);
v___x_1621_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRingQ_x3f___closed__16));
v___x_1622_ = lean_box(0);
v___x_1623_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1623_, 0, v_val_1620_);
lean_ctor_set(v___x_1623_, 1, v___x_1622_);
v___x_1624_ = l_Lean_mkConst(v___x_1621_, v___x_1623_);
lean_inc_ref(v_type_1610_);
v___x_1625_ = l_Lean_Expr_app___override(v___x_1624_, v_type_1610_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1625_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_);
v___y_1626_ = _res.v0;
v___y_1627_ = _res.v1;
}
if (v___y_1627_ == 0)
{
if (lean_obj_tag(v___y_1626_) == 1)
{
lean_object* v_val_1628_; lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1653_; 
v_val_1628_ = lean_ctor_get(v___y_1626_, 0);
v_isSharedCheck_1653_ = !lean_is_exclusive(v___y_1626_);
if (v_isSharedCheck_1653_ == 0)
{
v___x_1630_ = v___y_1626_;
v_isShared_1631_ = v_isSharedCheck_1653_;
goto v_resetjp_1629_;
}
else
{
lean_inc(v_val_1628_);
lean_dec(v___y_1626_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1653_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v___y_1632_; uint8_t v___y_1633_; 
lean_inc(v_val_1628_);
lean_inc_ref(v_type_1610_);
lean_inc(v_val_1620_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getCharInfo(v_val_1620_, v_type_1610_, v_val_1628_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_);
v___y_1632_ = _res.v0;
v___y_1633_ = _res.v1;
}
if (v___y_1633_ == 0)
{
lean_object* v___y_1634_; uint8_t v___y_1635_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1612_, v_a_1615_);
v___y_1634_ = _res.v0;
v___y_1635_ = _res.v1;
}
if (v___y_1635_ == 0)
{
lean_object* v_ncSemirings_1636_; lean_object* v_inst_x3f_1637_; uint8_t v_symbolic_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___f_1642_; lean_object* v___x_1643_; lean_object* v___y_1644_; uint8_t v___y_1645_; 
v_ncSemirings_1636_ = lean_ctor_get(v___y_1634_, 4);
lean_inc_ref(v_ncSemirings_1636_);
lean_dec(v___y_1634_);
v_inst_x3f_1637_ = lean_ctor_get(v___y_1632_, 0);
lean_inc(v_inst_x3f_1637_);
v_symbolic_1638_ = lean_ctor_get_uint8(v___y_1632_, sizeof(void*)*1);
lean_dec(v___y_1632_);
v___x_1639_ = lean_array_get_size(v_ncSemirings_1636_);
lean_dec_ref(v_ncSemirings_1636_);
v___x_1640_ = lean_box(0);
v___x_1641_ = lean_alloc_ctor(0, 10, 1);
lean_ctor_set(v___x_1641_, 0, v___x_1639_);
lean_ctor_set(v___x_1641_, 1, v_type_1610_);
lean_ctor_set(v___x_1641_, 2, v_val_1620_);
lean_ctor_set(v___x_1641_, 3, v_val_1628_);
lean_ctor_set(v___x_1641_, 4, v_inst_x3f_1637_);
lean_ctor_set(v___x_1641_, 5, v___x_1640_);
lean_ctor_set(v___x_1641_, 6, v___x_1640_);
lean_ctor_set(v___x_1641_, 7, v___x_1640_);
lean_ctor_set(v___x_1641_, 8, v___x_1640_);
lean_ctor_set(v___x_1641_, 9, v___x_1640_);
lean_ctor_set_uint8(v___x_1641_, sizeof(void*)*10, v_symbolic_1638_);
v___f_1642_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommSemiring_x3f___lam__0), 2, 1);
lean_closure_set(v___f_1642_, 0, v___x_1641_);
v___x_1643_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_1643_, v___f_1642_, v_a_1612_);
v___y_1644_ = _res.v0;
v___y_1645_ = _res.v1;
}
if (v___y_1645_ == 0)
{
lean_object* v___x_1647_; 
lean_dec(v___y_1644_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 0, v___x_1639_);
v___x_1647_ = v___x_1630_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v___x_1639_);
v___x_1647_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
uint8_t v_tag_1648_; 
v_tag_1648_ = 0;
struct lean_results_1 _res = {v___x_1647_, v_tag_1648_};
return _res;
}
}
else
{
uint8_t v_tag_1650_; 
lean_del_object(v___x_1630_);
v_tag_1650_ = 1;
struct lean_results_1 _res = {v___y_1644_, v_tag_1650_};
return _res;
}
}
else
{
uint8_t v_tag_1651_; 
lean_dec(v___y_1632_);
lean_del_object(v___x_1630_);
lean_dec(v_val_1628_);
lean_dec(v_val_1620_);
lean_dec_ref(v_type_1610_);
v_tag_1651_ = 1;
struct lean_results_1 _res = {v___y_1634_, v_tag_1651_};
return _res;
}
}
else
{
uint8_t v_tag_1652_; 
lean_del_object(v___x_1630_);
lean_dec(v_val_1628_);
lean_dec(v_val_1620_);
lean_dec_ref(v_type_1610_);
v_tag_1652_ = 1;
struct lean_results_1 _res = {v___y_1632_, v_tag_1652_};
return _res;
}
}
}
else
{
lean_object* v___x_1654_; uint8_t v_tag_1655_; 
lean_dec(v___y_1626_);
lean_dec(v_val_1620_);
lean_dec_ref(v_type_1610_);
v___x_1654_ = lean_box(0);
v_tag_1655_ = 0;
struct lean_results_1 _res = {v___x_1654_, v_tag_1655_};
return _res;
}
}
else
{
uint8_t v_tag_1656_; 
lean_dec(v_val_1620_);
lean_dec_ref(v_type_1610_);
v_tag_1656_ = 1;
struct lean_results_1 _res = {v___y_1626_, v_tag_1656_};
return _res;
}
}
else
{
lean_object* v___x_1657_; uint8_t v_tag_1658_; 
lean_dec(v___y_1618_);
lean_dec_ref(v_type_1610_);
v___x_1657_ = lean_box(0);
v_tag_1658_ = 0;
struct lean_results_1 _res = {v___x_1657_, v_tag_1658_};
return _res;
}
}
else
{
uint8_t v_tag_1659_; 
lean_dec_ref(v_type_1610_);
v_tag_1659_ = 1;
struct lean_results_1 _res = {v___y_1618_, v_tag_1659_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommSemiring_x3f___boxed(lean_object* v_type_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_){
_start:
{
lean_object* v_res_1668_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommSemiring_x3f(v_type_1660_, v_a_1661_, v_a_1662_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_);
v_res_1668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1668_, 0, _res.v0);
}
lean_dec(v_a_1666_);
lean_dec_ref(v_a_1665_);
lean_dec(v_a_1664_);
lean_dec_ref(v_a_1663_);
lean_dec(v_a_1662_);
lean_dec_ref(v_a_1661_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_homoType_x3f(lean_object* v_00_u03b1_1669_, lean_object* v_00_u03b2_1670_, lean_object* v_00_u03b3_1671_){
_start:
{
size_t v___x_1672_; size_t v___x_1673_; uint8_t v___x_1674_; 
v___x_1672_ = lean_ptr_addr(v_00_u03b1_1669_);
v___x_1673_ = lean_ptr_addr(v_00_u03b2_1670_);
v___x_1674_ = lean_usize_dec_eq(v___x_1672_, v___x_1673_);
if (v___x_1674_ == 0)
{
lean_object* v___x_1675_; 
lean_dec_ref(v_00_u03b1_1669_);
v___x_1675_ = lean_box(0);
return v___x_1675_;
}
else
{
size_t v___x_1676_; size_t v___x_1677_; uint8_t v___x_1678_; 
v___x_1676_ = lean_ptr_addr(v_00_u03b1_1669_);
v___x_1677_ = lean_ptr_addr(v_00_u03b3_1671_);
v___x_1678_ = lean_usize_dec_eq(v___x_1676_, v___x_1677_);
if (v___x_1678_ == 0)
{
lean_object* v___x_1679_; 
lean_dec_ref(v_00_u03b1_1669_);
v___x_1679_ = lean_box(0);
return v___x_1679_;
}
else
{
lean_object* v___x_1680_; 
v___x_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1680_, 0, v_00_u03b1_1669_);
return v___x_1680_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_homoType_x3f___boxed(lean_object* v_00_u03b1_1681_, lean_object* v_00_u03b2_1682_, lean_object* v_00_u03b3_1683_){
_start:
{
lean_object* v_res_1684_; 
v_res_1684_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_00_u03b1_1681_, v_00_u03b2_1682_, v_00_u03b3_1683_);
lean_dec_ref(v_00_u03b3_1683_);
lean_dec_ref(v_00_u03b2_1682_);
return v_res_1684_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_classify_x3f_go(lean_object* v_type_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_){
_start:
{
lean_object* v___y_1693_; uint8_t v___y_1694_; 
lean_inc_ref(v_type_1685_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommRing_x3f(v_type_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_);
v___y_1693_ = _res.v0;
v___y_1694_ = _res.v1;
}
if (v___y_1694_ == 0)
{
if (lean_obj_tag(v___y_1693_) == 1)
{
lean_object* v_val_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1703_; 
lean_dec_ref(v_type_1685_);
v_val_1695_ = lean_ctor_get(v___y_1693_, 0);
v_isSharedCheck_1703_ = !lean_is_exclusive(v___y_1693_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1697_ = v___y_1693_;
v_isShared_1698_ = v_isSharedCheck_1703_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_val_1695_);
lean_dec(v___y_1693_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1703_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1700_; 
if (v_isShared_1698_ == 0)
{
lean_ctor_set_tag(v___x_1697_, 0);
v___x_1700_ = v___x_1697_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_val_1695_);
v___x_1700_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
uint8_t v_tag_1701_; 
v_tag_1701_ = 0;
struct lean_results_1 _res = {v___x_1700_, v_tag_1701_};
return _res;
}
}
}
else
{
lean_object* v___y_1704_; uint8_t v___y_1705_; 
lean_dec(v___y_1693_);
lean_inc_ref(v_type_1685_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommRing_x3f(v_type_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_);
v___y_1704_ = _res.v0;
v___y_1705_ = _res.v1;
}
if (v___y_1705_ == 0)
{
if (lean_obj_tag(v___y_1704_) == 1)
{
lean_object* v_val_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_1714_; 
lean_dec_ref(v_type_1685_);
v_val_1706_ = lean_ctor_get(v___y_1704_, 0);
v_isSharedCheck_1714_ = !lean_is_exclusive(v___y_1704_);
if (v_isSharedCheck_1714_ == 0)
{
v___x_1708_ = v___y_1704_;
v_isShared_1709_ = v_isSharedCheck_1714_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_val_1706_);
lean_dec(v___y_1704_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_1714_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
lean_object* v___x_1711_; 
if (v_isShared_1709_ == 0)
{
v___x_1711_ = v___x_1708_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v_val_1706_);
v___x_1711_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
uint8_t v_tag_1712_; 
v_tag_1712_ = 0;
struct lean_results_1 _res = {v___x_1711_, v_tag_1712_};
return _res;
}
}
}
else
{
lean_object* v___y_1715_; uint8_t v___y_1716_; 
lean_dec(v___y_1704_);
lean_inc_ref(v_type_1685_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCommSemiring_x3f(v_type_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_);
v___y_1715_ = _res.v0;
v___y_1716_ = _res.v1;
}
if (v___y_1716_ == 0)
{
if (lean_obj_tag(v___y_1715_) == 1)
{
lean_object* v_val_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1725_; 
lean_dec_ref(v_type_1685_);
v_val_1717_ = lean_ctor_get(v___y_1715_, 0);
v_isSharedCheck_1725_ = !lean_is_exclusive(v___y_1715_);
if (v_isSharedCheck_1725_ == 0)
{
v___x_1719_ = v___y_1715_;
v_isShared_1720_ = v_isSharedCheck_1725_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_val_1717_);
lean_dec(v___y_1715_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1725_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1722_; 
if (v_isShared_1720_ == 0)
{
lean_ctor_set_tag(v___x_1719_, 2);
v___x_1722_ = v___x_1719_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v_val_1717_);
v___x_1722_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
uint8_t v_tag_1723_; 
v_tag_1723_ = 0;
struct lean_results_1 _res = {v___x_1722_, v_tag_1723_};
return _res;
}
}
}
else
{
lean_object* v___y_1726_; uint8_t v___y_1727_; 
lean_dec(v___y_1715_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryNonCommSemiring_x3f(v_type_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_);
v___y_1726_ = _res.v0;
v___y_1727_ = _res.v1;
}
if (v___y_1727_ == 0)
{
if (lean_obj_tag(v___y_1726_) == 1)
{
lean_object* v_val_1728_; lean_object* v___x_1730_; uint8_t v_isShared_1731_; uint8_t v_isSharedCheck_1736_; 
v_val_1728_ = lean_ctor_get(v___y_1726_, 0);
v_isSharedCheck_1736_ = !lean_is_exclusive(v___y_1726_);
if (v_isSharedCheck_1736_ == 0)
{
v___x_1730_ = v___y_1726_;
v_isShared_1731_ = v_isSharedCheck_1736_;
goto v_resetjp_1729_;
}
else
{
lean_inc(v_val_1728_);
lean_dec(v___y_1726_);
v___x_1730_ = lean_box(0);
v_isShared_1731_ = v_isSharedCheck_1736_;
goto v_resetjp_1729_;
}
v_resetjp_1729_:
{
lean_object* v___x_1733_; 
if (v_isShared_1731_ == 0)
{
lean_ctor_set_tag(v___x_1730_, 3);
v___x_1733_ = v___x_1730_;
goto v_reusejp_1732_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v_val_1728_);
v___x_1733_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1732_;
}
v_reusejp_1732_:
{
uint8_t v_tag_1734_; 
v_tag_1734_ = 0;
struct lean_results_1 _res = {v___x_1733_, v_tag_1734_};
return _res;
}
}
}
else
{
lean_object* v___x_1737_; uint8_t v_tag_1738_; 
lean_dec(v___y_1726_);
v___x_1737_ = lean_box(4);
v_tag_1738_ = 0;
struct lean_results_1 _res = {v___x_1737_, v_tag_1738_};
return _res;
}
}
else
{
uint8_t v_tag_1739_; 
v_tag_1739_ = 1;
struct lean_results_1 _res = {v___y_1726_, v_tag_1739_};
return _res;
}
}
}
else
{
uint8_t v_tag_1740_; 
lean_dec_ref(v_type_1685_);
v_tag_1740_ = 1;
struct lean_results_1 _res = {v___y_1715_, v_tag_1740_};
return _res;
}
}
}
else
{
uint8_t v_tag_1741_; 
lean_dec_ref(v_type_1685_);
v_tag_1741_ = 1;
struct lean_results_1 _res = {v___y_1704_, v_tag_1741_};
return _res;
}
}
}
else
{
uint8_t v_tag_1742_; 
lean_dec_ref(v_type_1685_);
v_tag_1742_ = 1;
struct lean_results_1 _res = {v___y_1693_, v_tag_1742_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_classify_x3f_go___boxed(lean_object* v_type_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_){
_start:
{
lean_object* v_res_1751_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_classify_x3f_go(v_type_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_);
v_res_1751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1751_, 0, _res.v0);
}
lean_dec(v_a_1749_);
lean_dec_ref(v_a_1748_);
lean_dec(v_a_1747_);
lean_dec_ref(v_a_1746_);
lean_dec(v_a_1745_);
lean_dec_ref(v_a_1744_);
return v_res_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classify_x3f___lam__0(lean_object* v_type_1752_, lean_object* v_a_1753_, lean_object* v_s_1754_){
_start:
{
lean_object* v_exp_1755_; lean_object* v_rings_1756_; lean_object* v_semirings_1757_; lean_object* v_ncRings_1758_; lean_object* v_ncSemirings_1759_; lean_object* v_typeClassify_1760_; lean_object* v_orders_1761_; lean_object* v_typeOrderClassify_1762_; lean_object* v_modules_1763_; lean_object* v_typeModuleClassify_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1772_; 
v_exp_1755_ = lean_ctor_get(v_s_1754_, 0);
v_rings_1756_ = lean_ctor_get(v_s_1754_, 1);
v_semirings_1757_ = lean_ctor_get(v_s_1754_, 2);
v_ncRings_1758_ = lean_ctor_get(v_s_1754_, 3);
v_ncSemirings_1759_ = lean_ctor_get(v_s_1754_, 4);
v_typeClassify_1760_ = lean_ctor_get(v_s_1754_, 5);
v_orders_1761_ = lean_ctor_get(v_s_1754_, 6);
v_typeOrderClassify_1762_ = lean_ctor_get(v_s_1754_, 7);
v_modules_1763_ = lean_ctor_get(v_s_1754_, 8);
v_typeModuleClassify_1764_ = lean_ctor_get(v_s_1754_, 9);
v_isSharedCheck_1772_ = !lean_is_exclusive(v_s_1754_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1766_ = v_s_1754_;
v_isShared_1767_ = v_isSharedCheck_1772_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_typeModuleClassify_1764_);
lean_inc(v_modules_1763_);
lean_inc(v_typeOrderClassify_1762_);
lean_inc(v_orders_1761_);
lean_inc(v_typeClassify_1760_);
lean_inc(v_ncSemirings_1759_);
lean_inc(v_ncRings_1758_);
lean_inc(v_semirings_1757_);
lean_inc(v_rings_1756_);
lean_inc(v_exp_1755_);
lean_dec(v_s_1754_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1772_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1768_; lean_object* v___x_1770_; 
v___x_1768_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1___redArg(v_typeClassify_1760_, v_type_1752_, v_a_1753_);
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 5, v___x_1768_);
v___x_1770_ = v___x_1766_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_exp_1755_);
lean_ctor_set(v_reuseFailAlloc_1771_, 1, v_rings_1756_);
lean_ctor_set(v_reuseFailAlloc_1771_, 2, v_semirings_1757_);
lean_ctor_set(v_reuseFailAlloc_1771_, 3, v_ncRings_1758_);
lean_ctor_set(v_reuseFailAlloc_1771_, 4, v_ncSemirings_1759_);
lean_ctor_set(v_reuseFailAlloc_1771_, 5, v___x_1768_);
lean_ctor_set(v_reuseFailAlloc_1771_, 6, v_orders_1761_);
lean_ctor_set(v_reuseFailAlloc_1771_, 7, v_typeOrderClassify_1762_);
lean_ctor_set(v_reuseFailAlloc_1771_, 8, v_modules_1763_);
lean_ctor_set(v_reuseFailAlloc_1771_, 9, v_typeModuleClassify_1764_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
return v___x_1770_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_classify_x3f(lean_object* v_type_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_){
_start:
{
lean_object* v___y_1781_; uint8_t v___y_1782_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1775_, v_a_1778_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
if (v___y_1782_ == 0)
{
lean_object* v_typeClassify_1783_; lean_object* v___x_1784_; 
v_typeClassify_1783_ = lean_ctor_get(v___y_1781_, 5);
lean_inc_ref(v_typeClassify_1783_);
lean_dec(v___y_1781_);
v___x_1784_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___redArg(v_typeClassify_1783_, v_type_1773_);
lean_dec_ref(v_typeClassify_1783_);
if (lean_obj_tag(v___x_1784_) == 1)
{
lean_object* v_val_1785_; uint8_t v_tag_1786_; 
lean_dec_ref(v_type_1773_);
v_val_1785_ = lean_ctor_get(v___x_1784_, 0);
lean_inc(v_val_1785_);
lean_dec_ref_known(v___x_1784_, 1);
v_tag_1786_ = 0;
struct lean_results_1 _res = {v_val_1785_, v_tag_1786_};
return _res;
}
else
{
lean_object* v___y_1787_; uint8_t v___y_1788_; 
lean_dec(v___x_1784_);
lean_inc_ref(v_type_1773_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_classify_x3f_go(v_type_1773_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
lean_object* v___f_1789_; lean_object* v___x_1790_; lean_object* v___y_1791_; uint8_t v___y_1792_; 
lean_inc(v___y_1787_);
v___f_1789_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_classify_x3f___lam__0), 3, 2);
lean_closure_set(v___f_1789_, 0, v_type_1773_);
lean_closure_set(v___f_1789_, 1, v___y_1787_);
v___x_1790_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_1790_, v___f_1789_, v_a_1775_);
v___y_1791_ = _res.v0;
v___y_1792_ = _res.v1;
}
if (v___y_1792_ == 0)
{
uint8_t v_tag_1793_; 
lean_dec(v___y_1791_);
v_tag_1793_ = 0;
struct lean_results_1 _res = {v___y_1787_, v_tag_1793_};
return _res;
}
else
{
uint8_t v_tag_1794_; 
lean_dec(v___y_1787_);
v_tag_1794_ = 1;
struct lean_results_1 _res = {v___y_1791_, v_tag_1794_};
return _res;
}
}
else
{
lean_dec_ref(v_type_1773_);
struct lean_results_1 _res = {v___y_1787_, v___y_1788_};
return _res;
}
}
}
else
{
uint8_t v_tag_1795_; 
lean_dec_ref(v_type_1773_);
v_tag_1795_ = 1;
struct lean_results_1 _res = {v___y_1781_, v_tag_1795_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classify_x3f___boxed(lean_object* v_type_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_){
_start:
{
lean_object* v_res_1804_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_classify_x3f(v_type_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_);
v_res_1804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1804_, 0, _res.v0);
}
lean_dec(v_a_1802_);
lean_dec_ref(v_a_1801_);
lean_dec(v_a_1800_);
lean_dec_ref(v_a_1799_);
lean_dec(v_a_1798_);
lean_dec_ref(v_a_1797_);
return v_res_1804_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_canonFn(lean_object* v_fn_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_){
_start:
{
lean_object* v___y_1813_; uint8_t v___y_1814_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v_fn_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
v___y_1813_ = _res.v0;
v___y_1814_ = _res.v1;
}
if (v___y_1814_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_1813_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
}
else
{
struct lean_results_1 _res = {v___y_1813_, v___y_1814_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_canonFn___boxed(lean_object* v_fn_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_){
_start:
{
lean_object* v_res_1825_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_canonFn(v_fn_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_, v_a_1822_, v_a_1823_);
v_res_1825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1825_, 0, _res.v0);
}
lean_dec(v_a_1823_);
lean_dec_ref(v_a_1822_);
lean_dec(v_a_1821_);
lean_dec_ref(v_a_1820_);
lean_dec(v_a_1819_);
lean_dec_ref(v_a_1818_);
return v_res_1825_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg(lean_object* v_u_1831_, lean_object* v_type_1832_, lean_object* v_semiringInst_1833_, lean_object* v_leInst_1834_, lean_object* v_ltInst_1835_, lean_object* v_isPreorderInst_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
v___x_1843_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___closed__1));
v___x_1844_ = lean_box(0);
v___x_1845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1845_, 0, v_u_1831_);
lean_ctor_set(v___x_1845_, 1, v___x_1844_);
v___x_1846_ = l_Lean_mkConst(v___x_1843_, v___x_1845_);
v___x_1847_ = l_Lean_mkApp5(v___x_1846_, v_type_1832_, v_semiringInst_1833_, v_leInst_1834_, v_ltInst_1835_, v_isPreorderInst_1836_);
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1847_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg___boxed(lean_object* v_u_1850_, lean_object* v_type_1851_, lean_object* v_semiringInst_1852_, lean_object* v_leInst_1853_, lean_object* v_ltInst_1854_, lean_object* v_isPreorderInst_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v_res_1862_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg(v_u_1850_, v_type_1851_, v_semiringInst_1852_, v_leInst_1853_, v_ltInst_1854_, v_isPreorderInst_1855_, v_a_1856_, v_a_1857_, v_a_1858_, v_a_1859_, v_a_1860_);
v_res_1862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1862_, 0, _res.v0);
}
lean_dec(v_a_1860_);
lean_dec_ref(v_a_1859_);
lean_dec(v_a_1858_);
lean_dec_ref(v_a_1857_);
lean_dec(v_a_1856_);
return v_res_1862_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f(lean_object* v_u_1863_, lean_object* v_type_1864_, lean_object* v_semiringInst_1865_, lean_object* v_leInst_1866_, lean_object* v_ltInst_1867_, lean_object* v_isPreorderInst_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_){
_start:
{
return l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg(v_u_1863_, v_type_1864_, v_semiringInst_1865_, v_leInst_1866_, v_ltInst_1867_, v_isPreorderInst_1868_, v_a_1870_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___boxed(lean_object* v_u_1878_, lean_object* v_type_1879_, lean_object* v_semiringInst_1880_, lean_object* v_leInst_1881_, lean_object* v_ltInst_1882_, lean_object* v_isPreorderInst_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_){
_start:
{
lean_object* v_res_1891_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f(v_u_1878_, v_type_1879_, v_semiringInst_1880_, v_leInst_1881_, v_ltInst_1882_, v_isPreorderInst_1883_, v_a_1884_, v_a_1885_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_);
v_res_1891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1891_, 0, _res.v0);
}
lean_dec(v_a_1889_);
lean_dec_ref(v_a_1888_);
lean_dec(v_a_1887_);
lean_dec_ref(v_a_1886_);
lean_dec(v_a_1885_);
lean_dec_ref(v_a_1884_);
return v_res_1891_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f_spec__0(lean_object* v_msg_1892_){
_start:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
v___x_1893_ = l_Lean_instInhabitedExpr;
v___x_1894_ = lean_panic_fn_borrowed(v___x_1893_, v_msg_1892_);
return v___x_1894_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___lam__0(lean_object* v___x_1895_, lean_object* v_s_1896_){
_start:
{
lean_object* v_exp_1897_; lean_object* v_rings_1898_; lean_object* v_semirings_1899_; lean_object* v_ncRings_1900_; lean_object* v_ncSemirings_1901_; lean_object* v_typeClassify_1902_; lean_object* v_orders_1903_; lean_object* v_typeOrderClassify_1904_; lean_object* v_modules_1905_; lean_object* v_typeModuleClassify_1906_; lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1914_; 
v_exp_1897_ = lean_ctor_get(v_s_1896_, 0);
v_rings_1898_ = lean_ctor_get(v_s_1896_, 1);
v_semirings_1899_ = lean_ctor_get(v_s_1896_, 2);
v_ncRings_1900_ = lean_ctor_get(v_s_1896_, 3);
v_ncSemirings_1901_ = lean_ctor_get(v_s_1896_, 4);
v_typeClassify_1902_ = lean_ctor_get(v_s_1896_, 5);
v_orders_1903_ = lean_ctor_get(v_s_1896_, 6);
v_typeOrderClassify_1904_ = lean_ctor_get(v_s_1896_, 7);
v_modules_1905_ = lean_ctor_get(v_s_1896_, 8);
v_typeModuleClassify_1906_ = lean_ctor_get(v_s_1896_, 9);
v_isSharedCheck_1914_ = !lean_is_exclusive(v_s_1896_);
if (v_isSharedCheck_1914_ == 0)
{
v___x_1908_ = v_s_1896_;
v_isShared_1909_ = v_isSharedCheck_1914_;
goto v_resetjp_1907_;
}
else
{
lean_inc(v_typeModuleClassify_1906_);
lean_inc(v_modules_1905_);
lean_inc(v_typeOrderClassify_1904_);
lean_inc(v_orders_1903_);
lean_inc(v_typeClassify_1902_);
lean_inc(v_ncSemirings_1901_);
lean_inc(v_ncRings_1900_);
lean_inc(v_semirings_1899_);
lean_inc(v_rings_1898_);
lean_inc(v_exp_1897_);
lean_dec(v_s_1896_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1914_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v___x_1910_; lean_object* v___x_1912_; 
v___x_1910_ = lean_array_push(v_orders_1903_, v___x_1895_);
if (v_isShared_1909_ == 0)
{
lean_ctor_set(v___x_1908_, 6, v___x_1910_);
v___x_1912_ = v___x_1908_;
goto v_reusejp_1911_;
}
else
{
lean_object* v_reuseFailAlloc_1913_; 
v_reuseFailAlloc_1913_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1913_, 0, v_exp_1897_);
lean_ctor_set(v_reuseFailAlloc_1913_, 1, v_rings_1898_);
lean_ctor_set(v_reuseFailAlloc_1913_, 2, v_semirings_1899_);
lean_ctor_set(v_reuseFailAlloc_1913_, 3, v_ncRings_1900_);
lean_ctor_set(v_reuseFailAlloc_1913_, 4, v_ncSemirings_1901_);
lean_ctor_set(v_reuseFailAlloc_1913_, 5, v_typeClassify_1902_);
lean_ctor_set(v_reuseFailAlloc_1913_, 6, v___x_1910_);
lean_ctor_set(v_reuseFailAlloc_1913_, 7, v_typeOrderClassify_1904_);
lean_ctor_set(v_reuseFailAlloc_1913_, 8, v_modules_1905_);
lean_ctor_set(v_reuseFailAlloc_1913_, 9, v_typeModuleClassify_1906_);
v___x_1912_ = v_reuseFailAlloc_1913_;
goto v_reusejp_1911_;
}
v_reusejp_1911_:
{
return v___x_1912_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f(lean_object* v_type_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_){
_start:
{
lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___y_1941_; uint8_t v___y_1942_; 
v___x_1937_ = l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default;
v___x_1938_ = l_Lean_Meta_Sym_Arith_instInhabitedRing_default;
v___x_1939_ = l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default;
v___x_1940_ = l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default;
lean_inc_ref(v_type_1929_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel_x3f(v_type_1929_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_1941_ = _res.v0;
v___y_1942_ = _res.v1;
}
if (v___y_1942_ == 0)
{
if (lean_obj_tag(v___y_1941_) == 1)
{
lean_object* v_val_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_2122_; 
v_val_1943_ = lean_ctor_get(v___y_1941_, 0);
v_isSharedCheck_2122_ = !lean_is_exclusive(v___y_1941_);
if (v_isSharedCheck_2122_ == 0)
{
v___x_1945_ = v___y_1941_;
v_isShared_1946_ = v_isSharedCheck_2122_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_val_1943_);
lean_dec(v___y_1941_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_2122_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___y_1952_; uint8_t v___y_1953_; 
v___x_1947_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__1));
v___x_1948_ = lean_box(0);
lean_inc(v_val_1943_);
v___x_1949_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1949_, 0, v_val_1943_);
lean_ctor_set(v___x_1949_, 1, v___x_1948_);
lean_inc_ref(v___x_1949_);
v___x_1950_ = l_Lean_mkConst(v___x_1947_, v___x_1949_);
lean_inc_ref(v_type_1929_);
v___x_1951_ = l_Lean_Expr_app___override(v___x_1950_, v_type_1929_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1951_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_1952_ = _res.v0;
v___y_1953_ = _res.v1;
}
if (v___y_1953_ == 0)
{
if (lean_obj_tag(v___y_1952_) == 1)
{
lean_object* v_val_1954_; lean_object* v___y_1955_; uint8_t v___y_1956_; 
v_val_1954_ = lean_ctor_get(v___y_1952_, 0);
lean_inc(v_val_1954_);
lean_inc_ref(v___y_1952_);
lean_inc_ref(v_type_1929_);
lean_inc(v_val_1943_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f(v_val_1943_, v_type_1929_, v___y_1952_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_1955_ = _res.v0;
v___y_1956_ = _res.v1;
}
if (v___y_1956_ == 0)
{
if (lean_obj_tag(v___y_1955_) == 1)
{
lean_object* v_val_1957_; lean_object* v___x_1959_; uint8_t v_isShared_1960_; uint8_t v_isSharedCheck_2115_; 
v_val_1957_ = lean_ctor_get(v___y_1955_, 0);
v_isSharedCheck_2115_ = !lean_is_exclusive(v___y_1955_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_1959_ = v___y_1955_;
v_isShared_1960_ = v_isSharedCheck_2115_;
goto v_resetjp_1958_;
}
else
{
lean_inc(v_val_1957_);
lean_dec(v___y_1955_);
v___x_1959_ = lean_box(0);
v_isShared_1960_ = v_isSharedCheck_2115_;
goto v_resetjp_1958_;
}
v_resetjp_1958_:
{
lean_object* v___y_1961_; uint8_t v___y_1962_; 
lean_inc_ref(v___y_1952_);
lean_inc_ref(v_type_1929_);
lean_inc(v_val_1943_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f(v_val_1943_, v_type_1929_, v___y_1952_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_1961_ = _res.v0;
v___y_1962_ = _res.v1;
}
if (v___y_1962_ == 0)
{
lean_object* v___y_1963_; uint8_t v___y_1964_; 
lean_inc_ref(v___y_1952_);
lean_inc_ref(v_type_1929_);
lean_inc(v_val_1943_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsLinearPreorderInst_x3f(v_val_1943_, v_type_1929_, v___y_1952_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_1963_ = _res.v0;
v___y_1964_ = _res.v1;
}
if (v___y_1964_ == 0)
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___y_1968_; uint8_t v___y_1969_; 
v___x_1965_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__3));
lean_inc_ref(v___x_1949_);
v___x_1966_ = l_Lean_mkConst(v___x_1965_, v___x_1949_);
lean_inc_ref(v_type_1929_);
v___x_1967_ = l_Lean_Expr_app___override(v___x_1966_, v_type_1929_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1967_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_1968_ = _res.v0;
v___y_1969_ = _res.v1;
}
if (v___y_1969_ == 0)
{
lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___y_1973_; uint8_t v___y_1974_; 
v___x_1970_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__5));
lean_inc_ref(v___x_1949_);
v___x_1971_ = l_Lean_mkConst(v___x_1970_, v___x_1949_);
lean_inc(v_val_1954_);
lean_inc_ref(v_type_1929_);
v___x_1972_ = l_Lean_mkAppB(v___x_1971_, v_type_1929_, v_val_1954_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_canonFn(v___x_1972_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_1973_ = _res.v0;
v___y_1974_ = _res.v1;
}
if (v___y_1974_ == 0)
{
lean_object* v___y_1976_; lean_object* v___y_1977_; lean_object* v_fst_1978_; lean_object* v_fst_1979_; uint8_t v_fst_1980_; lean_object* v_fst_1981_; lean_object* v_fst_1982_; uint8_t v_snd_1983_; lean_object* v___y_1984_; lean_object* v___y_1985_; lean_object* v_fst_2002_; lean_object* v_snd_2003_; lean_object* v___y_2004_; lean_object* v___y_2005_; 
if (lean_obj_tag(v___y_1968_) == 1)
{
lean_object* v_val_2009_; lean_object* v___y_2010_; uint8_t v___y_2011_; 
v_val_2009_ = lean_ctor_get(v___y_1968_, 0);
lean_inc_ref(v___y_1968_);
lean_inc_ref(v_type_1929_);
lean_inc(v_val_1943_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f(v_val_1943_, v_type_1929_, v___y_1968_, v___y_1952_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_2010_ = _res.v0;
v___y_2011_ = _res.v1;
}
if (v___y_2011_ == 0)
{
if (!lean_is_scalar(v___y_2010_))
{
lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___y_2015_; uint8_t v___y_2016_; 
v___x_2012_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___closed__7));
v___x_2013_ = l_Lean_mkConst(v___x_2012_, v___x_1949_);
lean_inc(v_val_2009_);
lean_inc_ref(v_type_1929_);
v___x_2014_ = l_Lean_mkAppB(v___x_2013_, v_type_1929_, v_val_2009_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_canonFn(v___x_2014_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_2015_ = _res.v0;
v___y_2016_ = _res.v1;
}
if (v___y_2016_ == 0)
{
lean_object* v___x_2018_; 
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 0, v___y_2015_);
v___x_2018_ = v___x_1945_;
goto v_reusejp_2017_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v___y_2015_);
v___x_2018_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2017_;
}
v_reusejp_2017_:
{
uint8_t v___x_2019_; uint8_t v___x_2020_; lean_object* v___y_2021_; uint8_t v___y_2022_; 
v___x_2019_ = 0;
v___x_2020_ = 1;
lean_inc_ref(v_type_1929_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_classify_x3f(v_type_1929_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_2021_ = _res.v0;
v___y_2022_ = _res.v1;
}
if (v___y_2022_ == 0)
{
switch(lean_obj_tag(v___y_2021_))
{
case 0:
{
lean_object* v_id_2023_; lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2044_; 
v_id_2023_ = lean_ctor_get(v___y_2021_, 0);
v_isSharedCheck_2044_ = !lean_is_exclusive(v___y_2021_);
if (v_isSharedCheck_2044_ == 0)
{
v___x_2025_ = v___y_2021_;
v_isShared_2026_ = v_isSharedCheck_2044_;
goto v_resetjp_2024_;
}
else
{
lean_inc(v_id_2023_);
lean_dec(v___y_2021_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2044_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
lean_object* v___y_2027_; uint8_t v___y_2028_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1931_, v_a_1934_);
v___y_2027_ = _res.v0;
v___y_2028_ = _res.v1;
}
if (v___y_2028_ == 0)
{
lean_object* v_rings_2029_; lean_object* v___x_2030_; lean_object* v_toRing_2031_; lean_object* v_ringInst_2032_; lean_object* v_semiringInst_2033_; lean_object* v___y_2034_; uint8_t v___y_2035_; 
v_rings_2029_ = lean_ctor_get(v___y_2027_, 1);
lean_inc_ref(v_rings_2029_);
lean_dec(v___y_2027_);
v___x_2030_ = lean_array_get(v___x_1937_, v_rings_2029_, v_id_2023_);
lean_dec_ref(v_rings_2029_);
v_toRing_2031_ = lean_ctor_get(v___x_2030_, 0);
lean_inc_ref(v_toRing_2031_);
lean_dec(v___x_2030_);
v_ringInst_2032_ = lean_ctor_get(v_toRing_2031_, 3);
lean_inc_ref(v_ringInst_2032_);
v_semiringInst_2033_ = lean_ctor_get(v_toRing_2031_, 4);
lean_inc_ref(v_semiringInst_2033_);
lean_dec_ref(v_toRing_2031_);
lean_inc(v_val_1957_);
lean_inc(v_val_2009_);
lean_inc(v_val_1954_);
lean_inc_ref(v_type_1929_);
lean_inc(v_val_1943_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg(v_val_1943_, v_type_1929_, v_semiringInst_2033_, v_val_1954_, v_val_2009_, v_val_1957_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_2034_ = _res.v0;
v___y_2035_ = _res.v1;
}
if (v___y_2035_ == 0)
{
if (lean_obj_tag(v___y_2034_) == 1)
{
lean_object* v___x_2037_; 
if (v_isShared_2026_ == 0)
{
lean_ctor_set_tag(v___x_2025_, 1);
v___x_2037_ = v___x_2025_;
goto v_reusejp_2036_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_id_2023_);
v___x_2037_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2036_;
}
v_reusejp_2036_:
{
lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2038_ = lean_box(0);
v___x_2039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2039_, 0, v_ringInst_2032_);
v___y_1976_ = v___y_2010_;
v___y_1977_ = v___x_2018_;
v_fst_1978_ = v___x_2037_;
v_fst_1979_ = v___x_2038_;
v_fst_1980_ = v___x_2020_;
v_fst_1981_ = v___x_2039_;
v_fst_1982_ = v___y_2034_;
v_snd_1983_ = v___x_2020_;
v___y_1984_ = v_a_1931_;
v___y_1985_ = v_a_1934_;
goto v___jp_1975_;
}
}
else
{
lean_object* v___x_2041_; 
lean_dec(v___y_2034_);
lean_dec_ref(v_ringInst_2032_);
lean_del_object(v___x_2025_);
lean_dec(v_id_2023_);
v___x_2041_ = lean_box(0);
v___y_1976_ = v___y_2010_;
v___y_1977_ = v___x_2018_;
v_fst_1978_ = v___x_2041_;
v_fst_1979_ = v___x_2041_;
v_fst_1980_ = v___x_2020_;
v_fst_1981_ = v___x_2041_;
v_fst_1982_ = v___x_2041_;
v_snd_1983_ = v___x_2020_;
v___y_1984_ = v_a_1931_;
v___y_1985_ = v_a_1934_;
goto v___jp_1975_;
}
}
else
{
uint8_t v_tag_2042_; 
lean_dec_ref(v_ringInst_2032_);
lean_del_object(v___x_2025_);
lean_dec(v_id_2023_);
lean_dec_ref(v___x_2018_);
lean_dec_ref_known(v___y_2010_, 1);
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2042_ = 1;
struct lean_results_1 _res = {v___y_2034_, v_tag_2042_};
return _res;
}
}
else
{
uint8_t v_tag_2043_; 
lean_del_object(v___x_2025_);
lean_dec(v_id_2023_);
lean_dec_ref(v___x_2018_);
lean_dec_ref_known(v___y_2010_, 1);
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2043_ = 1;
struct lean_results_1 _res = {v___y_2027_, v_tag_2043_};
return _res;
}
}
}
case 1:
{
lean_object* v_id_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2065_; 
v_id_2045_ = lean_ctor_get(v___y_2021_, 0);
v_isSharedCheck_2065_ = !lean_is_exclusive(v___y_2021_);
if (v_isSharedCheck_2065_ == 0)
{
v___x_2047_ = v___y_2021_;
v_isShared_2048_ = v_isSharedCheck_2065_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_id_2045_);
lean_dec(v___y_2021_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2065_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v___y_2049_; uint8_t v___y_2050_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1931_, v_a_1934_);
v___y_2049_ = _res.v0;
v___y_2050_ = _res.v1;
}
if (v___y_2050_ == 0)
{
lean_object* v_ncRings_2051_; lean_object* v___x_2052_; lean_object* v_ringInst_2053_; lean_object* v_semiringInst_2054_; lean_object* v___y_2055_; uint8_t v___y_2056_; 
v_ncRings_2051_ = lean_ctor_get(v___y_2049_, 3);
lean_inc_ref(v_ncRings_2051_);
lean_dec(v___y_2049_);
v___x_2052_ = lean_array_get(v___x_1938_, v_ncRings_2051_, v_id_2045_);
lean_dec_ref(v_ncRings_2051_);
v_ringInst_2053_ = lean_ctor_get(v___x_2052_, 3);
lean_inc_ref(v_ringInst_2053_);
v_semiringInst_2054_ = lean_ctor_get(v___x_2052_, 4);
lean_inc_ref(v_semiringInst_2054_);
lean_dec(v___x_2052_);
lean_inc(v_val_1957_);
lean_inc(v_val_2009_);
lean_inc(v_val_1954_);
lean_inc_ref(v_type_1929_);
lean_inc(v_val_1943_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg(v_val_1943_, v_type_1929_, v_semiringInst_2054_, v_val_1954_, v_val_2009_, v_val_1957_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_2055_ = _res.v0;
v___y_2056_ = _res.v1;
}
if (v___y_2056_ == 0)
{
if (lean_obj_tag(v___y_2055_) == 1)
{
lean_object* v___x_2058_; 
if (v_isShared_2048_ == 0)
{
v___x_2058_ = v___x_2047_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v_id_2045_);
v___x_2058_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2059_ = lean_box(0);
v___x_2060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2060_, 0, v_ringInst_2053_);
v___y_1976_ = v___y_2010_;
v___y_1977_ = v___x_2018_;
v_fst_1978_ = v___x_2058_;
v_fst_1979_ = v___x_2059_;
v_fst_1980_ = v___x_2020_;
v_fst_1981_ = v___x_2060_;
v_fst_1982_ = v___y_2055_;
v_snd_1983_ = v___x_2019_;
v___y_1984_ = v_a_1931_;
v___y_1985_ = v_a_1934_;
goto v___jp_1975_;
}
}
else
{
lean_object* v___x_2062_; 
lean_dec(v___y_2055_);
lean_dec_ref(v_ringInst_2053_);
lean_del_object(v___x_2047_);
lean_dec(v_id_2045_);
v___x_2062_ = lean_box(0);
v___y_1976_ = v___y_2010_;
v___y_1977_ = v___x_2018_;
v_fst_1978_ = v___x_2062_;
v_fst_1979_ = v___x_2062_;
v_fst_1980_ = v___x_2020_;
v_fst_1981_ = v___x_2062_;
v_fst_1982_ = v___x_2062_;
v_snd_1983_ = v___x_2019_;
v___y_1984_ = v_a_1931_;
v___y_1985_ = v_a_1934_;
goto v___jp_1975_;
}
}
else
{
uint8_t v_tag_2063_; 
lean_dec_ref(v_ringInst_2053_);
lean_del_object(v___x_2047_);
lean_dec(v_id_2045_);
lean_dec_ref(v___x_2018_);
lean_dec_ref_known(v___y_2010_, 1);
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2063_ = 1;
struct lean_results_1 _res = {v___y_2055_, v_tag_2063_};
return _res;
}
}
else
{
uint8_t v_tag_2064_; 
lean_del_object(v___x_2047_);
lean_dec(v_id_2045_);
lean_dec_ref(v___x_2018_);
lean_dec_ref_known(v___y_2010_, 1);
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2064_ = 1;
struct lean_results_1 _res = {v___y_2049_, v_tag_2064_};
return _res;
}
}
}
case 2:
{
lean_object* v_id_2066_; lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2085_; 
v_id_2066_ = lean_ctor_get(v___y_2021_, 0);
v_isSharedCheck_2085_ = !lean_is_exclusive(v___y_2021_);
if (v_isSharedCheck_2085_ == 0)
{
v___x_2068_ = v___y_2021_;
v_isShared_2069_ = v_isSharedCheck_2085_;
goto v_resetjp_2067_;
}
else
{
lean_inc(v_id_2066_);
lean_dec(v___y_2021_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2085_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v___y_2070_; uint8_t v___y_2071_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1931_, v_a_1934_);
v___y_2070_ = _res.v0;
v___y_2071_ = _res.v1;
}
if (v___y_2071_ == 0)
{
lean_object* v_semirings_2072_; lean_object* v___x_2073_; lean_object* v_toSemiring_2074_; lean_object* v_semiringInst_2075_; lean_object* v___y_2076_; uint8_t v___y_2077_; 
v_semirings_2072_ = lean_ctor_get(v___y_2070_, 2);
lean_inc_ref(v_semirings_2072_);
lean_dec(v___y_2070_);
v___x_2073_ = lean_array_get(v___x_1939_, v_semirings_2072_, v_id_2066_);
lean_dec_ref(v_semirings_2072_);
v_toSemiring_2074_ = lean_ctor_get(v___x_2073_, 0);
lean_inc_ref(v_toSemiring_2074_);
lean_dec(v___x_2073_);
v_semiringInst_2075_ = lean_ctor_get(v_toSemiring_2074_, 3);
lean_inc_ref(v_semiringInst_2075_);
lean_dec_ref(v_toSemiring_2074_);
lean_inc(v_val_1957_);
lean_inc(v_val_2009_);
lean_inc(v_val_1954_);
lean_inc_ref(v_type_1929_);
lean_inc(v_val_1943_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg(v_val_1943_, v_type_1929_, v_semiringInst_2075_, v_val_1954_, v_val_2009_, v_val_1957_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_2076_ = _res.v0;
v___y_2077_ = _res.v1;
}
if (v___y_2077_ == 0)
{
if (lean_obj_tag(v___y_2076_) == 1)
{
lean_object* v___x_2078_; lean_object* v___x_2080_; 
v___x_2078_ = lean_box(0);
if (v_isShared_2069_ == 0)
{
lean_ctor_set_tag(v___x_2068_, 1);
v___x_2080_ = v___x_2068_;
goto v_reusejp_2079_;
}
else
{
lean_object* v_reuseFailAlloc_2081_; 
v_reuseFailAlloc_2081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2081_, 0, v_id_2066_);
v___x_2080_ = v_reuseFailAlloc_2081_;
goto v_reusejp_2079_;
}
v_reusejp_2079_:
{
v___y_1976_ = v___y_2010_;
v___y_1977_ = v___x_2018_;
v_fst_1978_ = v___x_2078_;
v_fst_1979_ = v___x_2080_;
v_fst_1980_ = v___x_2020_;
v_fst_1981_ = v___x_2078_;
v_fst_1982_ = v___y_2076_;
v_snd_1983_ = v___x_2019_;
v___y_1984_ = v_a_1931_;
v___y_1985_ = v_a_1934_;
goto v___jp_1975_;
}
}
else
{
lean_object* v___x_2082_; 
lean_dec(v___y_2076_);
lean_del_object(v___x_2068_);
lean_dec(v_id_2066_);
v___x_2082_ = lean_box(0);
v___y_1976_ = v___y_2010_;
v___y_1977_ = v___x_2018_;
v_fst_1978_ = v___x_2082_;
v_fst_1979_ = v___x_2082_;
v_fst_1980_ = v___x_2020_;
v_fst_1981_ = v___x_2082_;
v_fst_1982_ = v___x_2082_;
v_snd_1983_ = v___x_2019_;
v___y_1984_ = v_a_1931_;
v___y_1985_ = v_a_1934_;
goto v___jp_1975_;
}
}
else
{
uint8_t v_tag_2083_; 
lean_del_object(v___x_2068_);
lean_dec(v_id_2066_);
lean_dec_ref(v___x_2018_);
lean_dec_ref_known(v___y_2010_, 1);
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2083_ = 1;
struct lean_results_1 _res = {v___y_2076_, v_tag_2083_};
return _res;
}
}
else
{
uint8_t v_tag_2084_; 
lean_del_object(v___x_2068_);
lean_dec(v_id_2066_);
lean_dec_ref(v___x_2018_);
lean_dec_ref_known(v___y_2010_, 1);
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2084_ = 1;
struct lean_results_1 _res = {v___y_2070_, v_tag_2084_};
return _res;
}
}
}
case 3:
{
lean_object* v_id_2086_; lean_object* v___x_2088_; uint8_t v_isShared_2089_; uint8_t v_isSharedCheck_2104_; 
v_id_2086_ = lean_ctor_get(v___y_2021_, 0);
v_isSharedCheck_2104_ = !lean_is_exclusive(v___y_2021_);
if (v_isSharedCheck_2104_ == 0)
{
v___x_2088_ = v___y_2021_;
v_isShared_2089_ = v_isSharedCheck_2104_;
goto v_resetjp_2087_;
}
else
{
lean_inc(v_id_2086_);
lean_dec(v___y_2021_);
v___x_2088_ = lean_box(0);
v_isShared_2089_ = v_isSharedCheck_2104_;
goto v_resetjp_2087_;
}
v_resetjp_2087_:
{
lean_object* v___y_2090_; uint8_t v___y_2091_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_1931_, v_a_1934_);
v___y_2090_ = _res.v0;
v___y_2091_ = _res.v1;
}
if (v___y_2091_ == 0)
{
lean_object* v_ncSemirings_2092_; lean_object* v___x_2093_; lean_object* v_semiringInst_2094_; lean_object* v___y_2095_; uint8_t v___y_2096_; 
v_ncSemirings_2092_ = lean_ctor_get(v___y_2090_, 4);
lean_inc_ref(v_ncSemirings_2092_);
lean_dec(v___y_2090_);
v___x_2093_ = lean_array_get(v___x_1940_, v_ncSemirings_2092_, v_id_2086_);
lean_dec_ref(v_ncSemirings_2092_);
v_semiringInst_2094_ = lean_ctor_get(v___x_2093_, 3);
lean_inc_ref(v_semiringInst_2094_);
lean_dec(v___x_2093_);
lean_inc(v_val_1957_);
lean_inc(v_val_2009_);
lean_inc(v_val_1954_);
lean_inc_ref(v_type_1929_);
lean_inc(v_val_1943_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_mkOrderedRingInst_x3f___redArg(v_val_1943_, v_type_1929_, v_semiringInst_2094_, v_val_1954_, v_val_2009_, v_val_1957_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_, v_a_1935_);
v___y_2095_ = _res.v0;
v___y_2096_ = _res.v1;
}
if (v___y_2096_ == 0)
{
if (lean_obj_tag(v___y_2095_) == 1)
{
lean_object* v___x_2097_; lean_object* v___x_2099_; 
v___x_2097_ = lean_box(0);
if (v_isShared_2089_ == 0)
{
lean_ctor_set_tag(v___x_2088_, 1);
v___x_2099_ = v___x_2088_;
goto v_reusejp_2098_;
}
else
{
lean_object* v_reuseFailAlloc_2100_; 
v_reuseFailAlloc_2100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2100_, 0, v_id_2086_);
v___x_2099_ = v_reuseFailAlloc_2100_;
goto v_reusejp_2098_;
}
v_reusejp_2098_:
{
v___y_1976_ = v___y_2010_;
v___y_1977_ = v___x_2018_;
v_fst_1978_ = v___x_2097_;
v_fst_1979_ = v___x_2099_;
v_fst_1980_ = v___x_2019_;
v_fst_1981_ = v___x_2097_;
v_fst_1982_ = v___y_2095_;
v_snd_1983_ = v___x_2019_;
v___y_1984_ = v_a_1931_;
v___y_1985_ = v_a_1934_;
goto v___jp_1975_;
}
}
else
{
lean_object* v___x_2101_; 
lean_dec(v___y_2095_);
lean_del_object(v___x_2088_);
lean_dec(v_id_2086_);
v___x_2101_ = lean_box(0);
v___y_1976_ = v___y_2010_;
v___y_1977_ = v___x_2018_;
v_fst_1978_ = v___x_2101_;
v_fst_1979_ = v___x_2101_;
v_fst_1980_ = v___x_2020_;
v_fst_1981_ = v___x_2101_;
v_fst_1982_ = v___x_2101_;
v_snd_1983_ = v___x_2019_;
v___y_1984_ = v_a_1931_;
v___y_1985_ = v_a_1934_;
goto v___jp_1975_;
}
}
else
{
uint8_t v_tag_2102_; 
lean_del_object(v___x_2088_);
lean_dec(v_id_2086_);
lean_dec_ref(v___x_2018_);
lean_dec_ref_known(v___y_2010_, 1);
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2102_ = 1;
struct lean_results_1 _res = {v___y_2095_, v_tag_2102_};
return _res;
}
}
else
{
uint8_t v_tag_2103_; 
lean_del_object(v___x_2088_);
lean_dec(v_id_2086_);
lean_dec_ref(v___x_2018_);
lean_dec_ref_known(v___y_2010_, 1);
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2103_ = 1;
struct lean_results_1 _res = {v___y_2090_, v_tag_2103_};
return _res;
}
}
}
case 4:
{
lean_object* v___x_2105_; 
v___x_2105_ = lean_box(0);
v___y_1976_ = v___y_2010_;
v___y_1977_ = v___x_2018_;
v_fst_1978_ = v___x_2105_;
v_fst_1979_ = v___x_2105_;
v_fst_1980_ = v___x_2020_;
v_fst_1981_ = v___x_2105_;
v_fst_1982_ = v___x_2105_;
v_snd_1983_ = v___x_2019_;
v___y_1984_ = v_a_1931_;
v___y_1985_ = v_a_1934_;
goto v___jp_1975_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_2106_; 
lean_dec_ref(v___x_2018_);
lean_dec_ref_known(v___y_2010_, 1);
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2106_ = 1;
struct lean_results_1 _res = {v___y_2021_, v_tag_2106_};
return _res;
}
}
}
else
{
uint8_t v_tag_2108_; 
lean_dec_ref_known(v___y_2010_, 1);
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_del_object(v___x_1945_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2108_ = 1;
struct lean_results_1 _res = {v___y_2015_, v_tag_2108_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
v_fst_2002_ = v___y_2010_;
v_snd_2003_ = v___y_2010_;
v___y_2004_ = v_a_1931_;
v___y_2005_ = v_a_1934_;
goto v___jp_2001_;
}
}
else
{
uint8_t v_tag_2109_; 
lean_dec_ref_known(v___y_1968_, 1);
lean_dec(v___y_1973_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2109_ = 1;
struct lean_results_1 _res = {v___y_2010_, v_tag_2109_};
return _res;
}
}
else
{
lean_object* v___x_2110_; 
lean_dec_ref_known(v___y_1952_, 1);
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
v___x_2110_ = lean_box(0);
v_fst_2002_ = v___x_2110_;
v_snd_2003_ = v___x_2110_;
v___y_2004_ = v_a_1931_;
v___y_2005_ = v_a_1934_;
goto v___jp_2001_;
}
v___jp_1975_:
{
lean_object* v___y_1986_; uint8_t v___y_1987_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_1984_, v___y_1985_);
v___y_1986_ = _res.v0;
v___y_1987_ = _res.v1;
}
if (v___y_1987_ == 0)
{
lean_object* v_orders_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___f_1991_; lean_object* v___x_1992_; lean_object* v___y_1993_; uint8_t v___y_1994_; 
v_orders_1988_ = lean_ctor_get(v___y_1986_, 6);
lean_inc_ref(v_orders_1988_);
lean_dec(v___y_1986_);
v___x_1989_ = lean_array_get_size(v_orders_1988_);
lean_dec_ref(v_orders_1988_);
v___x_1990_ = lean_alloc_ctor(0, 15, 2);
lean_ctor_set(v___x_1990_, 0, v___x_1989_);
lean_ctor_set(v___x_1990_, 1, v_type_1929_);
lean_ctor_set(v___x_1990_, 2, v_val_1943_);
lean_ctor_set(v___x_1990_, 3, v_val_1957_);
lean_ctor_set(v___x_1990_, 4, v_val_1954_);
lean_ctor_set(v___x_1990_, 5, v___y_1968_);
lean_ctor_set(v___x_1990_, 6, v___y_1961_);
lean_ctor_set(v___x_1990_, 7, v___y_1963_);
lean_ctor_set(v___x_1990_, 8, v___y_1976_);
lean_ctor_set(v___x_1990_, 9, v_fst_1978_);
lean_ctor_set(v___x_1990_, 10, v_fst_1979_);
lean_ctor_set(v___x_1990_, 11, v_fst_1981_);
lean_ctor_set(v___x_1990_, 12, v_fst_1982_);
lean_ctor_set(v___x_1990_, 13, v___y_1973_);
lean_ctor_set(v___x_1990_, 14, v___y_1977_);
lean_ctor_set_uint8(v___x_1990_, sizeof(void*)*15, v_snd_1983_);
lean_ctor_set_uint8(v___x_1990_, sizeof(void*)*15 + 1, v_fst_1980_);
v___f_1991_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___lam__0), 2, 1);
lean_closure_set(v___f_1991_, 0, v___x_1990_);
v___x_1992_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_1992_, v___f_1991_, v___y_1984_);
v___y_1993_ = _res.v0;
v___y_1994_ = _res.v1;
}
if (v___y_1994_ == 0)
{
lean_object* v___x_1996_; 
lean_dec(v___y_1993_);
if (v_isShared_1960_ == 0)
{
lean_ctor_set(v___x_1959_, 0, v___x_1989_);
v___x_1996_ = v___x_1959_;
goto v_reusejp_1995_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v___x_1989_);
v___x_1996_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1995_;
}
v_reusejp_1995_:
{
uint8_t v_tag_1997_; 
v_tag_1997_ = 0;
struct lean_results_1 _res = {v___x_1996_, v_tag_1997_};
return _res;
}
}
else
{
uint8_t v_tag_1999_; 
lean_del_object(v___x_1959_);
v_tag_1999_ = 1;
struct lean_results_1 _res = {v___y_1993_, v_tag_1999_};
return _res;
}
}
else
{
uint8_t v_tag_2000_; 
lean_dec(v_fst_1982_);
lean_dec(v_fst_1981_);
lean_dec(v_fst_1979_);
lean_dec(v_fst_1978_);
lean_dec(v___y_1977_);
lean_dec(v___y_1976_);
lean_dec(v___y_1973_);
lean_dec(v___y_1968_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2000_ = 1;
struct lean_results_1 _res = {v___y_1986_, v_tag_2000_};
return _res;
}
}
v___jp_2001_:
{
uint8_t v___x_2006_; lean_object* v___x_2007_; uint8_t v___x_2008_; 
v___x_2006_ = 1;
v___x_2007_ = lean_box(0);
v___x_2008_ = 0;
lean_inc_n(v_fst_2002_, 2);
v___y_1976_ = v_fst_2002_;
v___y_1977_ = v_snd_2003_;
v_fst_1978_ = v___x_2007_;
v_fst_1979_ = v___x_2007_;
v_fst_1980_ = v___x_2006_;
v_fst_1981_ = v_fst_2002_;
v_fst_1982_ = v_fst_2002_;
v_snd_1983_ = v___x_2008_;
v___y_1984_ = v___y_2004_;
v___y_1985_ = v___y_2005_;
goto v___jp_1975_;
}
}
else
{
uint8_t v_tag_2111_; 
lean_dec(v___y_1968_);
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec_ref_known(v___y_1952_, 1);
lean_dec(v_val_1954_);
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2111_ = 1;
struct lean_results_1 _res = {v___y_1973_, v_tag_2111_};
return _res;
}
}
else
{
uint8_t v_tag_2112_; 
lean_dec(v___y_1963_);
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec_ref_known(v___y_1952_, 1);
lean_dec(v_val_1954_);
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2112_ = 1;
struct lean_results_1 _res = {v___y_1968_, v_tag_2112_};
return _res;
}
}
else
{
uint8_t v_tag_2113_; 
lean_dec(v___y_1961_);
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec_ref_known(v___y_1952_, 1);
lean_dec(v_val_1954_);
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2113_ = 1;
struct lean_results_1 _res = {v___y_1963_, v_tag_2113_};
return _res;
}
}
else
{
uint8_t v_tag_2114_; 
lean_del_object(v___x_1959_);
lean_dec(v_val_1957_);
lean_dec(v_val_1954_);
lean_dec_ref_known(v___y_1952_, 1);
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2114_ = 1;
struct lean_results_1 _res = {v___y_1961_, v_tag_2114_};
return _res;
}
}
}
else
{
lean_object* v___x_2116_; uint8_t v_tag_2117_; 
lean_dec(v___y_1955_);
lean_dec_ref_known(v___y_1952_, 1);
lean_dec(v_val_1954_);
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v___x_2116_ = lean_box(0);
v_tag_2117_ = 0;
struct lean_results_1 _res = {v___x_2116_, v_tag_2117_};
return _res;
}
}
else
{
uint8_t v_tag_2118_; 
lean_dec_ref_known(v___y_1952_, 1);
lean_dec(v_val_1954_);
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2118_ = 1;
struct lean_results_1 _res = {v___y_1955_, v_tag_2118_};
return _res;
}
}
else
{
lean_object* v___x_2119_; uint8_t v_tag_2120_; 
lean_dec(v___y_1952_);
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v___x_2119_ = lean_box(0);
v_tag_2120_ = 0;
struct lean_results_1 _res = {v___x_2119_, v_tag_2120_};
return _res;
}
}
else
{
uint8_t v_tag_2121_; 
lean_dec_ref_known(v___x_1949_, 2);
lean_del_object(v___x_1945_);
lean_dec(v_val_1943_);
lean_dec_ref(v_type_1929_);
v_tag_2121_ = 1;
struct lean_results_1 _res = {v___y_1952_, v_tag_2121_};
return _res;
}
}
}
else
{
lean_object* v___x_2123_; uint8_t v_tag_2124_; 
lean_dec(v___y_1941_);
lean_dec_ref(v_type_1929_);
v___x_2123_ = lean_box(0);
v_tag_2124_ = 0;
struct lean_results_1 _res = {v___x_2123_, v_tag_2124_};
return _res;
}
}
else
{
uint8_t v_tag_2125_; 
lean_dec_ref(v_type_1929_);
v_tag_2125_ = 1;
struct lean_results_1 _res = {v___y_1941_, v_tag_2125_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f___boxed(lean_object* v_type_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_){
_start:
{
lean_object* v_res_2134_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f(v_type_2126_, v_a_2127_, v_a_2128_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_);
v_res_2134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2134_, 0, _res.v0);
}
lean_dec(v_a_2132_);
lean_dec_ref(v_a_2131_);
lean_dec(v_a_2130_);
lean_dec_ref(v_a_2129_);
lean_dec(v_a_2128_);
lean_dec_ref(v_a_2127_);
return v_res_2134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyOrder_x3f___lam__0(lean_object* v_type_2135_, lean_object* v_a_2136_, lean_object* v_s_2137_){
_start:
{
lean_object* v_exp_2138_; lean_object* v_rings_2139_; lean_object* v_semirings_2140_; lean_object* v_ncRings_2141_; lean_object* v_ncSemirings_2142_; lean_object* v_typeClassify_2143_; lean_object* v_orders_2144_; lean_object* v_typeOrderClassify_2145_; lean_object* v_modules_2146_; lean_object* v_typeModuleClassify_2147_; lean_object* v___x_2149_; uint8_t v_isShared_2150_; uint8_t v_isSharedCheck_2155_; 
v_exp_2138_ = lean_ctor_get(v_s_2137_, 0);
v_rings_2139_ = lean_ctor_get(v_s_2137_, 1);
v_semirings_2140_ = lean_ctor_get(v_s_2137_, 2);
v_ncRings_2141_ = lean_ctor_get(v_s_2137_, 3);
v_ncSemirings_2142_ = lean_ctor_get(v_s_2137_, 4);
v_typeClassify_2143_ = lean_ctor_get(v_s_2137_, 5);
v_orders_2144_ = lean_ctor_get(v_s_2137_, 6);
v_typeOrderClassify_2145_ = lean_ctor_get(v_s_2137_, 7);
v_modules_2146_ = lean_ctor_get(v_s_2137_, 8);
v_typeModuleClassify_2147_ = lean_ctor_get(v_s_2137_, 9);
v_isSharedCheck_2155_ = !lean_is_exclusive(v_s_2137_);
if (v_isSharedCheck_2155_ == 0)
{
v___x_2149_ = v_s_2137_;
v_isShared_2150_ = v_isSharedCheck_2155_;
goto v_resetjp_2148_;
}
else
{
lean_inc(v_typeModuleClassify_2147_);
lean_inc(v_modules_2146_);
lean_inc(v_typeOrderClassify_2145_);
lean_inc(v_orders_2144_);
lean_inc(v_typeClassify_2143_);
lean_inc(v_ncSemirings_2142_);
lean_inc(v_ncRings_2141_);
lean_inc(v_semirings_2140_);
lean_inc(v_rings_2139_);
lean_inc(v_exp_2138_);
lean_dec(v_s_2137_);
v___x_2149_ = lean_box(0);
v_isShared_2150_ = v_isSharedCheck_2155_;
goto v_resetjp_2148_;
}
v_resetjp_2148_:
{
lean_object* v___x_2151_; lean_object* v___x_2153_; 
v___x_2151_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__1___redArg(v_typeOrderClassify_2145_, v_type_2135_, v_a_2136_);
if (v_isShared_2150_ == 0)
{
lean_ctor_set(v___x_2149_, 7, v___x_2151_);
v___x_2153_ = v___x_2149_;
goto v_reusejp_2152_;
}
else
{
lean_object* v_reuseFailAlloc_2154_; 
v_reuseFailAlloc_2154_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2154_, 0, v_exp_2138_);
lean_ctor_set(v_reuseFailAlloc_2154_, 1, v_rings_2139_);
lean_ctor_set(v_reuseFailAlloc_2154_, 2, v_semirings_2140_);
lean_ctor_set(v_reuseFailAlloc_2154_, 3, v_ncRings_2141_);
lean_ctor_set(v_reuseFailAlloc_2154_, 4, v_ncSemirings_2142_);
lean_ctor_set(v_reuseFailAlloc_2154_, 5, v_typeClassify_2143_);
lean_ctor_set(v_reuseFailAlloc_2154_, 6, v_orders_2144_);
lean_ctor_set(v_reuseFailAlloc_2154_, 7, v___x_2151_);
lean_ctor_set(v_reuseFailAlloc_2154_, 8, v_modules_2146_);
lean_ctor_set(v_reuseFailAlloc_2154_, 9, v_typeModuleClassify_2147_);
v___x_2153_ = v_reuseFailAlloc_2154_;
goto v_reusejp_2152_;
}
v_reusejp_2152_:
{
return v___x_2153_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_classifyOrder_x3f(lean_object* v_type_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_){
_start:
{
lean_object* v___y_2164_; uint8_t v___y_2165_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_2158_, v_a_2161_);
v___y_2164_ = _res.v0;
v___y_2165_ = _res.v1;
}
if (v___y_2165_ == 0)
{
lean_object* v_typeOrderClassify_2166_; lean_object* v___x_2167_; 
v_typeOrderClassify_2166_ = lean_ctor_get(v___y_2164_, 7);
lean_inc_ref(v_typeOrderClassify_2166_);
lean_dec(v___y_2164_);
v___x_2167_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryCacheAndCommRing_x3f_spec__0___redArg(v_typeOrderClassify_2166_, v_type_2156_);
lean_dec_ref(v_typeOrderClassify_2166_);
if (lean_obj_tag(v___x_2167_) == 1)
{
lean_object* v_val_2168_; uint8_t v_tag_2169_; 
lean_dec_ref(v_type_2156_);
v_val_2168_ = lean_ctor_get(v___x_2167_, 0);
lean_inc(v_val_2168_);
lean_dec_ref_known(v___x_2167_, 1);
v_tag_2169_ = 0;
struct lean_results_1 _res = {v_val_2168_, v_tag_2169_};
return _res;
}
else
{
lean_object* v___y_2170_; uint8_t v___y_2171_; 
lean_dec(v___x_2167_);
lean_inc_ref(v_type_2156_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Classify_0__Lean_Meta_Sym_Arith_tryOrder_x3f(v_type_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
if (v___y_2171_ == 0)
{
lean_object* v___f_2172_; lean_object* v___x_2173_; lean_object* v___y_2174_; uint8_t v___y_2175_; 
lean_inc(v___y_2170_);
v___f_2172_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_classifyOrder_x3f___lam__0), 3, 2);
lean_closure_set(v___f_2172_, 0, v_type_2156_);
lean_closure_set(v___f_2172_, 1, v___y_2170_);
v___x_2173_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_2173_, v___f_2172_, v_a_2158_);
v___y_2174_ = _res.v0;
v___y_2175_ = _res.v1;
}
if (v___y_2175_ == 0)
{
uint8_t v_tag_2176_; 
lean_dec(v___y_2174_);
v_tag_2176_ = 0;
struct lean_results_1 _res = {v___y_2170_, v_tag_2176_};
return _res;
}
else
{
uint8_t v_tag_2177_; 
lean_dec(v___y_2170_);
v_tag_2177_ = 1;
struct lean_results_1 _res = {v___y_2174_, v_tag_2177_};
return _res;
}
}
else
{
lean_dec_ref(v_type_2156_);
struct lean_results_1 _res = {v___y_2170_, v___y_2171_};
return _res;
}
}
}
else
{
uint8_t v_tag_2178_; 
lean_dec_ref(v_type_2156_);
v_tag_2178_ = 1;
struct lean_results_1 _res = {v___y_2164_, v_tag_2178_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyOrder_x3f___boxed(lean_object* v_type_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_){
_start:
{
lean_object* v_res_2187_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_classifyOrder_x3f(v_type_2179_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_, v_a_2184_, v_a_2185_);
v_res_2187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2187_, 0, _res.v0);
}
lean_dec(v_a_2185_);
lean_dec_ref(v_a_2184_);
lean_dec(v_a_2183_);
lean_dec_ref(v_a_2182_);
lean_dec(v_a_2181_);
lean_dec_ref(v_a_2180_);
return v_res_2187_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Insts(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Canon(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_DecLevel(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Ring(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Classify(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Arith_Insts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Canon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DecLevel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Arith_Classify(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Arith_Insts(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Canon(uint8_t builtin);
lean_object* initialize_Lean_Meta_DecLevel(uint8_t builtin);
lean_object* initialize_Init_Grind_Ring(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Arith_Classify(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Arith_Insts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Canon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_DecLevel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Classify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Arith_Classify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Arith_Classify(builtin);
}
#ifdef __cplusplus
}
#endif
