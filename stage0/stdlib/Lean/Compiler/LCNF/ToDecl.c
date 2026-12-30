// Lean compiler output
// Module: Lean.Compiler.LCNF.ToDecl
// Imports: public import Lean.Compiler.InitAttr public import Lean.Compiler.LCNF.ToLCNF import Lean.Compiler.Options import Lean.Meta.Transform import Lean.Meta.Match.MatcherInfo import Init.While import Lean.Compiler.ExportAttr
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_mkParam(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedBorrowed(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(uint8_t, lean_object*, uint8_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Compiler_compiler_ignoreBorrowAnnotation;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
struct lean_results_1 l_Lean_Meta_etaExpand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_ConstantInfo_isUnsafe(lean_object*);
lean_object* l_Lean_Compiler_mkUnsafeRecName(lean_object*);
uint8_t l_Lean_isExport(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
extern lean_object* l_Lean_Compiler_compiler_exportBorrowAnnotation;
lean_object* l_Lean_MessageData_ofName(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_etaExpand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_ConstantInfo_levelParams(lean_object*);
lean_object* l_Lean_Compiler_getInlineAttribute_x3f(lean_object*, lean_object*);
lean_object* l_Lean_getExternAttrData_x3f(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_toLCNFType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_hasInitAttr(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_value_x3f(lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_ToLCNF_toLCNF(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseFunDecl___redArg(uint8_t, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Compiler_isUnsafeRecName_x3f(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getDeclInfo_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getDeclInfo_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getDeclInfo_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getDeclInfo_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_declIsNotUnsafe___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_declIsNotUnsafe___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_declIsNotUnsafe(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_declIsNotUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_LCNF_toDecl_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_toDecl_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3(lean_object*);
static lean_once_cell_t l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_toDecl___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_toDecl___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_toDecl___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toDecl___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toDecl___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toDecl___lam__1(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toDecl___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6___redArg(uint8_t, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_toDecl_spec__4(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_toDecl_spec__4___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_toDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " Declaration "};
static const lean_object* l_Lean_Compiler_LCNF_toDecl___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_toDecl___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_toDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 410, .m_capacity = 410, .m_length = 409, .m_data = " is marked as `export` but some of its parameters have borrow annotations.\n Consider using `set_option compiler.ignoreBorrowAnnotation true in` to suppress the borrow annotations in its type,\n or `set_option compiler.exportBorrowAnnotation true in` to make them part of its exported ABI.\n If the declaration is part of an `export`/`extern` pair make sure to mirror the annotations at the `extern` declaration."};
static const lean_object* l_Lean_Compiler_LCNF_toDecl___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_toDecl___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__3;
static const lean_ctor_object l_Lean_Compiler_LCNF_toDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_toDecl___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_toDecl___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_Compiler_LCNF_toDecl___closed__5;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__6;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__7;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__8;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__9;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__10;
static const lean_array_object l_Lean_Compiler_LCNF_toDecl___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_toDecl___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_toDecl___closed__11_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__12;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__13;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__14;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__15;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__16;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__17;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__18;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__19;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__20;
static const lean_string_object l_Lean_Compiler_LCNF_toDecl___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declaration `"};
static const lean_object* l_Lean_Compiler_LCNF_toDecl___closed__21 = (const lean_object*)&l_Lean_Compiler_LCNF_toDecl___closed__21_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__22;
static const lean_string_object l_Lean_Compiler_LCNF_toDecl___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "` does not have a value"};
static const lean_object* l_Lean_Compiler_LCNF_toDecl___closed__23 = (const lean_object*)&l_Lean_Compiler_LCNF_toDecl___closed__23_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__24;
static const lean_ctor_object l_Lean_Compiler_LCNF_toDecl___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_toDecl___closed__25 = (const lean_object*)&l_Lean_Compiler_LCNF_toDecl___closed__25_value;
static const lean_string_object l_Lean_Compiler_LCNF_toDecl___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "` not found"};
static const lean_object* l_Lean_Compiler_LCNF_toDecl___closed__26 = (const lean_object*)&l_Lean_Compiler_LCNF_toDecl___closed__26_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toDecl___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toDecl___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6(uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getDeclInfo_x3f___redArg(lean_object* v_declName_1_, lean_object* v_a_2_){
_start:
{
lean_object* v___x_4_; lean_object* v_env_5_; lean_object* v___x_6_; uint8_t v___x_7_; lean_object* v___x_8_; 
v___x_4_ = lean_st_ref_get(v_a_2_);
v_env_5_ = lean_ctor_get(v___x_4_, 0);
lean_inc_ref(v_env_5_);
lean_dec(v___x_4_);
lean_inc(v_declName_1_);
v___x_6_ = l_Lean_Compiler_mkUnsafeRecName(v_declName_1_);
v___x_7_ = 0;
v___x_8_ = l_Lean_Environment_find_x3f(v_env_5_, v___x_6_, v___x_7_);
lean_dec(v___x_6_);
if (!lean_is_scalar(v___x_8_))
{
uint8_t v_tag_11_; 
lean_dec_ref(v_env_5_);
lean_dec(v_declName_1_);
v_tag_11_ = 0;
struct lean_results_1 _res = {v___x_8_, v_tag_11_};
return _res;
}
else
{
lean_object* v___x_9_; uint8_t v_tag_10_; 
v___x_9_ = l_Lean_Environment_find_x3f(v_env_5_, v_declName_1_, v___x_7_);
lean_dec(v_declName_1_);
lean_dec_ref(v_env_5_);
v_tag_10_ = 0;
struct lean_results_1 _res = {v___x_9_, v_tag_10_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getDeclInfo_x3f___redArg___boxed(lean_object* v_declName_12_, lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
lean_object* v_res_15_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclInfo_x3f___redArg(v_declName_12_, v_a_13_);
v_res_15_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_15_, 0, _res.v0);
}
lean_dec(v_a_13_);
return v_res_15_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_getDeclInfo_x3f(lean_object* v_declName_16_, lean_object* v_a_17_, lean_object* v_a_18_){
_start:
{
return l_Lean_Compiler_LCNF_getDeclInfo_x3f___redArg(v_declName_16_, v_a_18_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getDeclInfo_x3f___boxed(lean_object* v_declName_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_){
_start:
{
lean_object* v_res_26_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclInfo_x3f(v_declName_22_, v_a_23_, v_a_24_);
v_res_26_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_26_, 0, _res.v0);
}
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
return v_res_26_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_declIsNotUnsafe___redArg(lean_object* v_declName_27_, lean_object* v_a_28_){
_start:
{
lean_object* v___x_30_; lean_object* v_env_31_; uint8_t v___x_32_; lean_object* v___x_33_; 
v___x_30_ = lean_st_ref_get(v_a_28_);
v_env_31_ = lean_ctor_get(v___x_30_, 0);
lean_inc_ref(v_env_31_);
lean_dec(v___x_30_);
v___x_32_ = 0;
v___x_33_ = l_Lean_Environment_find_x3f(v_env_31_, v_declName_27_, v___x_32_);
if (lean_obj_tag(v___x_33_) == 1)
{
lean_object* v_val_34_; uint8_t v___x_35_; 
v_val_34_ = lean_ctor_get(v___x_33_, 0);
lean_inc(v_val_34_);
lean_dec_ref_known(v___x_33_, 1);
v___x_35_ = l_Lean_ConstantInfo_isUnsafe(v_val_34_);
if (v___x_35_ == 0)
{
uint8_t v___x_36_; 
v___x_36_ = 1;
if (lean_obj_tag(v_val_34_) == 3)
{
lean_object* v___x_37_; lean_object* v___x_38_; 
lean_dec_ref_known(v_val_34_, 1);
v___x_37_ = l_Lean_Compiler_mkUnsafeRecName(v_declName_27_);
v___x_38_ = l_Lean_Environment_find_x3f(v_env_31_, v___x_37_, v___x_35_);
lean_dec(v___x_37_);
lean_dec_ref(v_env_31_);
if (!lean_is_scalar(v___x_38_))
{
uint8_t v_tag_41_; lean_object* v___x_42_; 
lean_dec_ref_known(v___x_38_, 1);
v_tag_41_ = 0;
v___x_42_ = lean_box(v___x_35_);
struct lean_results_1 _res = {v___x_42_, v_tag_41_};
return _res;
}
else
{
uint8_t v_tag_39_; lean_object* v___x_40_; 
v_tag_39_ = 0;
v___x_40_ = lean_box(v___x_36_);
struct lean_results_1 _res = {v___x_40_, v_tag_39_};
return _res;
}
}
else
{
uint8_t v_tag_43_; lean_object* v___x_44_; 
lean_dec(v_val_34_);
lean_dec_ref(v_env_31_);
lean_dec(v_declName_27_);
v_tag_43_ = 0;
v___x_44_ = lean_box(v___x_36_);
struct lean_results_1 _res = {v___x_44_, v_tag_43_};
return _res;
}
}
else
{
uint8_t v_tag_45_; lean_object* v___x_46_; 
lean_dec(v_val_34_);
lean_dec_ref(v_env_31_);
lean_dec(v_declName_27_);
v_tag_45_ = 0;
v___x_46_ = lean_box(v___x_32_);
struct lean_results_1 _res = {v___x_46_, v_tag_45_};
return _res;
}
}
else
{
uint8_t v___x_47_; uint8_t v_tag_48_; lean_object* v___x_49_; 
lean_dec(v___x_33_);
lean_dec_ref(v_env_31_);
lean_dec(v_declName_27_);
v___x_47_ = 1;
v_tag_48_ = 0;
v___x_49_ = lean_box(v___x_47_);
struct lean_results_1 _res = {v___x_49_, v_tag_48_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_declIsNotUnsafe___redArg___boxed(lean_object* v_declName_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_declIsNotUnsafe___redArg(v_declName_50_, v_a_51_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v_a_51_);
return v_res_53_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_declIsNotUnsafe(lean_object* v_declName_54_, lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
return l_Lean_Compiler_LCNF_declIsNotUnsafe___redArg(v_declName_54_, v_a_56_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_declIsNotUnsafe___boxed(lean_object* v_declName_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_declIsNotUnsafe(v_declName_60_, v_a_61_, v_a_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v_a_62_);
lean_dec_ref(v_a_61_);
return v_res_64_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_LCNF_toDecl_spec__0(lean_object* v_opts_65_, lean_object* v_opt_66_){
_start:
{
lean_object* v_name_67_; lean_object* v_defValue_68_; lean_object* v_map_69_; lean_object* v___x_70_; 
v_name_67_ = lean_ctor_get(v_opt_66_, 0);
v_defValue_68_ = lean_ctor_get(v_opt_66_, 1);
v_map_69_ = lean_ctor_get(v_opts_65_, 0);
v___x_70_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_69_, v_name_67_);
if (!lean_is_scalar(v___x_70_))
{
lean_object* v_val_72_; 
v_val_72_ = lean_ctor_get(v___x_70_, 0);
lean_inc(v_val_72_);
lean_dec_ref_known(v___x_70_, 1);
if (lean_obj_tag(v_val_72_) == 1)
{
uint8_t v_v_73_; 
v_v_73_ = lean_ctor_get_uint8(v_val_72_, 0);
lean_dec_ref_known(v_val_72_, 0);
return v_v_73_;
}
else
{
uint8_t v___x_74_; 
lean_dec(v_val_72_);
v___x_74_ = lean_unbox(v_defValue_68_);
return v___x_74_;
}
}
else
{
uint8_t v___x_71_; 
v___x_71_ = lean_unbox(v_defValue_68_);
return v___x_71_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_toDecl_spec__0___boxed(lean_object* v_opts_75_, lean_object* v_opt_76_){
_start:
{
uint8_t v_res_77_; lean_object* v_r_78_; 
v_res_77_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_toDecl_spec__0(v_opts_75_, v_opt_76_);
lean_dec_ref(v_opt_76_);
lean_dec_ref(v_opts_75_);
v_r_78_ = lean_box(v_res_77_);
return v_r_78_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_79_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_80_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0);
v___x_81_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg(){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__1);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___boxed(lean_object* v___dummy_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg();
return v_res_85_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0(void){
_start:
{
lean_object* v___x_86_; 
v___x_86_ = l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg();
return v___x_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3(lean_object* v_00_u03b2_87_){
_start:
{
lean_object* v___x_88_; 
v___x_88_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0);
return v___x_88_;
}
}
static lean_object* _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_89_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0);
v___x_90_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
return v___x_90_;
}
}
static lean_object* _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_91_ = lean_obj_once(&l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__0, &l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__0_once, _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__0);
v___x_92_ = lean_unsigned_to_nat(0u);
v___x_93_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
lean_ctor_set(v___x_93_, 1, v___x_92_);
lean_ctor_set(v___x_93_, 2, v___x_92_);
lean_ctor_set(v___x_93_, 3, v___x_92_);
lean_ctor_set(v___x_93_, 4, v___x_91_);
lean_ctor_set(v___x_93_, 5, v___x_91_);
lean_ctor_set(v___x_93_, 6, v___x_91_);
lean_ctor_set(v___x_93_, 7, v___x_91_);
lean_ctor_set(v___x_93_, 8, v___x_91_);
lean_ctor_set(v___x_93_, 9, v___x_91_);
lean_ctor_set(v___x_93_, 10, v___x_91_);
return v___x_93_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg(lean_object* v_msg_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_ref_100_; lean_object* v___x_101_; lean_object* v_env_102_; lean_object* v___x_103_; lean_object* v___y_104_; uint8_t v___y_105_; 
v_ref_100_ = lean_ctor_get(v___y_97_, 2);
v___x_101_ = lean_st_ref_get(v___y_98_);
v_env_102_ = lean_ctor_get(v___x_101_, 0);
lean_inc_ref(v_env_102_);
lean_dec(v___x_101_);
v___x_103_ = lean_st_ref_get(v___y_96_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_95_);
v___y_104_ = _res.v0;
v___y_105_ = _res.v1;
}
if (v___y_105_ == 0)
{
lean_object* v_lctx_106_; lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_120_; 
v_lctx_106_ = lean_ctor_get(v___x_103_, 0);
v_isSharedCheck_120_ = !lean_is_exclusive(v___x_103_);
if (v_isSharedCheck_120_ == 0)
{
lean_object* v_unused_121_; 
v_unused_121_ = lean_ctor_get(v___x_103_, 1);
lean_dec(v_unused_121_);
v___x_108_ = v___x_103_;
v_isShared_109_ = v_isSharedCheck_120_;
goto v_resetjp_107_;
}
else
{
lean_inc(v_lctx_106_);
lean_dec(v___x_103_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_120_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
uint8_t v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_116_; 
v___x_110_ = lean_unbox(v___y_104_);
lean_dec(v___y_104_);
v___x_111_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_106_, v___x_110_);
lean_dec_ref(v_lctx_106_);
v___x_112_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_97_);
v___x_113_ = lean_obj_once(&l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__1, &l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__1_once, _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___closed__1);
v___x_114_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_114_, 0, v_env_102_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
lean_ctor_set(v___x_114_, 2, v___x_111_);
lean_ctor_set(v___x_114_, 3, v___x_112_);
if (v_isShared_109_ == 0)
{
lean_ctor_set_tag(v___x_108_, 4);
lean_ctor_set(v___x_108_, 1, v_msg_94_);
lean_ctor_set(v___x_108_, 0, v___x_114_);
v___x_116_ = v___x_108_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v___x_114_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v_msg_94_);
v___x_116_ = v_reuseFailAlloc_119_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
lean_object* v___x_117_; uint8_t v_tag_118_; 
lean_inc(v_ref_100_);
v___x_117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_117_, 0, v_ref_100_);
lean_ctor_set(v___x_117_, 1, v___x_116_);
v_tag_118_ = 1;
struct lean_results_1 _res = {v___x_117_, v_tag_118_};
return _res;
}
}
}
else
{
uint8_t v_tag_122_; 
lean_dec(v___x_103_);
lean_dec_ref(v_env_102_);
lean_dec_ref(v_msg_94_);
v_tag_122_ = 1;
struct lean_results_1 _res = {v___y_104_, v_tag_122_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg___boxed(lean_object* v_msg_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg(v_msg_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_);
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
return v_res_129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5(lean_object* v_00_u03b1_130_, lean_object* v_msg_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
return l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg(v_msg_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___boxed(lean_object* v_00_u03b1_139_, lean_object* v_msg_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5(v_00_u03b1_139_, v_msg_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg___lam__0(lean_object* v_k_147_, lean_object* v_b_148_, lean_object* v_c_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_){
_start:
{
lean_object* v___x_155_; 
lean_inc(v___y_153_);
lean_inc_ref(v___y_152_);
lean_inc(v___y_151_);
lean_inc_ref(v___y_150_);
v___x_155_ = lean_apply_7(v_k_147_, v_b_148_, v_c_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_155_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_155_);
lean_dec_ref(v___x_155_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg___lam__0___boxed(lean_object* v_k_156_, lean_object* v_b_157_, lean_object* v_c_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_){
_start:
{
lean_object* v_res_164_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg___lam__0(v_k_156_, v_b_157_, v_c_158_, v___y_159_, v___y_160_, v___y_161_, v___y_162_);
v_res_164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_164_, 0, _res.v0);
}
lean_dec(v___y_162_);
lean_dec_ref(v___y_161_);
lean_dec(v___y_160_);
lean_dec_ref(v___y_159_);
return v_res_164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg(lean_object* v_e_165_, lean_object* v_k_166_, uint8_t v_cleanupAnnotations_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_){
_start:
{
lean_object* v___f_173_; uint8_t v___x_174_; uint8_t v___x_175_; lean_object* v___x_176_; lean_object* v___y_177_; uint8_t v___y_178_; 
v___f_173_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_173_, 0, v_k_166_);
v___x_174_ = 1;
v___x_175_ = 0;
v___x_176_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_165_, v___x_174_, v___x_175_, v___x_174_, v___x_175_, v___x_176_, v___f_173_, v_cleanupAnnotations_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_);
v___y_177_ = _res.v0;
v___y_178_ = _res.v1;
}
if (v___y_178_ == 0)
{
uint8_t v_tag_179_; 
v_tag_179_ = 0;
struct lean_results_1 _res = {v___y_177_, v_tag_179_};
return _res;
}
else
{
uint8_t v_tag_180_; 
v_tag_180_ = 1;
struct lean_results_1 _res = {v___y_177_, v_tag_180_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg___boxed(lean_object* v_e_181_, lean_object* v_k_182_, lean_object* v_cleanupAnnotations_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_189_; lean_object* v_res_190_; 
v_cleanupAnnotations_boxed_189_ = lean_unbox(v_cleanupAnnotations_183_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg(v_e_181_, v_k_182_, v_cleanupAnnotations_boxed_189_, v___y_184_, v___y_185_, v___y_186_, v___y_187_);
v_res_190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_190_, 0, _res.v0);
}
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
return v_res_190_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7(lean_object* v_00_u03b1_191_, lean_object* v_e_192_, lean_object* v_k_193_, uint8_t v_cleanupAnnotations_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg(v_e_192_, v_k_193_, v_cleanupAnnotations_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___boxed(lean_object* v_00_u03b1_202_, lean_object* v_e_203_, lean_object* v_k_204_, lean_object* v_cleanupAnnotations_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_211_; lean_object* v_res_212_; 
v_cleanupAnnotations_boxed_211_ = lean_unbox(v_cleanupAnnotations_205_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7(v_00_u03b1_202_, v_e_203_, v_k_204_, v_cleanupAnnotations_boxed_211_, v___y_206_, v___y_207_, v___y_208_, v___y_209_);
v_res_212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_212_, 0, _res.v0);
}
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
return v_res_212_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1___redArg(uint8_t v___x_213_, lean_object* v_a_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_){
_start:
{
lean_object* v_snd_220_; 
v_snd_220_ = lean_ctor_get(v_a_214_, 1);
lean_inc(v_snd_220_);
if (lean_obj_tag(v_snd_220_) == 7)
{
lean_object* v_fst_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_242_; 
v_fst_221_ = lean_ctor_get(v_a_214_, 0);
v_isSharedCheck_242_ = !lean_is_exclusive(v_a_214_);
if (v_isSharedCheck_242_ == 0)
{
lean_object* v_unused_243_; 
v_unused_243_ = lean_ctor_get(v_a_214_, 1);
lean_dec(v_unused_243_);
v___x_223_ = v_a_214_;
v_isShared_224_ = v_isSharedCheck_242_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_fst_221_);
lean_dec(v_a_214_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_242_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v_binderName_225_; lean_object* v_binderType_226_; lean_object* v_body_227_; uint8_t v___y_229_; 
v_binderName_225_ = lean_ctor_get(v_snd_220_, 0);
lean_inc(v_binderName_225_);
v_binderType_226_ = lean_ctor_get(v_snd_220_, 1);
lean_inc_ref(v_binderType_226_);
v_body_227_ = lean_ctor_get(v_snd_220_, 2);
lean_inc_ref(v_body_227_);
lean_dec_ref_known(v_snd_220_, 3);
if (v___x_213_ == 0)
{
uint8_t v___x_240_; 
v___x_240_ = l_Lean_isMarkedBorrowed(v_binderType_226_);
v___y_229_ = v___x_240_;
goto v___jp_228_;
}
else
{
uint8_t v___x_241_; 
v___x_241_ = 0;
v___y_229_ = v___x_241_;
goto v___jp_228_;
}
v___jp_228_:
{
uint8_t v___x_230_; lean_object* v___y_231_; uint8_t v___y_232_; 
v___x_230_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkParam(v___x_230_, v_binderName_225_, v_binderType_226_, v___y_229_, v___y_215_, v___y_216_, v___y_217_, v___y_218_);
v___y_231_ = _res.v0;
v___y_232_ = _res.v1;
}
if (v___y_232_ == 0)
{
lean_object* v___x_233_; lean_object* v___x_235_; 
v___x_233_ = lean_array_push(v_fst_221_, v___y_231_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 1, v_body_227_);
lean_ctor_set(v___x_223_, 0, v___x_233_);
v___x_235_ = v___x_223_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___x_233_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v_body_227_);
v___x_235_ = v_reuseFailAlloc_238_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
v_a_214_ = v___x_235_;
goto _start;
}
}
else
{
uint8_t v_tag_239_; 
lean_dec_ref(v_body_227_);
lean_del_object(v___x_223_);
lean_dec(v_fst_221_);
v_tag_239_ = 1;
struct lean_results_1 _res = {v___y_231_, v_tag_239_};
return _res;
}
}
}
}
else
{
lean_object* v_fst_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_252_; 
v_fst_244_ = lean_ctor_get(v_a_214_, 0);
v_isSharedCheck_252_ = !lean_is_exclusive(v_a_214_);
if (v_isSharedCheck_252_ == 0)
{
lean_object* v_unused_253_; 
v_unused_253_ = lean_ctor_get(v_a_214_, 1);
lean_dec(v_unused_253_);
v___x_246_ = v_a_214_;
v_isShared_247_ = v_isSharedCheck_252_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_fst_244_);
lean_dec(v_a_214_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_252_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_249_; 
if (v_isShared_247_ == 0)
{
v___x_249_ = v___x_246_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v_fst_244_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_snd_220_);
v___x_249_ = v_reuseFailAlloc_251_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
uint8_t v_tag_250_; 
v_tag_250_ = 0;
struct lean_results_1 _res = {v___x_249_, v_tag_250_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1___redArg___boxed(lean_object* v___x_254_, lean_object* v_a_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
uint8_t v___x_13155__boxed_261_; lean_object* v_res_262_; 
v___x_13155__boxed_261_ = lean_unbox(v___x_254_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1___redArg(v___x_13155__boxed_261_, v_a_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_);
v_res_262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_262_, 0, _res.v0);
}
lean_dec(v___y_259_);
lean_dec_ref(v___y_258_);
lean_dec(v___y_257_);
lean_dec_ref(v___y_256_);
return v_res_262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toDecl___lam__0(lean_object* v_expr_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; uint8_t v___x_274_; lean_object* v___x_275_; lean_object* v___y_276_; uint8_t v___y_277_; 
v___x_271_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___lam__0___closed__0));
v___x_272_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_268_);
v___x_273_ = l_Lean_Compiler_compiler_ignoreBorrowAnnotation;
v___x_274_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_toDecl_spec__0(v___x_272_, v___x_273_);
lean_dec_ref(v___x_272_);
v___x_275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_275_, 0, v___x_271_);
lean_ctor_set(v___x_275_, 1, v_expr_265_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1___redArg(v___x_274_, v___x_275_, v___y_266_, v___y_267_, v___y_268_, v___y_269_);
v___y_276_ = _res.v0;
v___y_277_ = _res.v1;
}
if (v___y_277_ == 0)
{
lean_object* v_fst_278_; uint8_t v_tag_279_; 
v_fst_278_ = lean_ctor_get(v___y_276_, 0);
lean_inc(v_fst_278_);
lean_dec(v___y_276_);
v_tag_279_ = 0;
struct lean_results_1 _res = {v_fst_278_, v_tag_279_};
return _res;
}
else
{
uint8_t v_tag_280_; 
v_tag_280_ = 1;
struct lean_results_1 _res = {v___y_276_, v_tag_280_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toDecl___lam__0___boxed(lean_object* v_expr_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_){
_start:
{
lean_object* v_res_287_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toDecl___lam__0(v_expr_281_, v___y_282_, v___y_283_, v___y_284_, v___y_285_);
v_res_287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_287_, 0, _res.v0);
}
lean_dec(v___y_285_);
lean_dec_ref(v___y_284_);
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
return v_res_287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toDecl___lam__1(uint8_t v___x_288_, uint8_t v___x_289_, lean_object* v_xs_290_, lean_object* v_body_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_){
_start:
{
lean_object* v___y_297_; uint8_t v___y_298_; 
{
struct lean_results_1 _res = l_Lean_Meta_etaExpand(v_body_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_);
v___y_297_ = _res.v0;
v___y_298_ = _res.v1;
}
if (v___y_298_ == 0)
{
uint8_t v___x_299_; 
v___x_299_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_xs_290_, v___y_297_, v___x_288_, v___x_289_, v___x_288_, v___x_289_, v___x_299_, v___y_292_, v___y_293_, v___y_294_, v___y_295_);
}
else
{
struct lean_results_1 _res = {v___y_297_, v___y_298_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toDecl___lam__1___boxed(lean_object* v___x_302_, lean_object* v___x_303_, lean_object* v_xs_304_, lean_object* v_body_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_){
_start:
{
uint8_t v___x_13283__boxed_311_; uint8_t v___x_13284__boxed_312_; lean_object* v_res_313_; 
v___x_13283__boxed_311_ = lean_unbox(v___x_302_);
v___x_13284__boxed_312_ = lean_unbox(v___x_303_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toDecl___lam__1(v___x_13283__boxed_311_, v___x_13284__boxed_312_, v_xs_304_, v_body_305_, v___y_306_, v___y_307_, v___y_308_, v___y_309_);
v_res_313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_313_, 0, _res.v0);
}
lean_dec(v___y_309_);
lean_dec_ref(v___y_308_);
lean_dec(v___y_307_);
lean_dec_ref(v___y_306_);
lean_dec_ref(v_xs_304_);
return v_res_313_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6___redArg(uint8_t v___x_314_, size_t v_sz_315_, size_t v_i_316_, lean_object* v_bs_317_, lean_object* v___y_318_){
_start:
{
uint8_t v___x_320_; 
v___x_320_ = lean_usize_dec_lt(v_i_316_, v_sz_315_);
if (v___x_320_ == 0)
{
uint8_t v_tag_321_; 
v_tag_321_ = 0;
struct lean_results_1 _res = {v_bs_317_, v_tag_321_};
return _res;
}
else
{
lean_object* v_v_322_; lean_object* v___x_323_; lean_object* v_bs_x27_324_; uint8_t v___x_325_; lean_object* v___y_326_; uint8_t v___y_327_; 
v_v_322_ = lean_array_uget(v_bs_317_, v_i_316_);
v___x_323_ = lean_unsigned_to_nat(0u);
v_bs_x27_324_ = lean_array_uset(v_bs_317_, v_i_316_, v___x_323_);
v___x_325_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateParamBorrowImp___redArg(v___x_325_, v_v_322_, v___x_314_, v___y_318_);
v___y_326_ = _res.v0;
v___y_327_ = _res.v1;
}
if (v___y_327_ == 0)
{
size_t v___x_328_; size_t v___x_329_; lean_object* v___x_330_; 
v___x_328_ = ((size_t)1ULL);
v___x_329_ = lean_usize_add(v_i_316_, v___x_328_);
v___x_330_ = lean_array_uset(v_bs_x27_324_, v_i_316_, v___y_326_);
v_i_316_ = v___x_329_;
v_bs_317_ = v___x_330_;
goto _start;
}
else
{
uint8_t v_tag_333_; 
lean_dec_ref(v_bs_x27_324_);
v_tag_333_ = 1;
struct lean_results_1 _res = {v___y_326_, v_tag_333_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6___redArg___boxed(lean_object* v___x_334_, lean_object* v_sz_335_, lean_object* v_i_336_, lean_object* v_bs_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
uint8_t v___x_13320__boxed_340_; size_t v_sz_boxed_341_; size_t v_i_boxed_342_; lean_object* v_res_343_; 
v___x_13320__boxed_340_ = lean_unbox(v___x_334_);
v_sz_boxed_341_ = lean_unbox_usize(v_sz_335_);
lean_dec(v_sz_335_);
v_i_boxed_342_ = lean_unbox_usize(v_i_336_);
lean_dec(v_i_336_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6___redArg(v___x_13320__boxed_340_, v_sz_boxed_341_, v_i_boxed_342_, v_bs_337_, v___y_338_);
v_res_343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_343_, 0, _res.v0);
}
lean_dec(v___y_338_);
return v_res_343_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_toDecl_spec__4(lean_object* v_as_344_, size_t v_i_345_, size_t v_stop_346_){
_start:
{
uint8_t v___x_347_; 
v___x_347_ = lean_usize_dec_eq(v_i_345_, v_stop_346_);
if (v___x_347_ == 0)
{
lean_object* v___x_348_; uint8_t v_borrow_349_; 
v___x_348_ = lean_array_uget_borrowed(v_as_344_, v_i_345_);
v_borrow_349_ = lean_ctor_get_uint8(v___x_348_, sizeof(void*)*3);
if (v_borrow_349_ == 0)
{
size_t v___x_350_; size_t v___x_351_; 
v___x_350_ = ((size_t)1ULL);
v___x_351_ = lean_usize_add(v_i_345_, v___x_350_);
v_i_345_ = v___x_351_;
goto _start;
}
else
{
return v_borrow_349_;
}
}
else
{
uint8_t v___x_353_; 
v___x_353_ = 0;
return v___x_353_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_toDecl_spec__4___boxed(lean_object* v_as_354_, lean_object* v_i_355_, lean_object* v_stop_356_){
_start:
{
size_t v_i_boxed_357_; size_t v_stop_boxed_358_; uint8_t v_res_359_; lean_object* v_r_360_; 
v_i_boxed_357_ = lean_unbox_usize(v_i_355_);
lean_dec(v_i_355_);
v_stop_boxed_358_ = lean_unbox_usize(v_stop_356_);
lean_dec(v_stop_356_);
v_res_359_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_toDecl_spec__4(v_as_354_, v_i_boxed_357_, v_stop_boxed_358_);
lean_dec_ref(v_as_354_);
v_r_360_ = lean_box(v_res_359_);
return v_r_360_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0);
v___x_362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_362_, 0, v___x_361_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg(){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg___closed__0);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg___boxed(lean_object* v___dummy_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg();
return v_res_366_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__1(void){
_start:
{
lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_368_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__0));
v___x_369_ = l_Lean_stringToMessageData(v___x_368_);
return v___x_369_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__3(void){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_371_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__2));
v___x_372_ = l_Lean_stringToMessageData(v___x_371_);
return v___x_372_;
}
}
static uint64_t _init_l_Lean_Compiler_LCNF_toDecl___closed__5(void){
_start:
{
lean_object* v___x_379_; uint64_t v___x_380_; 
v___x_379_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__4));
v___x_380_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_379_);
return v___x_380_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__6(void){
_start:
{
uint64_t v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_381_ = lean_uint64_once(&l_Lean_Compiler_LCNF_toDecl___closed__5, &l_Lean_Compiler_LCNF_toDecl___closed__5_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__5);
v___x_382_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__4));
v___x_383_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_383_, 0, v___x_382_);
lean_ctor_set_uint64(v___x_383_, sizeof(void*)*1, v___x_381_);
return v___x_383_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__7(void){
_start:
{
lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_384_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___redArg___closed__0);
v___x_385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
return v___x_385_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__8(void){
_start:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_386_ = lean_unsigned_to_nat(32u);
v___x_387_ = lean_mk_empty_array_with_capacity(v___x_386_);
v___x_388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
return v___x_388_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__9(void){
_start:
{
size_t v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_389_ = ((size_t)5ULL);
v___x_390_ = lean_unsigned_to_nat(0u);
v___x_391_ = lean_unsigned_to_nat(32u);
v___x_392_ = lean_mk_empty_array_with_capacity(v___x_391_);
v___x_393_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__8, &l_Lean_Compiler_LCNF_toDecl___closed__8_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__8);
v___x_394_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_394_, 0, v___x_393_);
lean_ctor_set(v___x_394_, 1, v___x_392_);
lean_ctor_set(v___x_394_, 2, v___x_390_);
lean_ctor_set(v___x_394_, 3, v___x_390_);
lean_ctor_set_usize(v___x_394_, 4, v___x_389_);
return v___x_394_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__10(void){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_395_ = lean_box(1);
v___x_396_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__9, &l_Lean_Compiler_LCNF_toDecl___closed__9_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__9);
v___x_397_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__7, &l_Lean_Compiler_LCNF_toDecl___closed__7_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__7);
v___x_398_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_398_, 0, v___x_397_);
lean_ctor_set(v___x_398_, 1, v___x_396_);
lean_ctor_set(v___x_398_, 2, v___x_395_);
return v___x_398_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__12(void){
_start:
{
uint8_t v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_401_ = 1;
v___x_402_ = lean_unsigned_to_nat(0u);
v___x_403_ = lean_box(0);
v___x_404_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__11));
v___x_405_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__10, &l_Lean_Compiler_LCNF_toDecl___closed__10_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__10);
v___x_406_ = lean_box(1);
v___x_407_ = 0;
v___x_408_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__6, &l_Lean_Compiler_LCNF_toDecl___closed__6_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__6);
v___x_409_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_409_, 0, v___x_408_);
lean_ctor_set(v___x_409_, 1, v___x_406_);
lean_ctor_set(v___x_409_, 2, v___x_405_);
lean_ctor_set(v___x_409_, 3, v___x_404_);
lean_ctor_set(v___x_409_, 4, v___x_403_);
lean_ctor_set(v___x_409_, 5, v___x_402_);
lean_ctor_set(v___x_409_, 6, v___x_403_);
lean_ctor_set_uint8(v___x_409_, sizeof(void*)*7, v___x_407_);
lean_ctor_set_uint8(v___x_409_, sizeof(void*)*7 + 1, v___x_407_);
lean_ctor_set_uint8(v___x_409_, sizeof(void*)*7 + 2, v___x_407_);
lean_ctor_set_uint8(v___x_409_, sizeof(void*)*7 + 3, v___x_401_);
return v___x_409_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__13(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_410_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__7, &l_Lean_Compiler_LCNF_toDecl___closed__7_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__7);
v___x_411_ = lean_unsigned_to_nat(0u);
v___x_412_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_412_, 0, v___x_411_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
lean_ctor_set(v___x_412_, 2, v___x_411_);
lean_ctor_set(v___x_412_, 3, v___x_411_);
lean_ctor_set(v___x_412_, 4, v___x_410_);
lean_ctor_set(v___x_412_, 5, v___x_410_);
lean_ctor_set(v___x_412_, 6, v___x_410_);
lean_ctor_set(v___x_412_, 7, v___x_410_);
lean_ctor_set(v___x_412_, 8, v___x_410_);
lean_ctor_set(v___x_412_, 9, v___x_410_);
lean_ctor_set(v___x_412_, 10, v___x_410_);
return v___x_412_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__14(void){
_start:
{
lean_object* v___x_413_; 
v___x_413_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2___redArg();
return v___x_413_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__15(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_414_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__7, &l_Lean_Compiler_LCNF_toDecl___closed__7_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__7);
v___x_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
lean_ctor_set(v___x_415_, 1, v___x_414_);
return v___x_415_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__16(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_416_ = lean_unsigned_to_nat(0u);
v___x_417_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__7, &l_Lean_Compiler_LCNF_toDecl___closed__7_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__7);
v___x_418_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_418_, 0, v___x_417_);
lean_ctor_set(v___x_418_, 1, v___x_417_);
lean_ctor_set(v___x_418_, 2, v___x_416_);
return v___x_418_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__17(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0);
v___x_420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_420_, 0, v___x_419_);
lean_ctor_set(v___x_420_, 1, v___x_419_);
return v___x_420_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__18(void){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_421_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Compiler_LCNF_toDecl_spec__3___closed__0);
v___x_422_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__17, &l_Lean_Compiler_LCNF_toDecl___closed__17_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__17);
v___x_423_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__16, &l_Lean_Compiler_LCNF_toDecl___closed__16_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__16);
v___x_424_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__15, &l_Lean_Compiler_LCNF_toDecl___closed__15_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__15);
v___x_425_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__7, &l_Lean_Compiler_LCNF_toDecl___closed__7_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__7);
v___x_426_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__14, &l_Lean_Compiler_LCNF_toDecl___closed__14_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__14);
v___x_427_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
lean_ctor_set(v___x_427_, 1, v___x_425_);
lean_ctor_set(v___x_427_, 2, v___x_424_);
lean_ctor_set(v___x_427_, 3, v___x_425_);
lean_ctor_set(v___x_427_, 4, v___x_425_);
lean_ctor_set(v___x_427_, 5, v___x_425_);
lean_ctor_set(v___x_427_, 6, v___x_423_);
lean_ctor_set(v___x_427_, 7, v___x_422_);
lean_ctor_set(v___x_427_, 8, v___x_421_);
return v___x_427_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__19(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__7, &l_Lean_Compiler_LCNF_toDecl___closed__7_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__7);
v___x_429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_429_, 0, v___x_428_);
lean_ctor_set(v___x_429_, 1, v___x_428_);
lean_ctor_set(v___x_429_, 2, v___x_428_);
lean_ctor_set(v___x_429_, 3, v___x_428_);
lean_ctor_set(v___x_429_, 4, v___x_428_);
return v___x_429_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__20(void){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_430_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__19, &l_Lean_Compiler_LCNF_toDecl___closed__19_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__19);
v___x_431_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__9, &l_Lean_Compiler_LCNF_toDecl___closed__9_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__9);
v___x_432_ = lean_box(1);
v___x_433_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__18, &l_Lean_Compiler_LCNF_toDecl___closed__18_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__18);
v___x_434_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__13, &l_Lean_Compiler_LCNF_toDecl___closed__13_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__13);
v___x_435_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_435_, 0, v___x_434_);
lean_ctor_set(v___x_435_, 1, v___x_433_);
lean_ctor_set(v___x_435_, 2, v___x_432_);
lean_ctor_set(v___x_435_, 3, v___x_431_);
lean_ctor_set(v___x_435_, 4, v___x_430_);
return v___x_435_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__22(void){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_437_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__21));
v___x_438_ = l_Lean_stringToMessageData(v___x_437_);
return v___x_438_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__24(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_440_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__23));
v___x_441_ = l_Lean_stringToMessageData(v___x_440_);
return v___x_441_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toDecl___closed__27(void){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__26));
v___x_446_ = l_Lean_stringToMessageData(v___x_445_);
return v___x_446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toDecl(lean_object* v_declName_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_){
_start:
{
lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v_decl_456_; lean_object* v_name_457_; lean_object* v_params_458_; lean_object* v___y_459_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_462_; lean_object* v___y_486_; lean_object* v___y_487_; uint8_t v___y_488_; lean_object* v_decl_489_; lean_object* v___y_490_; lean_object* v___y_491_; lean_object* v___y_492_; lean_object* v___y_493_; lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___y_536_; lean_object* v___y_537_; uint8_t v___y_538_; uint8_t v___y_539_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___x_549_; lean_object* v___y_551_; lean_object* v___x_682_; 
v___x_549_ = lean_box(1);
v___x_682_ = l_Lean_Compiler_isUnsafeRecName_x3f(v_declName_447_);
if (lean_obj_tag(v___x_682_) == 1)
{
lean_object* v_val_683_; 
lean_dec(v_declName_447_);
v_val_683_ = lean_ctor_get(v___x_682_, 0);
lean_inc(v_val_683_);
lean_dec_ref_known(v___x_682_, 1);
v___y_551_ = v_val_683_;
goto v___jp_550_;
}
else
{
lean_dec(v___x_682_);
v___y_551_ = v_declName_447_;
goto v___jp_550_;
}
v___jp_453_:
{
uint8_t v___x_463_; 
lean_inc(v_name_457_);
v___x_463_ = l_Lean_isExport(v___y_454_, v_name_457_);
lean_dec_ref(v___y_454_);
if (v___x_463_ == 0)
{
uint8_t v_tag_464_; 
lean_dec_ref(v_params_458_);
lean_dec(v_name_457_);
v_tag_464_ = 0;
struct lean_results_1 _res = {v_decl_456_, v_tag_464_};
return _res;
}
else
{
lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_465_ = lean_array_get_size(v_params_458_);
v___x_466_ = lean_nat_dec_lt(v___y_455_, v___x_465_);
if (v___x_466_ == 0)
{
uint8_t v_tag_467_; 
lean_dec_ref(v_params_458_);
lean_dec(v_name_457_);
v_tag_467_ = 0;
struct lean_results_1 _res = {v_decl_456_, v_tag_467_};
return _res;
}
else
{
if (v___x_466_ == 0)
{
uint8_t v_tag_468_; 
lean_dec_ref(v_params_458_);
lean_dec(v_name_457_);
v_tag_468_ = 0;
struct lean_results_1 _res = {v_decl_456_, v_tag_468_};
return _res;
}
else
{
size_t v___x_469_; size_t v___x_470_; uint8_t v___x_471_; 
v___x_469_ = ((size_t)0ULL);
v___x_470_ = lean_usize_of_nat(v___x_465_);
v___x_471_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Compiler_LCNF_toDecl_spec__4(v_params_458_, v___x_469_, v___x_470_);
lean_dec_ref(v_params_458_);
if (v___x_471_ == 0)
{
uint8_t v_tag_472_; 
lean_dec(v_name_457_);
v_tag_472_ = 0;
struct lean_results_1 _res = {v_decl_456_, v_tag_472_};
return _res;
}
else
{
lean_object* v___x_473_; lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_473_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_461_);
v___x_474_ = l_Lean_Compiler_compiler_exportBorrowAnnotation;
v___x_475_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_toDecl_spec__0(v___x_473_, v___x_474_);
lean_dec_ref(v___x_473_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___y_481_; uint8_t v___y_482_; uint8_t v_tag_483_; 
lean_dec_ref(v_decl_456_);
v___x_476_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__1, &l_Lean_Compiler_LCNF_toDecl___closed__1_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__1);
v___x_477_ = l_Lean_MessageData_ofName(v_name_457_);
v___x_478_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_478_, 0, v___x_476_);
lean_ctor_set(v___x_478_, 1, v___x_477_);
v___x_479_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__3, &l_Lean_Compiler_LCNF_toDecl___closed__3_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__3);
v___x_480_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_478_);
lean_ctor_set(v___x_480_, 1, v___x_479_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg(v___x_480_, v___y_459_, v___y_460_, v___y_461_, v___y_462_);
v___y_481_ = _res.v0;
v___y_482_ = _res.v1;
}
v_tag_483_ = 1;
struct lean_results_1 _res = {v___y_481_, v_tag_483_};
return _res;
}
else
{
uint8_t v_tag_484_; 
lean_dec(v_name_457_);
v_tag_484_ = 0;
struct lean_results_1 _res = {v_decl_456_, v_tag_484_};
return _res;
}
}
}
}
}
}
v___jp_485_:
{
lean_object* v___y_494_; uint8_t v___y_495_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_etaExpand(v_decl_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
lean_object* v___x_496_; lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_496_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_492_);
v___x_497_ = l_Lean_Compiler_compiler_ignoreBorrowAnnotation;
v___x_498_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_toDecl_spec__0(v___x_496_, v___x_497_);
lean_dec_ref(v___x_496_);
if (v___x_498_ == 0)
{
lean_object* v_toSignature_499_; lean_object* v_name_500_; lean_object* v_params_501_; 
v_toSignature_499_ = lean_ctor_get(v___y_494_, 0);
v_name_500_ = lean_ctor_get(v_toSignature_499_, 0);
lean_inc(v_name_500_);
v_params_501_ = lean_ctor_get(v_toSignature_499_, 3);
lean_inc_ref(v_params_501_);
v___y_454_ = v___y_486_;
v___y_455_ = v___y_487_;
v_decl_456_ = v___y_494_;
v_name_457_ = v_name_500_;
v_params_458_ = v_params_501_;
v___y_459_ = v___y_490_;
v___y_460_ = v___y_491_;
v___y_461_ = v___y_492_;
v___y_462_ = v___y_493_;
goto v___jp_453_;
}
else
{
lean_object* v_toSignature_502_; lean_object* v_value_503_; uint8_t v_recursive_504_; lean_object* v_inlineAttr_x3f_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_529_; 
v_toSignature_502_ = lean_ctor_get(v___y_494_, 0);
v_value_503_ = lean_ctor_get(v___y_494_, 1);
v_recursive_504_ = lean_ctor_get_uint8(v___y_494_, sizeof(void*)*3);
v_inlineAttr_x3f_505_ = lean_ctor_get(v___y_494_, 2);
v_isSharedCheck_529_ = !lean_is_exclusive(v___y_494_);
if (v_isSharedCheck_529_ == 0)
{
v___x_507_ = v___y_494_;
v_isShared_508_ = v_isSharedCheck_529_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_inlineAttr_x3f_505_);
lean_inc(v_value_503_);
lean_inc(v_toSignature_502_);
lean_dec(v___y_494_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_529_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v_name_509_; lean_object* v_levelParams_510_; lean_object* v_type_511_; lean_object* v_params_512_; uint8_t v_safe_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_528_; 
v_name_509_ = lean_ctor_get(v_toSignature_502_, 0);
v_levelParams_510_ = lean_ctor_get(v_toSignature_502_, 1);
v_type_511_ = lean_ctor_get(v_toSignature_502_, 2);
v_params_512_ = lean_ctor_get(v_toSignature_502_, 3);
v_safe_513_ = lean_ctor_get_uint8(v_toSignature_502_, sizeof(void*)*4);
v_isSharedCheck_528_ = !lean_is_exclusive(v_toSignature_502_);
if (v_isSharedCheck_528_ == 0)
{
v___x_515_ = v_toSignature_502_;
v_isShared_516_ = v_isSharedCheck_528_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_params_512_);
lean_inc(v_type_511_);
lean_inc(v_levelParams_510_);
lean_inc(v_name_509_);
lean_dec(v_toSignature_502_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_528_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
size_t v_sz_517_; size_t v___x_518_; lean_object* v___y_519_; uint8_t v___y_520_; 
v_sz_517_ = lean_array_size(v_params_512_);
v___x_518_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6___redArg(v___y_488_, v_sz_517_, v___x_518_, v_params_512_, v___y_491_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
lean_object* v___x_522_; 
lean_inc(v___y_519_);
lean_inc(v_name_509_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 3, v___y_519_);
v___x_522_ = v___x_515_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_name_509_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_levelParams_510_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_type_511_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v___y_519_);
lean_ctor_set_uint8(v_reuseFailAlloc_526_, sizeof(void*)*4, v_safe_513_);
v___x_522_ = v_reuseFailAlloc_526_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
lean_object* v___x_524_; 
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 0, v___x_522_);
v___x_524_ = v___x_507_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v___x_522_);
lean_ctor_set(v_reuseFailAlloc_525_, 1, v_value_503_);
lean_ctor_set(v_reuseFailAlloc_525_, 2, v_inlineAttr_x3f_505_);
lean_ctor_set_uint8(v_reuseFailAlloc_525_, sizeof(void*)*3, v_recursive_504_);
v___x_524_ = v_reuseFailAlloc_525_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
v___y_454_ = v___y_486_;
v___y_455_ = v___y_487_;
v_decl_456_ = v___x_524_;
v_name_457_ = v_name_509_;
v_params_458_ = v___y_519_;
v___y_459_ = v___y_490_;
v___y_460_ = v___y_491_;
v___y_461_ = v___y_492_;
v___y_462_ = v___y_493_;
goto v___jp_453_;
}
}
}
else
{
uint8_t v_tag_527_; 
lean_del_object(v___x_515_);
lean_dec_ref(v_type_511_);
lean_dec(v_levelParams_510_);
lean_dec(v_name_509_);
lean_del_object(v___x_507_);
lean_dec(v_inlineAttr_x3f_505_);
lean_dec_ref(v_value_503_);
lean_dec_ref(v___y_486_);
v_tag_527_ = 1;
struct lean_results_1 _res = {v___y_519_, v_tag_527_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_486_);
struct lean_results_1 _res = {v___y_494_, v___y_495_};
return _res;
}
}
v___jp_530_:
{
lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_544_ = l_Lean_ConstantInfo_levelParams(v___y_534_);
lean_dec_ref(v___y_534_);
v___x_545_ = lean_mk_empty_array_with_capacity(v___y_532_);
v___x_546_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_546_, 0, v___y_536_);
lean_ctor_set(v___x_546_, 1, v___x_544_);
lean_ctor_set(v___x_546_, 2, v___y_533_);
lean_ctor_set(v___x_546_, 3, v___x_545_);
lean_ctor_set_uint8(v___x_546_, sizeof(void*)*4, v___y_539_);
v___x_547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_547_, 0, v___y_537_);
v___x_548_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_548_, 0, v___x_546_);
lean_ctor_set(v___x_548_, 1, v___x_547_);
lean_ctor_set(v___x_548_, 2, v___y_535_);
lean_ctor_set_uint8(v___x_548_, sizeof(void*)*3, v___y_538_);
v___y_486_ = v___y_531_;
v___y_487_ = v___y_532_;
v___y_488_ = v___y_538_;
v_decl_489_ = v___x_548_;
v___y_490_ = v___y_540_;
v___y_491_ = v___y_541_;
v___y_492_ = v___y_542_;
v___y_493_ = v___y_543_;
goto v___jp_485_;
}
v___jp_550_:
{
lean_object* v___y_552_; uint8_t v___y_553_; 
lean_inc(v___y_551_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclInfo_x3f___redArg(v___y_551_, v_a_451_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (lean_obj_tag(v___y_552_) == 1)
{
lean_object* v_val_554_; lean_object* v___y_555_; uint8_t v___y_556_; lean_object* v___x_557_; lean_object* v_env_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v_val_554_ = lean_ctor_get(v___y_552_, 0);
lean_inc(v_val_554_);
lean_dec_ref_known(v___y_552_, 1);
lean_inc_n(v___y_551_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_declIsNotUnsafe___redArg(v___y_551_, v_a_451_);
v___y_555_ = _res.v0;
v___y_556_ = _res.v1;
}
v___x_557_ = lean_st_ref_get(v_a_451_);
v_env_558_ = lean_ctor_get(v___x_557_, 0);
lean_inc_ref(v_env_558_);
lean_dec(v___x_557_);
v___x_559_ = l_Lean_Compiler_getInlineAttribute_x3f(v_env_558_, v___y_551_);
v___x_560_ = l_Lean_getExternAttrData_x3f(v_env_558_, v___y_551_);
if (lean_obj_tag(v___x_560_) == 1)
{
lean_object* v_val_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_585_; 
lean_dec_ref(v_env_558_);
v_val_561_ = lean_ctor_get(v___x_560_, 0);
v_isSharedCheck_585_ = !lean_is_exclusive(v___x_560_);
if (v_isSharedCheck_585_ == 0)
{
v___x_563_ = v___x_560_;
v_isShared_564_ = v_isSharedCheck_585_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_val_561_);
lean_dec(v___x_560_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_585_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v___x_565_; uint8_t v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___y_570_; uint8_t v___y_571_; 
v___x_565_ = l_Lean_ConstantInfo_type(v_val_554_);
v___x_566_ = 0;
v___x_567_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__12, &l_Lean_Compiler_LCNF_toDecl___closed__12_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__12);
v___x_568_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__20, &l_Lean_Compiler_LCNF_toDecl___closed__20_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__20);
v___x_569_ = lean_st_mk_ref(v___x_568_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toLCNFType(v___x_565_, v___x_567_, v___x_569_, v_a_450_, v_a_451_);
v___y_570_ = _res.v0;
v___y_571_ = _res.v1;
}
if (v___y_571_ == 0)
{
lean_object* v___x_572_; lean_object* v___y_573_; uint8_t v___y_574_; 
v___x_572_ = lean_st_ref_get(v___x_569_);
lean_dec(v___x_569_);
lean_dec(v___x_572_);
lean_inc(v___y_570_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toDecl___lam__0(v___y_570_, v_a_448_, v_a_449_, v_a_450_, v_a_451_);
v___y_573_ = _res.v0;
v___y_574_ = _res.v1;
}
if (v___y_574_ == 0)
{
lean_object* v___x_575_; lean_object* v___x_576_; uint8_t v___x_577_; lean_object* v___x_579_; 
v___x_575_ = l_Lean_ConstantInfo_levelParams(v_val_554_);
lean_dec(v_val_554_);
v___x_576_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_576_, 0, v___y_551_);
lean_ctor_set(v___x_576_, 1, v___x_575_);
lean_ctor_set(v___x_576_, 2, v___y_570_);
lean_ctor_set(v___x_576_, 3, v___y_573_);
v___x_577_ = lean_unbox(v___y_555_);
lean_dec(v___y_555_);
lean_ctor_set_uint8(v___x_576_, sizeof(void*)*4, v___x_577_);
if (v_isShared_564_ == 0)
{
v___x_579_ = v___x_563_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v_val_561_);
v___x_579_ = v_reuseFailAlloc_582_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
lean_object* v___x_580_; uint8_t v_tag_581_; 
v___x_580_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_580_, 0, v___x_576_);
lean_ctor_set(v___x_580_, 1, v___x_579_);
lean_ctor_set(v___x_580_, 2, v___x_559_);
lean_ctor_set_uint8(v___x_580_, sizeof(void*)*3, v___x_566_);
v_tag_581_ = 0;
struct lean_results_1 _res = {v___x_580_, v_tag_581_};
return _res;
}
}
else
{
uint8_t v_tag_583_; 
lean_dec(v___y_570_);
lean_del_object(v___x_563_);
lean_dec(v_val_561_);
lean_dec(v___x_559_);
lean_dec(v___y_555_);
lean_dec(v_val_554_);
lean_dec(v___y_551_);
v_tag_583_ = 1;
struct lean_results_1 _res = {v___y_573_, v_tag_583_};
return _res;
}
}
else
{
uint8_t v_tag_584_; 
lean_dec(v___x_569_);
lean_del_object(v___x_563_);
lean_dec(v_val_561_);
lean_dec(v___x_559_);
lean_dec(v___y_555_);
lean_dec(v_val_554_);
lean_dec(v___y_551_);
v_tag_584_ = 1;
struct lean_results_1 _res = {v___y_570_, v_tag_584_};
return _res;
}
}
}
else
{
uint8_t v___x_586_; uint8_t v___x_587_; 
lean_dec(v___x_560_);
v___x_586_ = l_Lean_hasInitAttr(v_env_558_, v___y_551_);
v___x_587_ = 1;
if (v___x_586_ == 0)
{
lean_object* v___x_588_; 
lean_inc(v_val_554_);
v___x_588_ = l_Lean_ConstantInfo_value_x3f(v_val_554_, v___x_587_);
if (lean_obj_tag(v___x_588_) == 1)
{
lean_object* v_val_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___f_592_; lean_object* v___x_593_; uint8_t v___x_594_; uint8_t v___x_595_; uint8_t v___x_596_; lean_object* v___x_597_; uint64_t v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___y_607_; uint8_t v___y_608_; 
v_val_589_ = lean_ctor_get(v___x_588_, 0);
lean_inc(v_val_589_);
lean_dec_ref_known(v___x_588_, 1);
v___x_590_ = lean_box(v___x_586_);
v___x_591_ = lean_box(v___x_587_);
v___f_592_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_toDecl___lam__1___boxed), 9, 2);
lean_closure_set(v___f_592_, 0, v___x_590_);
lean_closure_set(v___f_592_, 1, v___x_591_);
v___x_593_ = l_Lean_ConstantInfo_type(v_val_554_);
v___x_594_ = 1;
v___x_595_ = 0;
v___x_596_ = 2;
v___x_597_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_597_, 0, v___x_586_);
lean_ctor_set_uint8(v___x_597_, 1, v___x_586_);
lean_ctor_set_uint8(v___x_597_, 2, v___x_586_);
lean_ctor_set_uint8(v___x_597_, 3, v___x_586_);
lean_ctor_set_uint8(v___x_597_, 4, v___x_586_);
lean_ctor_set_uint8(v___x_597_, 5, v___x_587_);
lean_ctor_set_uint8(v___x_597_, 6, v___x_587_);
lean_ctor_set_uint8(v___x_597_, 7, v___x_586_);
lean_ctor_set_uint8(v___x_597_, 8, v___x_587_);
lean_ctor_set_uint8(v___x_597_, 9, v___x_594_);
lean_ctor_set_uint8(v___x_597_, 10, v___x_595_);
lean_ctor_set_uint8(v___x_597_, 11, v___x_587_);
lean_ctor_set_uint8(v___x_597_, 12, v___x_587_);
lean_ctor_set_uint8(v___x_597_, 13, v___x_587_);
lean_ctor_set_uint8(v___x_597_, 14, v___x_596_);
lean_ctor_set_uint8(v___x_597_, 15, v___x_587_);
lean_ctor_set_uint8(v___x_597_, 16, v___x_587_);
lean_ctor_set_uint8(v___x_597_, 17, v___x_587_);
lean_ctor_set_uint8(v___x_597_, 18, v___x_587_);
lean_ctor_set_uint8(v___x_597_, 19, v___x_586_);
lean_ctor_set_uint8(v___x_597_, 20, v___x_587_);
v___x_598_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_597_);
v___x_599_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_599_, 0, v___x_597_);
lean_ctor_set_uint64(v___x_599_, sizeof(void*)*1, v___x_598_);
v___x_600_ = lean_unsigned_to_nat(0u);
v___x_601_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__10, &l_Lean_Compiler_LCNF_toDecl___closed__10_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__10);
v___x_602_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__11));
v___x_603_ = lean_box(0);
v___x_604_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_604_, 0, v___x_599_);
lean_ctor_set(v___x_604_, 1, v___x_549_);
lean_ctor_set(v___x_604_, 2, v___x_601_);
lean_ctor_set(v___x_604_, 3, v___x_602_);
lean_ctor_set(v___x_604_, 4, v___x_603_);
lean_ctor_set(v___x_604_, 5, v___x_600_);
lean_ctor_set(v___x_604_, 6, v___x_603_);
lean_ctor_set_uint8(v___x_604_, sizeof(void*)*7, v___x_586_);
lean_ctor_set_uint8(v___x_604_, sizeof(void*)*7 + 1, v___x_586_);
lean_ctor_set_uint8(v___x_604_, sizeof(void*)*7 + 2, v___x_586_);
lean_ctor_set_uint8(v___x_604_, sizeof(void*)*7 + 3, v___x_587_);
v___x_605_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__20, &l_Lean_Compiler_LCNF_toDecl___closed__20_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__20);
v___x_606_ = lean_st_mk_ref(v___x_605_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toLCNFType(v___x_593_, v___x_604_, v___x_606_, v_a_450_, v_a_451_);
v___y_607_ = _res.v0;
v___y_608_ = _res.v1;
}
if (v___y_608_ == 0)
{
lean_object* v___y_609_; uint8_t v___y_610_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Compiler_LCNF_toDecl_spec__7___redArg(v_val_589_, v___f_592_, v___x_586_, v___x_604_, v___x_606_, v_a_450_, v_a_451_);
v___y_609_ = _res.v0;
v___y_610_ = _res.v1;
}
lean_dec_ref_known(v___x_604_, 7);
if (v___y_610_ == 0)
{
lean_object* v___x_611_; lean_object* v___y_612_; uint8_t v___y_613_; 
v___x_611_ = lean_st_ref_get(v___x_606_);
lean_dec(v___x_606_);
lean_dec(v___x_611_);
lean_inc(v___y_607_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ToLCNF_toLCNF(v___y_609_, v___y_607_, v_a_448_, v_a_449_, v_a_450_, v_a_451_);
v___y_612_ = _res.v0;
v___y_613_ = _res.v1;
}
if (v___y_613_ == 0)
{
if (lean_obj_tag(v___y_612_) == 1)
{
lean_object* v_k_614_; 
v_k_614_ = lean_ctor_get(v___y_612_, 1);
lean_inc_ref(v_k_614_);
if (lean_ptr_tag(v_k_614_) == 5)
{
lean_object* v_decl_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_632_; 
v_decl_615_ = lean_ctor_get(v___y_612_, 0);
lean_inc_ref(v_decl_615_);
lean_dec_ref_known(v___y_612_, 2);
v_isSharedCheck_632_ = !lean_is_exclusive(v_k_614_);
if (v_isSharedCheck_632_ == 0)
{
lean_object* v_unused_633_; 
v_unused_633_ = lean_ctor_get(v_k_614_, 0);
lean_dec(v_unused_633_);
v___x_617_ = v_k_614_;
v_isShared_618_ = v_isSharedCheck_632_;
goto v_resetjp_616_;
}
else
{
lean_dec(v_k_614_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_632_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
uint8_t v___x_619_; lean_object* v___y_620_; uint8_t v___y_621_; 
v___x_619_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v___x_619_, v_decl_615_, v___x_586_, v_a_449_);
v___y_620_ = _res.v0;
v___y_621_ = _res.v1;
}
if (v___y_621_ == 0)
{
lean_object* v_params_622_; lean_object* v_value_623_; lean_object* v___x_624_; lean_object* v___x_625_; uint8_t v___x_626_; lean_object* v___x_628_; 
lean_dec(v___y_620_);
v_params_622_ = lean_ctor_get(v_decl_615_, 2);
lean_inc_ref(v_params_622_);
v_value_623_ = lean_ctor_get(v_decl_615_, 4);
lean_inc_ref(v_value_623_);
lean_dec_ref(v_decl_615_);
v___x_624_ = l_Lean_ConstantInfo_levelParams(v_val_554_);
lean_dec(v_val_554_);
v___x_625_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_625_, 0, v___y_551_);
lean_ctor_set(v___x_625_, 1, v___x_624_);
lean_ctor_set(v___x_625_, 2, v___y_607_);
lean_ctor_set(v___x_625_, 3, v_params_622_);
v___x_626_ = lean_unbox(v___y_555_);
lean_dec(v___y_555_);
lean_ctor_set_uint8(v___x_625_, sizeof(void*)*4, v___x_626_);
if (v_isShared_618_ == 0)
{
lean_ctor_set_tag(v___x_617_, 0);
lean_ctor_set(v___x_617_, 0, v_value_623_);
v___x_628_ = v___x_617_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_value_623_);
v___x_628_ = v_reuseFailAlloc_630_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
lean_object* v___x_629_; 
v___x_629_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_629_, 0, v___x_625_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
lean_ctor_set(v___x_629_, 2, v___x_559_);
lean_ctor_set_uint8(v___x_629_, sizeof(void*)*3, v___x_586_);
v___y_486_ = v_env_558_;
v___y_487_ = v___x_600_;
v___y_488_ = v___x_586_;
v_decl_489_ = v___x_629_;
v___y_490_ = v_a_448_;
v___y_491_ = v_a_449_;
v___y_492_ = v_a_450_;
v___y_493_ = v_a_451_;
goto v___jp_485_;
}
}
else
{
uint8_t v_tag_631_; 
lean_del_object(v___x_617_);
lean_dec_ref(v_decl_615_);
lean_dec(v___y_607_);
lean_dec(v___x_559_);
lean_dec_ref(v_env_558_);
lean_dec(v___y_555_);
lean_dec(v_val_554_);
lean_dec(v___y_551_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_620_, v_tag_631_};
return _res;
}
}
}
else
{
uint8_t v___x_634_; 
lean_dec_ref(v_k_614_);
v___x_634_ = lean_unbox(v___y_555_);
lean_dec(v___y_555_);
v___y_531_ = v_env_558_;
v___y_532_ = v___x_600_;
v___y_533_ = v___y_607_;
v___y_534_ = v_val_554_;
v___y_535_ = v___x_559_;
v___y_536_ = v___y_551_;
v___y_537_ = v___y_612_;
v___y_538_ = v___x_586_;
v___y_539_ = v___x_634_;
v___y_540_ = v_a_448_;
v___y_541_ = v_a_449_;
v___y_542_ = v_a_450_;
v___y_543_ = v_a_451_;
goto v___jp_530_;
}
}
else
{
uint8_t v___x_635_; 
v___x_635_ = lean_unbox(v___y_555_);
lean_dec(v___y_555_);
v___y_531_ = v_env_558_;
v___y_532_ = v___x_600_;
v___y_533_ = v___y_607_;
v___y_534_ = v_val_554_;
v___y_535_ = v___x_559_;
v___y_536_ = v___y_551_;
v___y_537_ = v___y_612_;
v___y_538_ = v___x_586_;
v___y_539_ = v___x_635_;
v___y_540_ = v_a_448_;
v___y_541_ = v_a_449_;
v___y_542_ = v_a_450_;
v___y_543_ = v_a_451_;
goto v___jp_530_;
}
}
else
{
uint8_t v_tag_636_; 
lean_dec(v___y_607_);
lean_dec(v___x_559_);
lean_dec_ref(v_env_558_);
lean_dec(v___y_555_);
lean_dec(v_val_554_);
lean_dec(v___y_551_);
v_tag_636_ = 1;
struct lean_results_1 _res = {v___y_612_, v_tag_636_};
return _res;
}
}
else
{
uint8_t v_tag_637_; 
lean_dec(v___y_607_);
lean_dec(v___x_606_);
lean_dec(v___x_559_);
lean_dec_ref(v_env_558_);
lean_dec(v___y_555_);
lean_dec(v_val_554_);
lean_dec(v___y_551_);
v_tag_637_ = 1;
struct lean_results_1 _res = {v___y_609_, v_tag_637_};
return _res;
}
}
else
{
uint8_t v_tag_638_; 
lean_dec(v___x_606_);
lean_dec_ref_known(v___x_604_, 7);
lean_dec_ref(v___f_592_);
lean_dec(v_val_589_);
lean_dec(v___x_559_);
lean_dec_ref(v_env_558_);
lean_dec(v___y_555_);
lean_dec(v_val_554_);
lean_dec(v___y_551_);
v_tag_638_ = 1;
struct lean_results_1 _res = {v___y_607_, v_tag_638_};
return _res;
}
}
else
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
lean_dec(v___x_588_);
lean_dec(v___x_559_);
lean_dec_ref(v_env_558_);
lean_dec(v___y_555_);
lean_dec(v_val_554_);
v___x_639_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__22, &l_Lean_Compiler_LCNF_toDecl___closed__22_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__22);
v___x_640_ = l_Lean_MessageData_ofConstName(v___y_551_, v___x_586_);
v___x_641_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_641_, 0, v___x_639_);
lean_ctor_set(v___x_641_, 1, v___x_640_);
v___x_642_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__24, &l_Lean_Compiler_LCNF_toDecl___closed__24_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__24);
v___x_643_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_643_, 0, v___x_641_);
lean_ctor_set(v___x_643_, 1, v___x_642_);
return l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg(v___x_643_, v_a_448_, v_a_449_, v_a_450_, v_a_451_);
}
}
else
{
lean_object* v___x_646_; uint8_t v___x_647_; uint8_t v___x_648_; uint8_t v___x_649_; uint8_t v___x_650_; lean_object* v___x_651_; uint64_t v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___y_661_; uint8_t v___y_662_; 
lean_dec_ref(v_env_558_);
v___x_646_ = l_Lean_ConstantInfo_type(v_val_554_);
v___x_647_ = 0;
v___x_648_ = 1;
v___x_649_ = 0;
v___x_650_ = 2;
v___x_651_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_651_, 0, v___x_647_);
lean_ctor_set_uint8(v___x_651_, 1, v___x_647_);
lean_ctor_set_uint8(v___x_651_, 2, v___x_647_);
lean_ctor_set_uint8(v___x_651_, 3, v___x_647_);
lean_ctor_set_uint8(v___x_651_, 4, v___x_647_);
lean_ctor_set_uint8(v___x_651_, 5, v___x_586_);
lean_ctor_set_uint8(v___x_651_, 6, v___x_586_);
lean_ctor_set_uint8(v___x_651_, 7, v___x_647_);
lean_ctor_set_uint8(v___x_651_, 8, v___x_586_);
lean_ctor_set_uint8(v___x_651_, 9, v___x_648_);
lean_ctor_set_uint8(v___x_651_, 10, v___x_649_);
lean_ctor_set_uint8(v___x_651_, 11, v___x_586_);
lean_ctor_set_uint8(v___x_651_, 12, v___x_586_);
lean_ctor_set_uint8(v___x_651_, 13, v___x_586_);
lean_ctor_set_uint8(v___x_651_, 14, v___x_650_);
lean_ctor_set_uint8(v___x_651_, 15, v___x_586_);
lean_ctor_set_uint8(v___x_651_, 16, v___x_586_);
lean_ctor_set_uint8(v___x_651_, 17, v___x_586_);
lean_ctor_set_uint8(v___x_651_, 18, v___x_586_);
lean_ctor_set_uint8(v___x_651_, 19, v___x_647_);
lean_ctor_set_uint8(v___x_651_, 20, v___x_586_);
v___x_652_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_651_);
v___x_653_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_653_, 0, v___x_651_);
lean_ctor_set_uint64(v___x_653_, sizeof(void*)*1, v___x_652_);
v___x_654_ = lean_unsigned_to_nat(0u);
v___x_655_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__10, &l_Lean_Compiler_LCNF_toDecl___closed__10_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__10);
v___x_656_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__11));
v___x_657_ = lean_box(0);
v___x_658_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_658_, 0, v___x_653_);
lean_ctor_set(v___x_658_, 1, v___x_549_);
lean_ctor_set(v___x_658_, 2, v___x_655_);
lean_ctor_set(v___x_658_, 3, v___x_656_);
lean_ctor_set(v___x_658_, 4, v___x_657_);
lean_ctor_set(v___x_658_, 5, v___x_654_);
lean_ctor_set(v___x_658_, 6, v___x_657_);
lean_ctor_set_uint8(v___x_658_, sizeof(void*)*7, v___x_647_);
lean_ctor_set_uint8(v___x_658_, sizeof(void*)*7 + 1, v___x_647_);
lean_ctor_set_uint8(v___x_658_, sizeof(void*)*7 + 2, v___x_647_);
lean_ctor_set_uint8(v___x_658_, sizeof(void*)*7 + 3, v___x_587_);
v___x_659_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__20, &l_Lean_Compiler_LCNF_toDecl___closed__20_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__20);
v___x_660_ = lean_st_mk_ref(v___x_659_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toLCNFType(v___x_646_, v___x_658_, v___x_660_, v_a_450_, v_a_451_);
v___y_661_ = _res.v0;
v___y_662_ = _res.v1;
}
lean_dec_ref_known(v___x_658_, 7);
if (v___y_662_ == 0)
{
lean_object* v___x_663_; lean_object* v___y_664_; uint8_t v___y_665_; 
v___x_663_ = lean_st_ref_get(v___x_660_);
lean_dec(v___x_660_);
lean_dec(v___x_663_);
lean_inc(v___y_661_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toDecl___lam__0(v___y_661_, v_a_448_, v_a_449_, v_a_450_, v_a_451_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
if (v___y_665_ == 0)
{
lean_object* v___x_666_; lean_object* v___x_667_; uint8_t v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; uint8_t v_tag_671_; 
v___x_666_ = l_Lean_ConstantInfo_levelParams(v_val_554_);
lean_dec(v_val_554_);
v___x_667_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_667_, 0, v___y_551_);
lean_ctor_set(v___x_667_, 1, v___x_666_);
lean_ctor_set(v___x_667_, 2, v___y_661_);
lean_ctor_set(v___x_667_, 3, v___y_664_);
v___x_668_ = lean_unbox(v___y_555_);
lean_dec(v___y_555_);
lean_ctor_set_uint8(v___x_667_, sizeof(void*)*4, v___x_668_);
v___x_669_ = ((lean_object*)(l_Lean_Compiler_LCNF_toDecl___closed__25));
v___x_670_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_670_, 0, v___x_667_);
lean_ctor_set(v___x_670_, 1, v___x_669_);
lean_ctor_set(v___x_670_, 2, v___x_559_);
lean_ctor_set_uint8(v___x_670_, sizeof(void*)*3, v___x_647_);
v_tag_671_ = 0;
struct lean_results_1 _res = {v___x_670_, v_tag_671_};
return _res;
}
else
{
uint8_t v_tag_672_; 
lean_dec(v___y_661_);
lean_dec(v___x_559_);
lean_dec(v___y_555_);
lean_dec(v_val_554_);
lean_dec(v___y_551_);
v_tag_672_ = 1;
struct lean_results_1 _res = {v___y_664_, v_tag_672_};
return _res;
}
}
else
{
uint8_t v_tag_673_; 
lean_dec(v___x_660_);
lean_dec(v___x_559_);
lean_dec(v___y_555_);
lean_dec(v_val_554_);
lean_dec(v___y_551_);
v_tag_673_ = 1;
struct lean_results_1 _res = {v___y_661_, v_tag_673_};
return _res;
}
}
}
}
else
{
lean_object* v___x_674_; uint8_t v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
lean_dec(v___y_552_);
v___x_674_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__22, &l_Lean_Compiler_LCNF_toDecl___closed__22_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__22);
v___x_675_ = 0;
v___x_676_ = l_Lean_MessageData_ofConstName(v___y_551_, v___x_675_);
v___x_677_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_677_, 0, v___x_674_);
lean_ctor_set(v___x_677_, 1, v___x_676_);
v___x_678_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__27, &l_Lean_Compiler_LCNF_toDecl___closed__27_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__27);
v___x_679_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_679_, 0, v___x_677_);
lean_ctor_set(v___x_679_, 1, v___x_678_);
return l_Lean_throwError___at___00Lean_Compiler_LCNF_toDecl_spec__5___redArg(v___x_679_, v_a_448_, v_a_449_, v_a_450_, v_a_451_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toDecl___boxed(lean_object* v_declName_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_){
_start:
{
lean_object* v_res_690_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toDecl(v_declName_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_);
v_res_690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_690_, 0, _res.v0);
}
lean_dec(v_a_688_);
lean_dec_ref(v_a_687_);
lean_dec(v_a_686_);
lean_dec_ref(v_a_685_);
return v_res_690_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1(uint8_t v___x_691_, lean_object* v_inst_692_, lean_object* v_a_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1___redArg(v___x_691_, v_a_693_, v___y_694_, v___y_695_, v___y_696_, v___y_697_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1___boxed(lean_object* v___x_701_, lean_object* v_inst_702_, lean_object* v_a_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
uint8_t v___x_14309__boxed_709_; lean_object* v_res_710_; 
v___x_14309__boxed_709_ = lean_unbox(v___x_701_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Compiler_LCNF_toDecl_spec__1(v___x_14309__boxed_709_, v_inst_702_, v_a_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
v_res_710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_710_, 0, _res.v0);
}
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2_spec__2(lean_object* v_00_u03b2_711_){
_start:
{
lean_object* v___x_712_; 
v___x_712_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__14, &l_Lean_Compiler_LCNF_toDecl___closed__14_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__14);
return v___x_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2___redArg(){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__14, &l_Lean_Compiler_LCNF_toDecl___closed__14_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__14);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2___redArg___boxed(lean_object* v___dummy_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2___redArg();
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Compiler_LCNF_toDecl_spec__2(lean_object* v_00_u03b2_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = lean_obj_once(&l_Lean_Compiler_LCNF_toDecl___closed__14, &l_Lean_Compiler_LCNF_toDecl___closed__14_once, _init_l_Lean_Compiler_LCNF_toDecl___closed__14);
return v___x_718_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6(uint8_t v___x_719_, size_t v_sz_720_, size_t v_i_721_, lean_object* v_bs_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6___redArg(v___x_719_, v_sz_720_, v_i_721_, v_bs_722_, v___y_724_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6___boxed(lean_object* v___x_730_, lean_object* v_sz_731_, lean_object* v_i_732_, lean_object* v_bs_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
uint8_t v___x_14345__boxed_739_; size_t v_sz_boxed_740_; size_t v_i_boxed_741_; lean_object* v_res_742_; 
v___x_14345__boxed_739_ = lean_unbox(v___x_730_);
v_sz_boxed_740_ = lean_unbox_usize(v_sz_731_);
lean_dec(v_sz_731_);
v_i_boxed_741_ = lean_unbox_usize(v_i_732_);
lean_dec(v_i_732_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_toDecl_spec__6(v___x_14345__boxed_739_, v_sz_boxed_740_, v_i_boxed_741_, v_bs_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v_res_742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_742_, 0, _res.v0);
}
lean_dec(v___y_737_);
lean_dec_ref(v___y_736_);
lean_dec(v___y_735_);
lean_dec_ref(v___y_734_);
return v_res_742_;
}
}
lean_object* runtime_initialize_Lean_Compiler_InitAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_ToLCNF(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Transform(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_ExportAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ToDecl(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ToLCNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ExportAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ToDecl(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_InitAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_ToLCNF(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* initialize_Lean_Meta_Transform(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Lean_Compiler_ExportAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ToDecl(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_InitAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_ToLCNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_ExportAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ToDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ToDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ToDecl(builtin);
}
#ifdef __cplusplus
}
#endif
