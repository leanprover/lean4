// Lean compiler output
// Module: Lean.Compiler.IR.Checker
// Imports: public import Lean.Compiler.IR.CompilerM import Lean.Runtime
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
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_uint64_to_usize(uint64_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_mk_ref(lean_object*);
uint8_t l_Lean_IR_LocalContext_isLocalVar(lean_object*, lean_object*);
uint8_t l_Lean_IR_LocalContext_isParam(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_IR_CtorInfo_isRef(lean_object*);
uint8_t l_Lean_IR_IRType_isObj(lean_object*);
lean_object* l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxCtorScalarsSize;
extern lean_object* l_Lean_usizeSize;
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
extern lean_object* l_Lean_maxCtorNumObjs;
extern lean_object* l_Lean_maxCtorTag;
lean_object* l_Lean_IR_LocalContext_getType(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t l_Lean_IR_instBEqIRType_beq(lean_object*, lean_object*);
uint8_t l_Lean_IR_IRType_isScalar(lean_object*);
lean_object* l_Lean_IR_findEnvDecl(lean_object*, lean_object*);
lean_object* l_Lean_IR_Decl_params(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_IR_LocalContext_addLocal(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_IR_LocalContext_addJP(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_IR_LocalContext_addParam(lean_object*, lean_object*);
lean_object* l_Lean_IR_Alt_body(lean_object*);
uint8_t l_Lean_IR_LocalContext_isJP(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__5;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_throwCheckerError___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "failed to compile definition, compiler IR check failed at `"};
static const lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___closed__0 = (const lean_object*)&l_Lean_IR_Checker_throwCheckerError___redArg___closed__0_value;
static lean_once_cell_t l_Lean_IR_Checker_throwCheckerError___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___closed__1;
static const lean_string_object l_Lean_IR_Checker_throwCheckerError___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "`. Error: "};
static const lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___closed__2 = (const lean_object*)&l_Lean_IR_Checker_throwCheckerError___redArg___closed__2_value;
static lean_once_cell_t l_Lean_IR_Checker_throwCheckerError___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_throwCheckerError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_throwCheckerError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_markVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "variable index "};
static const lean_object* l_Lean_IR_Checker_markVar___closed__0 = (const lean_object*)&l_Lean_IR_Checker_markVar___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_markVar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = " has already been used"};
static const lean_object* l_Lean_IR_Checker_markVar___closed__1 = (const lean_object*)&l_Lean_IR_Checker_markVar___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_markVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_markJP___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "join point index "};
static const lean_object* l_Lean_IR_Checker_markJP___closed__0 = (const lean_object*)&l_Lean_IR_Checker_markJP___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_markJP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markJP___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_getDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "depends on declaration '"};
static const lean_object* l_Lean_IR_Checker_getDecl___closed__0 = (const lean_object*)&l_Lean_IR_Checker_getDecl___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_getDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "', which has no executable code; consider marking definition as 'noncomputable'"};
static const lean_object* l_Lean_IR_Checker_getDecl___closed__1 = (const lean_object*)&l_Lean_IR_Checker_getDecl___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "unknown variable '"};
static const lean_object* l_Lean_IR_Checker_checkVar___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkVar___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_checkVar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "x_"};
static const lean_object* l_Lean_IR_Checker_checkVar___closed__1 = (const lean_object*)&l_Lean_IR_Checker_checkVar___closed__1_value;
static const lean_string_object l_Lean_IR_Checker_checkVar___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_IR_Checker_checkVar___closed__2 = (const lean_object*)&l_Lean_IR_Checker_checkVar___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkJP___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "unknown join point '"};
static const lean_object* l_Lean_IR_Checker_checkJP___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkJP___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_checkJP___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "block_"};
static const lean_object* l_Lean_IR_Checker_checkJP___closed__1 = (const lean_object*)&l_Lean_IR_Checker_checkJP___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkJP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkJP___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkEqTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 34, .m_data = "unexpected type '{ty₁}' != '{ty₂}'"};
static const lean_object* l_Lean_IR_Checker_checkEqTypes___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkEqTypes___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkEqTypes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkEqTypes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "unexpected type '"};
static const lean_object* l_Lean_IR_Checker_checkType___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkType___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_checkType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_IR_Checker_checkType___closed__1 = (const lean_object*)&l_Lean_IR_Checker_checkType___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkObjType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "object expected"};
static const lean_object* l_Lean_IR_Checker_checkObjType___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkObjType___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkObjType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkScalarType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "scalar expected"};
static const lean_object* l_Lean_IR_Checker_checkScalarType___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkScalarType___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkScalarType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkVarType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVarType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkObjVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkScalarVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkFullApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "incorrect number of arguments to '"};
static const lean_object* l_Lean_IR_Checker_checkFullApp___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkFullApp___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_checkFullApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "', "};
static const lean_object* l_Lean_IR_Checker_checkFullApp___closed__1 = (const lean_object*)&l_Lean_IR_Checker_checkFullApp___closed__1_value;
static const lean_string_object l_Lean_IR_Checker_checkFullApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " provided, "};
static const lean_object* l_Lean_IR_Checker_checkFullApp___closed__2 = (const lean_object*)&l_Lean_IR_Checker_checkFullApp___closed__2_value;
static const lean_string_object l_Lean_IR_Checker_checkFullApp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " expected"};
static const lean_object* l_Lean_IR_Checker_checkFullApp___closed__3 = (const lean_object*)&l_Lean_IR_Checker_checkFullApp___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkFullApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFullApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkPartialApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "too many arguments to partial application '"};
static const lean_object* l_Lean_IR_Checker_checkPartialApp___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkPartialApp___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_checkPartialApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "', num. args: "};
static const lean_object* l_Lean_IR_Checker_checkPartialApp___closed__1 = (const lean_object*)&l_Lean_IR_Checker_checkPartialApp___closed__1_value;
static const lean_string_object l_Lean_IR_Checker_checkPartialApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ", arity: "};
static const lean_object* l_Lean_IR_Checker_checkPartialApp___closed__2 = (const lean_object*)&l_Lean_IR_Checker_checkPartialApp___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkPartialApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkPartialApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "constructor '"};
static const lean_object* l_Lean_IR_Checker_checkExpr___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkExpr___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_checkExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "' has too many scalar fields"};
static const lean_object* l_Lean_IR_Checker_checkExpr___closed__1 = (const lean_object*)&l_Lean_IR_Checker_checkExpr___closed__1_value;
static const lean_string_object l_Lean_IR_Checker_checkExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "' has too many object fields"};
static const lean_object* l_Lean_IR_Checker_checkExpr___closed__2 = (const lean_object*)&l_Lean_IR_Checker_checkExpr___closed__2_value;
static const lean_string_object l_Lean_IR_Checker_checkExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "tag for constructor '"};
static const lean_object* l_Lean_IR_Checker_checkExpr___closed__3 = (const lean_object*)&l_Lean_IR_Checker_checkExpr___closed__3_value;
static const lean_string_object l_Lean_IR_Checker_checkExpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "' is too big, this is a limitation of the current runtime"};
static const lean_object* l_Lean_IR_Checker_checkExpr___closed__4 = (const lean_object*)&l_Lean_IR_Checker_checkExpr___closed__4_value;
static const lean_string_object l_Lean_IR_Checker_checkExpr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "invalid proj index"};
static const lean_object* l_Lean_IR_Checker_checkExpr___closed__5 = (const lean_object*)&l_Lean_IR_Checker_checkExpr___closed__5_value;
static const lean_string_object l_Lean_IR_Checker_checkExpr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "unexpected IR type '"};
static const lean_object* l_Lean_IR_Checker_checkExpr___closed__6 = (const lean_object*)&l_Lean_IR_Checker_checkExpr___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_withParams___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_IR_Checker_withParams___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_Checker_withParams___closed__0;
static lean_once_cell_t l_Lean_IR_Checker_withParams___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_Checker_withParams___closed__1;
static const lean_closure_object l_Lean_IR_Checker_withParams___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_Checker_withParams___closed__2 = (const lean_object*)&l_Lean_IR_Checker_withParams___closed__2_value;
static const lean_closure_object l_Lean_IR_Checker_withParams___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_Checker_withParams___closed__3 = (const lean_object*)&l_Lean_IR_Checker_withParams___closed__3_value;
static const lean_closure_object l_Lean_IR_Checker_withParams___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_IR_Checker_withParams___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_IR_Checker_withParams___closed__4 = (const lean_object*)&l_Lean_IR_Checker_withParams___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_withParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkFnBody(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFnBody___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___closed__0 = (const lean_object*)&l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___closed__1 = (const lean_object*)&l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_checkDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_checkDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_IR_checkDecls(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_checkDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0);
v___x_3_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__1);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_6_, 0, v___x_5_);
lean_ctor_set(v___x_6_, 1, v___x_5_);
lean_ctor_set(v___x_6_, 2, v___x_5_);
lean_ctor_set(v___x_6_, 3, v___x_5_);
lean_ctor_set(v___x_6_, 4, v___x_4_);
lean_ctor_set(v___x_6_, 5, v___x_4_);
lean_ctor_set(v___x_6_, 6, v___x_4_);
lean_ctor_set(v___x_6_, 7, v___x_4_);
lean_ctor_set(v___x_6_, 8, v___x_4_);
lean_ctor_set(v___x_6_, 9, v___x_4_);
lean_ctor_set(v___x_6_, 10, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = lean_unsigned_to_nat(32u);
v___x_8_ = lean_mk_empty_array_with_capacity(v___x_7_);
v___x_9_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_9_, 0, v___x_8_);
return v___x_9_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__4(void){
_start:
{
size_t v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_10_ = ((size_t)5ULL);
v___x_11_ = lean_unsigned_to_nat(0u);
v___x_12_ = lean_unsigned_to_nat(32u);
v___x_13_ = lean_mk_empty_array_with_capacity(v___x_12_);
v___x_14_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__3);
v___x_15_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_15_, 0, v___x_14_);
lean_ctor_set(v___x_15_, 1, v___x_13_);
lean_ctor_set(v___x_15_, 2, v___x_11_);
lean_ctor_set(v___x_15_, 3, v___x_11_);
lean_ctor_set_usize(v___x_15_, 4, v___x_10_);
return v___x_15_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_16_ = lean_box(1);
v___x_17_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__4);
v___x_18_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__1);
v___x_19_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v___x_17_);
lean_ctor_set(v___x_19_, 2, v___x_16_);
return v___x_19_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0(lean_object* v_msgData_20_, lean_object* v___y_21_, lean_object* v___y_22_){
_start:
{
lean_object* v___x_24_; lean_object* v_toCold_25_; lean_object* v_env_26_; lean_object* v_options_27_; uint8_t v___x_28_; lean_object* v_env_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v_tag_34_; 
v___x_24_ = lean_st_ref_get(v___y_22_);
v_toCold_25_ = lean_ctor_get(v___y_21_, 0);
v_env_26_ = lean_ctor_get(v___x_24_, 0);
lean_inc_ref(v_env_26_);
lean_dec(v___x_24_);
v_options_27_ = lean_ctor_get(v_toCold_25_, 2);
v___x_28_ = 0;
v_env_29_ = l_Lean_Environment_setRecordingDeps(v_env_26_, v___x_28_);
v___x_30_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__2);
v___x_31_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__5);
lean_inc_ref(v_options_27_);
v___x_32_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_32_, 0, v_env_29_);
lean_ctor_set(v___x_32_, 1, v___x_30_);
lean_ctor_set(v___x_32_, 2, v___x_31_);
lean_ctor_set(v___x_32_, 3, v_options_27_);
v___x_33_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v_msgData_20_);
v_tag_34_ = 0;
struct lean_results_1 _res = {v___x_33_, v_tag_34_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___boxed(lean_object* v_msgData_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
lean_object* v_res_39_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0(v_msgData_35_, v___y_36_, v___y_37_);
v_res_39_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_39_, 0, _res.v0);
}
lean_dec(v___y_37_);
lean_dec_ref(v___y_36_);
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg(lean_object* v_msg_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_ref_44_; lean_object* v___y_45_; uint8_t v___y_46_; lean_object* v___x_47_; uint8_t v_tag_48_; 
v_ref_44_ = lean_ctor_get(v___y_41_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0(v_msg_40_, v___y_41_, v___y_42_);
v___y_45_ = _res.v0;
v___y_46_ = _res.v1;
}
lean_inc(v_ref_44_);
v___x_47_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_47_, 0, v_ref_44_);
lean_ctor_set(v___x_47_, 1, v___y_45_);
v_tag_48_ = 1;
struct lean_results_1 _res = {v___x_47_, v_tag_48_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg___boxed(lean_object* v_msg_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg(v_msg_49_, v___y_50_, v___y_51_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
return v_res_53_;
}
}
static lean_object* _init_l_Lean_IR_Checker_throwCheckerError___redArg___closed__1(void){
_start:
{
lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_55_ = ((lean_object*)(l_Lean_IR_Checker_throwCheckerError___redArg___closed__0));
v___x_56_ = l_Lean_stringToMessageData(v___x_55_);
return v___x_56_;
}
}
static lean_object* _init_l_Lean_IR_Checker_throwCheckerError___redArg___closed__3(void){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = ((lean_object*)(l_Lean_IR_Checker_throwCheckerError___redArg___closed__2));
v___x_59_ = l_Lean_stringToMessageData(v___x_58_);
return v___x_59_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_throwCheckerError___redArg(lean_object* v_msg_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v___y_67_; lean_object* v_currentDecl_78_; lean_object* v_f_79_; 
v_currentDecl_78_ = lean_ctor_get(v_a_61_, 1);
v_f_79_ = lean_ctor_get(v_currentDecl_78_, 0);
v___y_67_ = v_f_79_;
goto v___jp_66_;
v___jp_66_:
{
lean_object* v___x_68_; uint8_t v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_68_ = lean_obj_once(&l_Lean_IR_Checker_throwCheckerError___redArg___closed__1, &l_Lean_IR_Checker_throwCheckerError___redArg___closed__1_once, _init_l_Lean_IR_Checker_throwCheckerError___redArg___closed__1);
v___x_69_ = 0;
lean_inc(v___y_67_);
v___x_70_ = l_Lean_MessageData_ofConstName(v___y_67_, v___x_69_);
v___x_71_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_71_, 0, v___x_68_);
lean_ctor_set(v___x_71_, 1, v___x_70_);
v___x_72_ = lean_obj_once(&l_Lean_IR_Checker_throwCheckerError___redArg___closed__3, &l_Lean_IR_Checker_throwCheckerError___redArg___closed__3_once, _init_l_Lean_IR_Checker_throwCheckerError___redArg___closed__3);
v___x_73_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_73_, 0, v___x_71_);
lean_ctor_set(v___x_73_, 1, v___x_72_);
v___x_74_ = l_Lean_stringToMessageData(v_msg_60_);
v___x_75_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_75_, 0, v___x_73_);
lean_ctor_set(v___x_75_, 1, v___x_74_);
return l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg(v___x_75_, v_a_63_, v_a_64_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___boxed(lean_object* v_msg_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_);
v_res_86_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_86_, 0, _res.v0);
}
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
lean_dec(v_a_82_);
lean_dec_ref(v_a_81_);
return v_res_86_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_throwCheckerError(lean_object* v_00_u03b1_87_, lean_object* v_msg_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_){
_start:
{
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError___boxed(lean_object* v_00_u03b1_96_, lean_object* v_msg_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_throwCheckerError(v_00_u03b1_96_, v_msg_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_);
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
lean_dec(v_a_101_);
lean_dec_ref(v_a_100_);
lean_dec(v_a_99_);
lean_dec_ref(v_a_98_);
return v_res_103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0(lean_object* v_00_u03b1_104_, lean_object* v_msg_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
return l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg(v_msg_105_, v___y_108_, v___y_109_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___boxed(lean_object* v_00_u03b1_113_, lean_object* v_msg_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0(v_00_u03b1_113_, v_msg_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v___y_118_);
lean_dec_ref(v___y_117_);
lean_dec(v___y_116_);
lean_dec_ref(v___y_115_);
return v_res_120_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(lean_object* v_k_121_, lean_object* v_t_122_){
_start:
{
if (!lean_is_scalar(v_t_122_))
{
lean_object* v_k_123_; lean_object* v_l_124_; lean_object* v_r_125_; uint8_t v___x_126_; 
v_k_123_ = lean_ctor_get(v_t_122_, 1);
v_l_124_ = lean_ctor_get(v_t_122_, 3);
v_r_125_ = lean_ctor_get(v_t_122_, 4);
v___x_126_ = lean_nat_dec_lt(v_k_121_, v_k_123_);
if (v___x_126_ == 0)
{
uint8_t v___x_127_; 
v___x_127_ = lean_nat_dec_eq(v_k_121_, v_k_123_);
if (v___x_127_ == 0)
{
v_t_122_ = v_r_125_;
goto _start;
}
else
{
return v___x_127_;
}
}
else
{
v_t_122_ = v_l_124_;
goto _start;
}
}
else
{
uint8_t v___x_130_; 
v___x_130_ = 0;
return v___x_130_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg___boxed(lean_object* v_k_131_, lean_object* v_t_132_){
_start:
{
uint8_t v_res_133_; lean_object* v_r_134_; 
v_res_133_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_k_131_, v_t_132_);
lean_dec(v_t_132_);
lean_dec(v_k_131_);
v_r_134_ = lean_box(v_res_133_);
return v_r_134_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(lean_object* v_k_135_, lean_object* v_v_136_, lean_object* v_t_137_){
_start:
{
if (!lean_is_scalar(v_t_137_))
{
lean_object* v_size_138_; lean_object* v_k_139_; lean_object* v_v_140_; lean_object* v_l_141_; lean_object* v_r_142_; lean_object* v___x_144_; uint8_t v_isShared_145_; uint8_t v_isSharedCheck_405_; 
v_size_138_ = lean_ctor_get(v_t_137_, 0);
v_k_139_ = lean_ctor_get(v_t_137_, 1);
v_v_140_ = lean_ctor_get(v_t_137_, 2);
v_l_141_ = lean_ctor_get(v_t_137_, 3);
v_r_142_ = lean_ctor_get(v_t_137_, 4);
v_isSharedCheck_405_ = !lean_is_exclusive(v_t_137_);
if (v_isSharedCheck_405_ == 0)
{
v___x_144_ = v_t_137_;
v_isShared_145_ = v_isSharedCheck_405_;
goto v_resetjp_143_;
}
else
{
lean_inc(v_r_142_);
lean_inc(v_l_141_);
lean_inc(v_v_140_);
lean_inc(v_k_139_);
lean_inc(v_size_138_);
lean_dec(v_t_137_);
v___x_144_ = lean_box(0);
v_isShared_145_ = v_isSharedCheck_405_;
goto v_resetjp_143_;
}
v_resetjp_143_:
{
uint8_t v___x_146_; 
v___x_146_ = lean_nat_dec_lt(v_k_135_, v_k_139_);
if (v___x_146_ == 0)
{
uint8_t v___x_147_; 
v___x_147_ = lean_nat_dec_eq(v_k_135_, v_k_139_);
if (v___x_147_ == 0)
{
lean_object* v_impl_148_; lean_object* v___x_149_; 
lean_dec(v_size_138_);
v_impl_148_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(v_k_135_, v_v_136_, v_r_142_);
v___x_149_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_141_))
{
lean_object* v_size_150_; lean_object* v_size_151_; lean_object* v_k_152_; lean_object* v_v_153_; lean_object* v_l_154_; lean_object* v_r_155_; lean_object* v___x_156_; lean_object* v___x_157_; uint8_t v___x_158_; 
v_size_150_ = lean_ctor_get(v_l_141_, 0);
v_size_151_ = lean_ctor_get(v_impl_148_, 0);
v_k_152_ = lean_ctor_get(v_impl_148_, 1);
v_v_153_ = lean_ctor_get(v_impl_148_, 2);
v_l_154_ = lean_ctor_get(v_impl_148_, 3);
lean_inc(v_l_154_);
v_r_155_ = lean_ctor_get(v_impl_148_, 4);
v___x_156_ = lean_unsigned_to_nat(3u);
v___x_157_ = lean_nat_mul(v___x_156_, v_size_150_);
v___x_158_ = lean_nat_dec_lt(v___x_157_, v_size_151_);
lean_dec(v___x_157_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_162_; 
lean_dec(v_l_154_);
v___x_159_ = lean_nat_add(v___x_149_, v_size_150_);
v___x_160_ = lean_nat_add(v___x_159_, v_size_151_);
lean_dec(v___x_159_);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v_impl_148_);
lean_ctor_set(v___x_144_, 0, v___x_160_);
v___x_162_ = v___x_144_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v___x_160_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_163_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_163_, 3, v_l_141_);
lean_ctor_set(v_reuseFailAlloc_163_, 4, v_impl_148_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
return v___x_162_;
}
}
else
{
lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_218_; 
lean_inc(v_r_155_);
lean_inc(v_v_153_);
lean_inc(v_k_152_);
lean_inc(v_size_151_);
v_isSharedCheck_218_ = !lean_is_exclusive(v_impl_148_);
if (v_isSharedCheck_218_ == 0)
{
lean_object* v_unused_219_; lean_object* v_unused_220_; lean_object* v_unused_221_; lean_object* v_unused_222_; lean_object* v_unused_223_; 
v_unused_219_ = lean_ctor_get(v_impl_148_, 4);
lean_dec(v_unused_219_);
v_unused_220_ = lean_ctor_get(v_impl_148_, 3);
lean_dec(v_unused_220_);
v_unused_221_ = lean_ctor_get(v_impl_148_, 2);
lean_dec(v_unused_221_);
v_unused_222_ = lean_ctor_get(v_impl_148_, 1);
lean_dec(v_unused_222_);
v_unused_223_ = lean_ctor_get(v_impl_148_, 0);
lean_dec(v_unused_223_);
v___x_165_ = v_impl_148_;
v_isShared_166_ = v_isSharedCheck_218_;
goto v_resetjp_164_;
}
else
{
lean_dec(v_impl_148_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_218_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v_size_167_; lean_object* v_k_168_; lean_object* v_v_169_; lean_object* v_l_170_; lean_object* v_r_171_; lean_object* v_size_172_; lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v___x_175_; 
v_size_167_ = lean_ctor_get(v_l_154_, 0);
v_k_168_ = lean_ctor_get(v_l_154_, 1);
v_v_169_ = lean_ctor_get(v_l_154_, 2);
v_l_170_ = lean_ctor_get(v_l_154_, 3);
v_r_171_ = lean_ctor_get(v_l_154_, 4);
v_size_172_ = lean_ctor_get(v_r_155_, 0);
v___x_173_ = lean_unsigned_to_nat(2u);
v___x_174_ = lean_nat_mul(v___x_173_, v_size_172_);
v___x_175_ = lean_nat_dec_lt(v_size_167_, v___x_174_);
lean_dec(v___x_174_);
if (v___x_175_ == 0)
{
lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_203_; 
lean_inc(v_r_171_);
lean_inc(v_l_170_);
lean_inc(v_v_169_);
lean_inc(v_k_168_);
v_isSharedCheck_203_ = !lean_is_exclusive(v_l_154_);
if (v_isSharedCheck_203_ == 0)
{
lean_object* v_unused_204_; lean_object* v_unused_205_; lean_object* v_unused_206_; lean_object* v_unused_207_; lean_object* v_unused_208_; 
v_unused_204_ = lean_ctor_get(v_l_154_, 4);
lean_dec(v_unused_204_);
v_unused_205_ = lean_ctor_get(v_l_154_, 3);
lean_dec(v_unused_205_);
v_unused_206_ = lean_ctor_get(v_l_154_, 2);
lean_dec(v_unused_206_);
v_unused_207_ = lean_ctor_get(v_l_154_, 1);
lean_dec(v_unused_207_);
v_unused_208_ = lean_ctor_get(v_l_154_, 0);
lean_dec(v_unused_208_);
v___x_177_ = v_l_154_;
v_isShared_178_ = v_isSharedCheck_203_;
goto v_resetjp_176_;
}
else
{
lean_dec(v_l_154_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_203_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___y_182_; lean_object* v___y_183_; lean_object* v___y_184_; lean_object* v___y_193_; 
v___x_179_ = lean_nat_add(v___x_149_, v_size_150_);
v___x_180_ = lean_nat_add(v___x_179_, v_size_151_);
lean_dec(v_size_151_);
if (!lean_is_scalar(v_l_170_))
{
lean_object* v_size_201_; 
v_size_201_ = lean_ctor_get(v_l_170_, 0);
lean_inc(v_size_201_);
v___y_193_ = v_size_201_;
goto v___jp_192_;
}
else
{
lean_object* v___x_202_; 
v___x_202_ = lean_unsigned_to_nat(0u);
v___y_193_ = v___x_202_;
goto v___jp_192_;
}
v___jp_181_:
{
lean_object* v___x_185_; lean_object* v___x_187_; 
v___x_185_ = lean_nat_add(v___y_182_, v___y_184_);
lean_dec(v___y_184_);
lean_dec(v___y_182_);
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 4, v_r_155_);
lean_ctor_set(v___x_177_, 3, v_r_171_);
lean_ctor_set(v___x_177_, 2, v_v_153_);
lean_ctor_set(v___x_177_, 1, v_k_152_);
lean_ctor_set(v___x_177_, 0, v___x_185_);
v___x_187_ = v___x_177_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v___x_185_);
lean_ctor_set(v_reuseFailAlloc_191_, 1, v_k_152_);
lean_ctor_set(v_reuseFailAlloc_191_, 2, v_v_153_);
lean_ctor_set(v_reuseFailAlloc_191_, 3, v_r_171_);
lean_ctor_set(v_reuseFailAlloc_191_, 4, v_r_155_);
v___x_187_ = v_reuseFailAlloc_191_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
lean_object* v___x_189_; 
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 4, v___x_187_);
lean_ctor_set(v___x_165_, 3, v___y_183_);
lean_ctor_set(v___x_165_, 2, v_v_169_);
lean_ctor_set(v___x_165_, 1, v_k_168_);
lean_ctor_set(v___x_165_, 0, v___x_180_);
v___x_189_ = v___x_165_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_180_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v_k_168_);
lean_ctor_set(v_reuseFailAlloc_190_, 2, v_v_169_);
lean_ctor_set(v_reuseFailAlloc_190_, 3, v___y_183_);
lean_ctor_set(v_reuseFailAlloc_190_, 4, v___x_187_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
v___jp_192_:
{
lean_object* v___x_194_; lean_object* v___x_196_; 
v___x_194_ = lean_nat_add(v___x_179_, v___y_193_);
lean_dec(v___y_193_);
lean_dec(v___x_179_);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v_l_170_);
lean_ctor_set(v___x_144_, 0, v___x_194_);
v___x_196_ = v___x_144_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_200_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_200_, 3, v_l_141_);
lean_ctor_set(v_reuseFailAlloc_200_, 4, v_l_170_);
v___x_196_ = v_reuseFailAlloc_200_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
lean_object* v___x_197_; 
v___x_197_ = lean_nat_add(v___x_149_, v_size_172_);
if (!lean_is_scalar(v_r_171_))
{
lean_object* v_size_198_; 
v_size_198_ = lean_ctor_get(v_r_171_, 0);
lean_inc(v_size_198_);
v___y_182_ = v___x_197_;
v___y_183_ = v___x_196_;
v___y_184_ = v_size_198_;
goto v___jp_181_;
}
else
{
lean_object* v___x_199_; 
v___x_199_ = lean_unsigned_to_nat(0u);
v___y_182_ = v___x_197_;
v___y_183_ = v___x_196_;
v___y_184_ = v___x_199_;
goto v___jp_181_;
}
}
}
}
}
else
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_213_; 
v___x_209_ = lean_nat_add(v___x_149_, v_size_150_);
v___x_210_ = lean_nat_add(v___x_209_, v_size_151_);
lean_dec(v_size_151_);
v___x_211_ = lean_nat_add(v___x_209_, v_size_167_);
lean_dec(v___x_209_);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 4, v_l_154_);
lean_ctor_set(v___x_165_, 3, v_l_141_);
lean_ctor_set(v___x_165_, 2, v_v_140_);
lean_ctor_set(v___x_165_, 1, v_k_139_);
lean_ctor_set(v___x_165_, 0, v___x_211_);
v___x_213_ = v___x_165_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_217_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_217_, 3, v_l_141_);
lean_ctor_set(v_reuseFailAlloc_217_, 4, v_l_154_);
v___x_213_ = v_reuseFailAlloc_217_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
lean_object* v___x_215_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v_r_155_);
lean_ctor_set(v___x_144_, 3, v___x_213_);
lean_ctor_set(v___x_144_, 2, v_v_153_);
lean_ctor_set(v___x_144_, 1, v_k_152_);
lean_ctor_set(v___x_144_, 0, v___x_210_);
v___x_215_ = v___x_144_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_210_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v_k_152_);
lean_ctor_set(v_reuseFailAlloc_216_, 2, v_v_153_);
lean_ctor_set(v_reuseFailAlloc_216_, 3, v___x_213_);
lean_ctor_set(v_reuseFailAlloc_216_, 4, v_r_155_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
}
}
}
else
{
lean_object* v_l_224_; 
v_l_224_ = lean_ctor_get(v_impl_148_, 3);
lean_inc(v_l_224_);
if (!lean_is_scalar(v_l_224_))
{
lean_object* v_r_225_; lean_object* v_k_226_; lean_object* v_v_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_250_; 
v_r_225_ = lean_ctor_get(v_impl_148_, 4);
v_k_226_ = lean_ctor_get(v_impl_148_, 1);
v_v_227_ = lean_ctor_get(v_impl_148_, 2);
v_isSharedCheck_250_ = !lean_is_exclusive(v_impl_148_);
if (v_isSharedCheck_250_ == 0)
{
lean_object* v_unused_251_; lean_object* v_unused_252_; 
v_unused_251_ = lean_ctor_get(v_impl_148_, 3);
lean_dec(v_unused_251_);
v_unused_252_ = lean_ctor_get(v_impl_148_, 0);
lean_dec(v_unused_252_);
v___x_229_ = v_impl_148_;
v_isShared_230_ = v_isSharedCheck_250_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_r_225_);
lean_inc(v_v_227_);
lean_inc(v_k_226_);
lean_dec(v_impl_148_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_250_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v_k_231_; lean_object* v_v_232_; lean_object* v___x_234_; uint8_t v_isShared_235_; uint8_t v_isSharedCheck_246_; 
v_k_231_ = lean_ctor_get(v_l_224_, 1);
v_v_232_ = lean_ctor_get(v_l_224_, 2);
v_isSharedCheck_246_ = !lean_is_exclusive(v_l_224_);
if (v_isSharedCheck_246_ == 0)
{
lean_object* v_unused_247_; lean_object* v_unused_248_; lean_object* v_unused_249_; 
v_unused_247_ = lean_ctor_get(v_l_224_, 4);
lean_dec(v_unused_247_);
v_unused_248_ = lean_ctor_get(v_l_224_, 3);
lean_dec(v_unused_248_);
v_unused_249_ = lean_ctor_get(v_l_224_, 0);
lean_dec(v_unused_249_);
v___x_234_ = v_l_224_;
v_isShared_235_ = v_isSharedCheck_246_;
goto v_resetjp_233_;
}
else
{
lean_inc(v_v_232_);
lean_inc(v_k_231_);
lean_dec(v_l_224_);
v___x_234_ = lean_box(0);
v_isShared_235_ = v_isSharedCheck_246_;
goto v_resetjp_233_;
}
v_resetjp_233_:
{
lean_object* v___x_236_; lean_object* v___x_238_; 
v___x_236_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_225_, 2);
if (v_isShared_235_ == 0)
{
lean_ctor_set(v___x_234_, 4, v_r_225_);
lean_ctor_set(v___x_234_, 3, v_r_225_);
lean_ctor_set(v___x_234_, 2, v_v_140_);
lean_ctor_set(v___x_234_, 1, v_k_139_);
lean_ctor_set(v___x_234_, 0, v___x_149_);
v___x_238_ = v___x_234_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_149_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_245_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_245_, 3, v_r_225_);
lean_ctor_set(v_reuseFailAlloc_245_, 4, v_r_225_);
v___x_238_ = v_reuseFailAlloc_245_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
lean_object* v___x_240_; 
lean_inc(v_r_225_);
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 3, v_r_225_);
lean_ctor_set(v___x_229_, 0, v___x_149_);
v___x_240_ = v___x_229_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v___x_149_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v_k_226_);
lean_ctor_set(v_reuseFailAlloc_244_, 2, v_v_227_);
lean_ctor_set(v_reuseFailAlloc_244_, 3, v_r_225_);
lean_ctor_set(v_reuseFailAlloc_244_, 4, v_r_225_);
v___x_240_ = v_reuseFailAlloc_244_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
lean_object* v___x_242_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v___x_240_);
lean_ctor_set(v___x_144_, 3, v___x_238_);
lean_ctor_set(v___x_144_, 2, v_v_232_);
lean_ctor_set(v___x_144_, 1, v_k_231_);
lean_ctor_set(v___x_144_, 0, v___x_236_);
v___x_242_ = v___x_144_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v_k_231_);
lean_ctor_set(v_reuseFailAlloc_243_, 2, v_v_232_);
lean_ctor_set(v_reuseFailAlloc_243_, 3, v___x_238_);
lean_ctor_set(v_reuseFailAlloc_243_, 4, v___x_240_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
}
}
}
}
else
{
lean_object* v_r_253_; 
v_r_253_ = lean_ctor_get(v_impl_148_, 4);
lean_inc(v_r_253_);
if (!lean_is_scalar(v_r_253_))
{
lean_object* v_k_254_; lean_object* v_v_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_266_; 
v_k_254_ = lean_ctor_get(v_impl_148_, 1);
v_v_255_ = lean_ctor_get(v_impl_148_, 2);
v_isSharedCheck_266_ = !lean_is_exclusive(v_impl_148_);
if (v_isSharedCheck_266_ == 0)
{
lean_object* v_unused_267_; lean_object* v_unused_268_; lean_object* v_unused_269_; 
v_unused_267_ = lean_ctor_get(v_impl_148_, 4);
lean_dec(v_unused_267_);
v_unused_268_ = lean_ctor_get(v_impl_148_, 3);
lean_dec(v_unused_268_);
v_unused_269_ = lean_ctor_get(v_impl_148_, 0);
lean_dec(v_unused_269_);
v___x_257_ = v_impl_148_;
v_isShared_258_ = v_isSharedCheck_266_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_v_255_);
lean_inc(v_k_254_);
lean_dec(v_impl_148_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_266_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_259_; lean_object* v___x_261_; 
v___x_259_ = lean_unsigned_to_nat(3u);
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 4, v_l_224_);
lean_ctor_set(v___x_257_, 2, v_v_140_);
lean_ctor_set(v___x_257_, 1, v_k_139_);
lean_ctor_set(v___x_257_, 0, v___x_149_);
v___x_261_ = v___x_257_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_149_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_265_, 3, v_l_224_);
lean_ctor_set(v_reuseFailAlloc_265_, 4, v_l_224_);
v___x_261_ = v_reuseFailAlloc_265_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
lean_object* v___x_263_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v_r_253_);
lean_ctor_set(v___x_144_, 3, v___x_261_);
lean_ctor_set(v___x_144_, 2, v_v_255_);
lean_ctor_set(v___x_144_, 1, v_k_254_);
lean_ctor_set(v___x_144_, 0, v___x_259_);
v___x_263_ = v___x_144_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v_k_254_);
lean_ctor_set(v_reuseFailAlloc_264_, 2, v_v_255_);
lean_ctor_set(v_reuseFailAlloc_264_, 3, v___x_261_);
lean_ctor_set(v_reuseFailAlloc_264_, 4, v_r_253_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
else
{
lean_object* v___x_270_; lean_object* v___x_272_; 
v___x_270_ = lean_unsigned_to_nat(2u);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v_impl_148_);
lean_ctor_set(v___x_144_, 3, v_r_253_);
lean_ctor_set(v___x_144_, 0, v___x_270_);
v___x_272_ = v___x_144_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v___x_270_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_273_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_273_, 3, v_r_253_);
lean_ctor_set(v_reuseFailAlloc_273_, 4, v_impl_148_);
v___x_272_ = v_reuseFailAlloc_273_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
return v___x_272_;
}
}
}
}
}
else
{
lean_object* v___x_275_; 
lean_dec(v_v_140_);
lean_dec(v_k_139_);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 2, v_v_136_);
lean_ctor_set(v___x_144_, 1, v_k_135_);
v___x_275_ = v___x_144_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v_size_138_);
lean_ctor_set(v_reuseFailAlloc_276_, 1, v_k_135_);
lean_ctor_set(v_reuseFailAlloc_276_, 2, v_v_136_);
lean_ctor_set(v_reuseFailAlloc_276_, 3, v_l_141_);
lean_ctor_set(v_reuseFailAlloc_276_, 4, v_r_142_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
else
{
lean_object* v_impl_277_; lean_object* v___x_278_; 
lean_dec(v_size_138_);
v_impl_277_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(v_k_135_, v_v_136_, v_l_141_);
v___x_278_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_142_))
{
lean_object* v_size_279_; lean_object* v_size_280_; lean_object* v_k_281_; lean_object* v_v_282_; lean_object* v_l_283_; lean_object* v_r_284_; lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v___x_287_; 
v_size_279_ = lean_ctor_get(v_r_142_, 0);
v_size_280_ = lean_ctor_get(v_impl_277_, 0);
v_k_281_ = lean_ctor_get(v_impl_277_, 1);
v_v_282_ = lean_ctor_get(v_impl_277_, 2);
v_l_283_ = lean_ctor_get(v_impl_277_, 3);
v_r_284_ = lean_ctor_get(v_impl_277_, 4);
lean_inc(v_r_284_);
v___x_285_ = lean_unsigned_to_nat(3u);
v___x_286_ = lean_nat_mul(v___x_285_, v_size_279_);
v___x_287_ = lean_nat_dec_lt(v___x_286_, v_size_280_);
lean_dec(v___x_286_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_291_; 
lean_dec(v_r_284_);
v___x_288_ = lean_nat_add(v___x_278_, v_size_280_);
v___x_289_ = lean_nat_add(v___x_288_, v_size_279_);
lean_dec(v___x_288_);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 3, v_impl_277_);
lean_ctor_set(v___x_144_, 0, v___x_289_);
v___x_291_ = v___x_144_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_289_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_292_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_292_, 3, v_impl_277_);
lean_ctor_set(v_reuseFailAlloc_292_, 4, v_r_142_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
return v___x_291_;
}
}
else
{
lean_object* v___x_294_; uint8_t v_isShared_295_; uint8_t v_isSharedCheck_349_; 
lean_inc(v_l_283_);
lean_inc(v_v_282_);
lean_inc(v_k_281_);
lean_inc(v_size_280_);
v_isSharedCheck_349_ = !lean_is_exclusive(v_impl_277_);
if (v_isSharedCheck_349_ == 0)
{
lean_object* v_unused_350_; lean_object* v_unused_351_; lean_object* v_unused_352_; lean_object* v_unused_353_; lean_object* v_unused_354_; 
v_unused_350_ = lean_ctor_get(v_impl_277_, 4);
lean_dec(v_unused_350_);
v_unused_351_ = lean_ctor_get(v_impl_277_, 3);
lean_dec(v_unused_351_);
v_unused_352_ = lean_ctor_get(v_impl_277_, 2);
lean_dec(v_unused_352_);
v_unused_353_ = lean_ctor_get(v_impl_277_, 1);
lean_dec(v_unused_353_);
v_unused_354_ = lean_ctor_get(v_impl_277_, 0);
lean_dec(v_unused_354_);
v___x_294_ = v_impl_277_;
v_isShared_295_ = v_isSharedCheck_349_;
goto v_resetjp_293_;
}
else
{
lean_dec(v_impl_277_);
v___x_294_ = lean_box(0);
v_isShared_295_ = v_isSharedCheck_349_;
goto v_resetjp_293_;
}
v_resetjp_293_:
{
lean_object* v_size_296_; lean_object* v_size_297_; lean_object* v_k_298_; lean_object* v_v_299_; lean_object* v_l_300_; lean_object* v_r_301_; lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v_size_296_ = lean_ctor_get(v_l_283_, 0);
v_size_297_ = lean_ctor_get(v_r_284_, 0);
v_k_298_ = lean_ctor_get(v_r_284_, 1);
v_v_299_ = lean_ctor_get(v_r_284_, 2);
v_l_300_ = lean_ctor_get(v_r_284_, 3);
v_r_301_ = lean_ctor_get(v_r_284_, 4);
v___x_302_ = lean_unsigned_to_nat(2u);
v___x_303_ = lean_nat_mul(v___x_302_, v_size_296_);
v___x_304_ = lean_nat_dec_lt(v_size_297_, v___x_303_);
lean_dec(v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_333_; 
lean_inc(v_r_301_);
lean_inc(v_l_300_);
lean_inc(v_v_299_);
lean_inc(v_k_298_);
v_isSharedCheck_333_ = !lean_is_exclusive(v_r_284_);
if (v_isSharedCheck_333_ == 0)
{
lean_object* v_unused_334_; lean_object* v_unused_335_; lean_object* v_unused_336_; lean_object* v_unused_337_; lean_object* v_unused_338_; 
v_unused_334_ = lean_ctor_get(v_r_284_, 4);
lean_dec(v_unused_334_);
v_unused_335_ = lean_ctor_get(v_r_284_, 3);
lean_dec(v_unused_335_);
v_unused_336_ = lean_ctor_get(v_r_284_, 2);
lean_dec(v_unused_336_);
v_unused_337_ = lean_ctor_get(v_r_284_, 1);
lean_dec(v_unused_337_);
v_unused_338_ = lean_ctor_get(v_r_284_, 0);
lean_dec(v_unused_338_);
v___x_306_ = v_r_284_;
v_isShared_307_ = v_isSharedCheck_333_;
goto v_resetjp_305_;
}
else
{
lean_dec(v_r_284_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_333_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___y_311_; lean_object* v___y_312_; lean_object* v___y_313_; lean_object* v___x_321_; lean_object* v___y_323_; 
v___x_308_ = lean_nat_add(v___x_278_, v_size_280_);
lean_dec(v_size_280_);
v___x_309_ = lean_nat_add(v___x_308_, v_size_279_);
lean_dec(v___x_308_);
v___x_321_ = lean_nat_add(v___x_278_, v_size_296_);
if (!lean_is_scalar(v_l_300_))
{
lean_object* v_size_331_; 
v_size_331_ = lean_ctor_get(v_l_300_, 0);
lean_inc(v_size_331_);
v___y_323_ = v_size_331_;
goto v___jp_322_;
}
else
{
lean_object* v___x_332_; 
v___x_332_ = lean_unsigned_to_nat(0u);
v___y_323_ = v___x_332_;
goto v___jp_322_;
}
v___jp_310_:
{
lean_object* v___x_314_; lean_object* v___x_316_; 
v___x_314_ = lean_nat_add(v___y_311_, v___y_313_);
lean_dec(v___y_313_);
lean_dec(v___y_311_);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 4, v_r_142_);
lean_ctor_set(v___x_306_, 3, v_r_301_);
lean_ctor_set(v___x_306_, 2, v_v_140_);
lean_ctor_set(v___x_306_, 1, v_k_139_);
lean_ctor_set(v___x_306_, 0, v___x_314_);
v___x_316_ = v___x_306_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v___x_314_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_320_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_320_, 3, v_r_301_);
lean_ctor_set(v_reuseFailAlloc_320_, 4, v_r_142_);
v___x_316_ = v_reuseFailAlloc_320_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
lean_object* v___x_318_; 
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 4, v___x_316_);
lean_ctor_set(v___x_294_, 3, v___y_312_);
lean_ctor_set(v___x_294_, 2, v_v_299_);
lean_ctor_set(v___x_294_, 1, v_k_298_);
lean_ctor_set(v___x_294_, 0, v___x_309_);
v___x_318_ = v___x_294_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___x_309_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v_k_298_);
lean_ctor_set(v_reuseFailAlloc_319_, 2, v_v_299_);
lean_ctor_set(v_reuseFailAlloc_319_, 3, v___y_312_);
lean_ctor_set(v_reuseFailAlloc_319_, 4, v___x_316_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
}
v___jp_322_:
{
lean_object* v___x_324_; lean_object* v___x_326_; 
v___x_324_ = lean_nat_add(v___x_321_, v___y_323_);
lean_dec(v___y_323_);
lean_dec(v___x_321_);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v_l_300_);
lean_ctor_set(v___x_144_, 3, v_l_283_);
lean_ctor_set(v___x_144_, 2, v_v_282_);
lean_ctor_set(v___x_144_, 1, v_k_281_);
lean_ctor_set(v___x_144_, 0, v___x_324_);
v___x_326_ = v___x_144_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___x_324_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_k_281_);
lean_ctor_set(v_reuseFailAlloc_330_, 2, v_v_282_);
lean_ctor_set(v_reuseFailAlloc_330_, 3, v_l_283_);
lean_ctor_set(v_reuseFailAlloc_330_, 4, v_l_300_);
v___x_326_ = v_reuseFailAlloc_330_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
lean_object* v___x_327_; 
v___x_327_ = lean_nat_add(v___x_278_, v_size_279_);
if (!lean_is_scalar(v_r_301_))
{
lean_object* v_size_328_; 
v_size_328_ = lean_ctor_get(v_r_301_, 0);
lean_inc(v_size_328_);
v___y_311_ = v___x_327_;
v___y_312_ = v___x_326_;
v___y_313_ = v_size_328_;
goto v___jp_310_;
}
else
{
lean_object* v___x_329_; 
v___x_329_ = lean_unsigned_to_nat(0u);
v___y_311_ = v___x_327_;
v___y_312_ = v___x_326_;
v___y_313_ = v___x_329_;
goto v___jp_310_;
}
}
}
}
}
else
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_344_; 
v___x_339_ = lean_nat_add(v___x_278_, v_size_280_);
lean_dec(v_size_280_);
v___x_340_ = lean_nat_add(v___x_339_, v_size_279_);
lean_dec(v___x_339_);
v___x_341_ = lean_nat_add(v___x_278_, v_size_279_);
v___x_342_ = lean_nat_add(v___x_341_, v_size_297_);
lean_dec(v___x_341_);
if (v_isShared_295_ == 0)
{
lean_ctor_set(v___x_294_, 4, v_r_142_);
lean_ctor_set(v___x_294_, 3, v_r_284_);
lean_ctor_set(v___x_294_, 2, v_v_140_);
lean_ctor_set(v___x_294_, 1, v_k_139_);
lean_ctor_set(v___x_294_, 0, v___x_342_);
v___x_344_ = v___x_294_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v___x_342_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_348_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_348_, 3, v_r_284_);
lean_ctor_set(v_reuseFailAlloc_348_, 4, v_r_142_);
v___x_344_ = v_reuseFailAlloc_348_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
lean_object* v___x_346_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v___x_344_);
lean_ctor_set(v___x_144_, 3, v_l_283_);
lean_ctor_set(v___x_144_, 2, v_v_282_);
lean_ctor_set(v___x_144_, 1, v_k_281_);
lean_ctor_set(v___x_144_, 0, v___x_340_);
v___x_346_ = v___x_144_;
goto v_reusejp_345_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_k_281_);
lean_ctor_set(v_reuseFailAlloc_347_, 2, v_v_282_);
lean_ctor_set(v_reuseFailAlloc_347_, 3, v_l_283_);
lean_ctor_set(v_reuseFailAlloc_347_, 4, v___x_344_);
v___x_346_ = v_reuseFailAlloc_347_;
goto v_reusejp_345_;
}
v_reusejp_345_:
{
return v___x_346_;
}
}
}
}
}
}
else
{
lean_object* v_l_355_; 
v_l_355_ = lean_ctor_get(v_impl_277_, 3);
if (!lean_is_scalar(v_l_355_))
{
lean_object* v_r_356_; lean_object* v_k_357_; lean_object* v_v_358_; lean_object* v___x_360_; uint8_t v_isShared_361_; uint8_t v_isSharedCheck_369_; 
lean_inc_ref(v_l_355_);
v_r_356_ = lean_ctor_get(v_impl_277_, 4);
v_k_357_ = lean_ctor_get(v_impl_277_, 1);
v_v_358_ = lean_ctor_get(v_impl_277_, 2);
v_isSharedCheck_369_ = !lean_is_exclusive(v_impl_277_);
if (v_isSharedCheck_369_ == 0)
{
lean_object* v_unused_370_; lean_object* v_unused_371_; 
v_unused_370_ = lean_ctor_get(v_impl_277_, 3);
lean_dec(v_unused_370_);
v_unused_371_ = lean_ctor_get(v_impl_277_, 0);
lean_dec(v_unused_371_);
v___x_360_ = v_impl_277_;
v_isShared_361_ = v_isSharedCheck_369_;
goto v_resetjp_359_;
}
else
{
lean_inc(v_r_356_);
lean_inc(v_v_358_);
lean_inc(v_k_357_);
lean_dec(v_impl_277_);
v___x_360_ = lean_box(0);
v_isShared_361_ = v_isSharedCheck_369_;
goto v_resetjp_359_;
}
v_resetjp_359_:
{
lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_362_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_356_);
if (v_isShared_361_ == 0)
{
lean_ctor_set(v___x_360_, 3, v_r_356_);
lean_ctor_set(v___x_360_, 2, v_v_140_);
lean_ctor_set(v___x_360_, 1, v_k_139_);
lean_ctor_set(v___x_360_, 0, v___x_278_);
v___x_364_ = v___x_360_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___x_278_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_368_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_368_, 3, v_r_356_);
lean_ctor_set(v_reuseFailAlloc_368_, 4, v_r_356_);
v___x_364_ = v_reuseFailAlloc_368_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
lean_object* v___x_366_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v___x_364_);
lean_ctor_set(v___x_144_, 3, v_l_355_);
lean_ctor_set(v___x_144_, 2, v_v_358_);
lean_ctor_set(v___x_144_, 1, v_k_357_);
lean_ctor_set(v___x_144_, 0, v___x_362_);
v___x_366_ = v___x_144_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_362_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_k_357_);
lean_ctor_set(v_reuseFailAlloc_367_, 2, v_v_358_);
lean_ctor_set(v_reuseFailAlloc_367_, 3, v_l_355_);
lean_ctor_set(v_reuseFailAlloc_367_, 4, v___x_364_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
return v___x_366_;
}
}
}
}
else
{
lean_object* v_r_372_; 
v_r_372_ = lean_ctor_get(v_impl_277_, 4);
lean_inc(v_r_372_);
if (!lean_is_scalar(v_r_372_))
{
lean_object* v_k_373_; lean_object* v_v_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_397_; 
lean_inc(v_l_355_);
v_k_373_ = lean_ctor_get(v_impl_277_, 1);
v_v_374_ = lean_ctor_get(v_impl_277_, 2);
v_isSharedCheck_397_ = !lean_is_exclusive(v_impl_277_);
if (v_isSharedCheck_397_ == 0)
{
lean_object* v_unused_398_; lean_object* v_unused_399_; lean_object* v_unused_400_; 
v_unused_398_ = lean_ctor_get(v_impl_277_, 4);
lean_dec(v_unused_398_);
v_unused_399_ = lean_ctor_get(v_impl_277_, 3);
lean_dec(v_unused_399_);
v_unused_400_ = lean_ctor_get(v_impl_277_, 0);
lean_dec(v_unused_400_);
v___x_376_ = v_impl_277_;
v_isShared_377_ = v_isSharedCheck_397_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_v_374_);
lean_inc(v_k_373_);
lean_dec(v_impl_277_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_397_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v_k_378_; lean_object* v_v_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_393_; 
v_k_378_ = lean_ctor_get(v_r_372_, 1);
v_v_379_ = lean_ctor_get(v_r_372_, 2);
v_isSharedCheck_393_ = !lean_is_exclusive(v_r_372_);
if (v_isSharedCheck_393_ == 0)
{
lean_object* v_unused_394_; lean_object* v_unused_395_; lean_object* v_unused_396_; 
v_unused_394_ = lean_ctor_get(v_r_372_, 4);
lean_dec(v_unused_394_);
v_unused_395_ = lean_ctor_get(v_r_372_, 3);
lean_dec(v_unused_395_);
v_unused_396_ = lean_ctor_get(v_r_372_, 0);
lean_dec(v_unused_396_);
v___x_381_ = v_r_372_;
v_isShared_382_ = v_isSharedCheck_393_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_v_379_);
lean_inc(v_k_378_);
lean_dec(v_r_372_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_393_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_383_; lean_object* v___x_385_; 
v___x_383_ = lean_unsigned_to_nat(3u);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 4, v_l_355_);
lean_ctor_set(v___x_381_, 3, v_l_355_);
lean_ctor_set(v___x_381_, 2, v_v_374_);
lean_ctor_set(v___x_381_, 1, v_k_373_);
lean_ctor_set(v___x_381_, 0, v___x_278_);
v___x_385_ = v___x_381_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v___x_278_);
lean_ctor_set(v_reuseFailAlloc_392_, 1, v_k_373_);
lean_ctor_set(v_reuseFailAlloc_392_, 2, v_v_374_);
lean_ctor_set(v_reuseFailAlloc_392_, 3, v_l_355_);
lean_ctor_set(v_reuseFailAlloc_392_, 4, v_l_355_);
v___x_385_ = v_reuseFailAlloc_392_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
lean_object* v___x_387_; 
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 4, v_l_355_);
lean_ctor_set(v___x_376_, 2, v_v_140_);
lean_ctor_set(v___x_376_, 1, v_k_139_);
lean_ctor_set(v___x_376_, 0, v___x_278_);
v___x_387_ = v___x_376_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_278_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_391_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_391_, 3, v_l_355_);
lean_ctor_set(v_reuseFailAlloc_391_, 4, v_l_355_);
v___x_387_ = v_reuseFailAlloc_391_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_389_; 
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v___x_387_);
lean_ctor_set(v___x_144_, 3, v___x_385_);
lean_ctor_set(v___x_144_, 2, v_v_379_);
lean_ctor_set(v___x_144_, 1, v_k_378_);
lean_ctor_set(v___x_144_, 0, v___x_383_);
v___x_389_ = v___x_144_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_383_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v_k_378_);
lean_ctor_set(v_reuseFailAlloc_390_, 2, v_v_379_);
lean_ctor_set(v_reuseFailAlloc_390_, 3, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_390_, 4, v___x_387_);
v___x_389_ = v_reuseFailAlloc_390_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
return v___x_389_;
}
}
}
}
}
}
else
{
lean_object* v___x_401_; lean_object* v___x_403_; 
v___x_401_ = lean_unsigned_to_nat(2u);
if (v_isShared_145_ == 0)
{
lean_ctor_set(v___x_144_, 4, v_r_372_);
lean_ctor_set(v___x_144_, 3, v_impl_277_);
lean_ctor_set(v___x_144_, 0, v___x_401_);
v___x_403_ = v___x_144_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v___x_401_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_404_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_404_, 3, v_impl_277_);
lean_ctor_set(v_reuseFailAlloc_404_, 4, v_r_372_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_406_ = lean_unsigned_to_nat(1u);
v___x_407_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v_k_135_);
lean_ctor_set(v___x_407_, 2, v_v_136_);
lean_ctor_set(v___x_407_, 3, v_t_137_);
lean_ctor_set(v___x_407_, 4, v_t_137_);
return v___x_407_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_markVar(lean_object* v_x_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_foundJPs_417_; lean_object* v___y_418_; lean_object* v___y_419_; lean_object* v___y_420_; lean_object* v___y_425_; lean_object* v___x_432_; lean_object* v_foundVars_433_; uint8_t v___x_434_; 
v___x_432_ = lean_st_ref_get(v_a_412_);
v_foundVars_433_ = lean_ctor_get(v___x_432_, 0);
lean_inc(v_foundVars_433_);
lean_dec(v___x_432_);
v___x_434_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_x_410_, v_foundVars_433_);
lean_dec(v_foundVars_433_);
if (v___x_434_ == 0)
{
v___y_425_ = v_a_412_;
goto v___jp_424_;
}
else
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_435_ = ((lean_object*)(l_Lean_IR_Checker_markVar___closed__0));
v___x_436_ = l_Nat_reprFast(v_x_410_);
lean_dec(v_x_410_);
v___x_437_ = lean_string_append(v___x_435_, v___x_436_);
lean_dec_ref(v___x_436_);
v___x_438_ = ((lean_object*)(l_Lean_IR_Checker_markVar___closed__1));
v___x_439_ = lean_string_append(v___x_437_, v___x_438_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_439_, v_a_411_, v_a_412_, v_a_413_, v_a_414_);
}
v___jp_416_:
{
lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v_tag_423_; 
v___x_421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_421_, 0, v___y_420_);
lean_ctor_set(v___x_421_, 1, v_foundJPs_417_);
v___x_422_ = lean_st_ref_put(v___y_418_, v___x_421_);
v_tag_423_ = 0;
struct lean_results_1 _res = {v___y_419_, v_tag_423_};
return _res;
}
v___jp_424_:
{
lean_object* v___x_426_; lean_object* v_foundVars_427_; lean_object* v_foundJPs_428_; lean_object* v___x_429_; uint8_t v___x_430_; 
v___x_426_ = lean_st_ref_take(v___y_425_);
v_foundVars_427_ = lean_ctor_get(v___x_426_, 0);
lean_inc(v_foundVars_427_);
v_foundJPs_428_ = lean_ctor_get(v___x_426_, 1);
lean_inc(v_foundJPs_428_);
lean_dec(v___x_426_);
v___x_429_ = lean_box(0);
v___x_430_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_x_410_, v_foundVars_427_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; 
v___x_431_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(v_x_410_, v___x_429_, v_foundVars_427_);
v_foundJPs_417_ = v_foundJPs_428_;
v___y_418_ = v___y_425_;
v___y_419_ = v___x_429_;
v___y_420_ = v___x_431_;
goto v___jp_416_;
}
else
{
lean_dec(v_x_410_);
v_foundJPs_417_ = v_foundJPs_428_;
v___y_418_ = v___y_425_;
v___y_419_ = v___x_429_;
v___y_420_ = v_foundVars_427_;
goto v___jp_416_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markVar___boxed(lean_object* v_x_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_){
_start:
{
lean_object* v_res_448_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_markVar(v_x_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_);
v_res_448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_448_, 0, _res.v0);
}
lean_dec(v_a_446_);
lean_dec_ref(v_a_445_);
lean_dec(v_a_444_);
lean_dec_ref(v_a_443_);
return v_res_448_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0(lean_object* v_00_u03b2_449_, lean_object* v_k_450_, lean_object* v_t_451_){
_start:
{
uint8_t v___x_452_; 
v___x_452_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_k_450_, v_t_451_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___boxed(lean_object* v_00_u03b2_453_, lean_object* v_k_454_, lean_object* v_t_455_){
_start:
{
uint8_t v_res_456_; lean_object* v_r_457_; 
v_res_456_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0(v_00_u03b2_453_, v_k_454_, v_t_455_);
lean_dec(v_t_455_);
lean_dec(v_k_454_);
v_r_457_ = lean_box(v_res_456_);
return v_r_457_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1(lean_object* v_00_u03b2_458_, lean_object* v_k_459_, lean_object* v_v_460_, lean_object* v_t_461_, lean_object* v_hl_462_){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(v_k_459_, v_v_460_, v_t_461_);
return v___x_463_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_markJP(lean_object* v_j_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_){
_start:
{
lean_object* v___y_472_; lean_object* v___y_473_; lean_object* v___y_474_; lean_object* v___y_475_; lean_object* v___y_480_; lean_object* v___x_487_; lean_object* v_foundJPs_488_; uint8_t v___x_489_; 
v___x_487_ = lean_st_ref_get(v_a_467_);
v_foundJPs_488_ = lean_ctor_get(v___x_487_, 1);
lean_inc(v_foundJPs_488_);
lean_dec(v___x_487_);
v___x_489_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_j_465_, v_foundJPs_488_);
lean_dec(v_foundJPs_488_);
if (v___x_489_ == 0)
{
v___y_480_ = v_a_467_;
goto v___jp_479_;
}
else
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_490_ = ((lean_object*)(l_Lean_IR_Checker_markJP___closed__0));
v___x_491_ = l_Nat_reprFast(v_j_465_);
lean_dec(v_j_465_);
v___x_492_ = lean_string_append(v___x_490_, v___x_491_);
lean_dec_ref(v___x_491_);
v___x_493_ = ((lean_object*)(l_Lean_IR_Checker_markVar___closed__1));
v___x_494_ = lean_string_append(v___x_492_, v___x_493_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_494_, v_a_466_, v_a_467_, v_a_468_, v_a_469_);
}
v___jp_471_:
{
lean_object* v___x_476_; lean_object* v___x_477_; uint8_t v_tag_478_; 
v___x_476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_476_, 0, v___y_472_);
lean_ctor_set(v___x_476_, 1, v___y_475_);
v___x_477_ = lean_st_ref_put(v___y_474_, v___x_476_);
v_tag_478_ = 0;
struct lean_results_1 _res = {v___y_473_, v_tag_478_};
return _res;
}
v___jp_479_:
{
lean_object* v___x_481_; lean_object* v_foundVars_482_; lean_object* v_foundJPs_483_; lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_481_ = lean_st_ref_take(v___y_480_);
v_foundVars_482_ = lean_ctor_get(v___x_481_, 0);
lean_inc(v_foundVars_482_);
v_foundJPs_483_ = lean_ctor_get(v___x_481_, 1);
lean_inc(v_foundJPs_483_);
lean_dec(v___x_481_);
v___x_484_ = lean_box(0);
v___x_485_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_j_465_, v_foundJPs_483_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; 
v___x_486_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(v_j_465_, v___x_484_, v_foundJPs_483_);
v___y_472_ = v_foundVars_482_;
v___y_473_ = v___x_484_;
v___y_474_ = v___y_480_;
v___y_475_ = v___x_486_;
goto v___jp_471_;
}
else
{
lean_dec(v_j_465_);
v___y_472_ = v_foundVars_482_;
v___y_473_ = v___x_484_;
v___y_474_ = v___y_480_;
v___y_475_ = v_foundJPs_483_;
goto v___jp_471_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markJP___boxed(lean_object* v_j_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_){
_start:
{
lean_object* v_res_503_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_markJP(v_j_497_, v_a_498_, v_a_499_, v_a_500_, v_a_501_);
v_res_503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_503_, 0, _res.v0);
}
lean_dec(v_a_501_);
lean_dec_ref(v_a_500_);
lean_dec(v_a_499_);
lean_dec_ref(v_a_498_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_504_, lean_object* v_vals_505_, lean_object* v_k_506_, lean_object* v_miss_507_, size_t v_i_508_){
_start:
{
size_t v___x_509_; uint8_t v___x_510_; 
v___x_509_ = lean_array_size(v_keys_504_);
v___x_510_ = lean_usize_dec_lt(v_i_508_, v___x_509_);
if (v___x_510_ == 0)
{
lean_inc(v_miss_507_);
return v_miss_507_;
}
else
{
lean_object* v_key_511_; uint8_t v___x_512_; 
v_key_511_ = lean_array_uget_borrowed(v_keys_504_, v_i_508_);
v___x_512_ = lean_name_eq(v_k_506_, v_key_511_);
if (v___x_512_ == 0)
{
size_t v___x_513_; size_t v___x_514_; 
v___x_513_ = ((size_t)1ULL);
v___x_514_ = lean_usize_add(v_i_508_, v___x_513_);
v_i_508_ = v___x_514_;
goto _start;
}
else
{
lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_516_ = lean_array_uget_borrowed(v_vals_505_, v_i_508_);
lean_inc(v___x_516_);
v___x_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
return v___x_517_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_518_, lean_object* v_vals_519_, lean_object* v_k_520_, lean_object* v_miss_521_, lean_object* v_i_522_){
_start:
{
size_t v_i_boxed_523_; lean_object* v_res_524_; 
v_i_boxed_523_ = lean_unbox_usize(v_i_522_);
lean_dec(v_i_522_);
v_res_524_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg(v_keys_518_, v_vals_519_, v_k_520_, v_miss_521_, v_i_boxed_523_);
lean_dec(v_miss_521_);
lean_dec(v_k_520_);
lean_dec_ref(v_vals_519_);
lean_dec_ref(v_keys_518_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg(lean_object* v_x_525_, size_t v_x_526_, lean_object* v_x_527_){
_start:
{
if (lean_ptr_tag(v_x_525_) == 0)
{
lean_object* v_es_528_; lean_object* v___x_529_; size_t v___x_530_; size_t v___x_531_; lean_object* v_j_532_; lean_object* v___x_533_; 
v_es_528_ = lean_ctor_get(v_x_525_, 0);
v___x_529_ = lean_box(2);
v___x_530_ = ((size_t)31ULL);
v___x_531_ = lean_usize_land(v_x_526_, v___x_530_);
v_j_532_ = lean_usize_to_nat(v___x_531_);
v___x_533_ = lean_array_get_borrowed(v___x_529_, v_es_528_, v_j_532_);
lean_dec(v_j_532_);
switch(lean_obj_tag(v___x_533_))
{
case 0:
{
lean_object* v_key_534_; lean_object* v_val_535_; uint8_t v___x_536_; 
v_key_534_ = lean_ctor_get(v___x_533_, 0);
v_val_535_ = lean_ctor_get(v___x_533_, 1);
v___x_536_ = lean_name_eq(v_x_527_, v_key_534_);
if (v___x_536_ == 0)
{
lean_object* v___x_537_; 
v___x_537_ = lean_box(0);
return v___x_537_;
}
else
{
lean_object* v___x_538_; 
lean_inc(v_val_535_);
v___x_538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_538_, 0, v_val_535_);
return v___x_538_;
}
}
case 1:
{
lean_object* v_node_539_; size_t v___x_540_; size_t v___x_541_; 
v_node_539_ = lean_ctor_get(v___x_533_, 0);
v___x_540_ = ((size_t)5ULL);
v___x_541_ = lean_usize_shift_right(v_x_526_, v___x_540_);
v_x_525_ = v_node_539_;
v_x_526_ = v___x_541_;
goto _start;
}
case 2:
{
lean_object* v___x_543_; 
v___x_543_ = lean_box(0);
return v___x_543_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_544_; lean_object* v_vs_545_; lean_object* v___x_546_; size_t v_i_547_; lean_object* v___x_548_; 
v_ks_544_ = lean_ctor_get(v_x_525_, 0);
v_vs_545_ = lean_ctor_get(v_x_525_, 1);
v___x_546_ = lean_box(0);
v_i_547_ = ((size_t)0ULL);
v___x_548_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg(v_ks_544_, v_vs_545_, v_x_527_, v___x_546_, v_i_547_);
return v___x_548_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg___boxed(lean_object* v_x_549_, lean_object* v_x_550_, lean_object* v_x_551_){
_start:
{
size_t v_x_943__boxed_552_; lean_object* v_res_553_; 
v_x_943__boxed_552_ = lean_unbox_usize(v_x_550_);
lean_dec(v_x_550_);
v_res_553_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg(v_x_549_, v_x_943__boxed_552_, v_x_551_);
lean_dec(v_x_551_);
lean_dec_ref(v_x_549_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg(lean_object* v_x_554_, lean_object* v_x_555_){
_start:
{
uint64_t v___y_557_; 
if (lean_obj_tag(v_x_555_) == 0)
{
uint64_t v___x_560_; 
v___x_560_ = 1723ULL;
v___y_557_ = v___x_560_;
goto v___jp_556_;
}
else
{
uint64_t v_hash_561_; 
v_hash_561_ = lean_ctor_get_uint64(v_x_555_, sizeof(void*)*2);
v___y_557_ = v_hash_561_;
goto v___jp_556_;
}
v___jp_556_:
{
size_t v___x_558_; lean_object* v___x_559_; 
v___x_558_ = lean_uint64_to_usize(v___y_557_);
v___x_559_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg(v_x_554_, v___x_558_, v_x_555_);
return v___x_559_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg___boxed(lean_object* v_x_562_, lean_object* v_x_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg(v_x_562_, v_x_563_);
lean_dec(v_x_563_);
lean_dec_ref(v_x_562_);
return v_res_564_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_getDecl(lean_object* v_c_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_){
_start:
{
lean_object* v___x_573_; lean_object* v_decls_574_; lean_object* v___x_575_; 
v___x_573_ = lean_st_ref_get(v_a_571_);
v_decls_574_ = lean_ctor_get(v_a_568_, 2);
v___x_575_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg(v_decls_574_, v_c_567_);
if (!lean_is_scalar(v___x_575_))
{
lean_object* v_val_588_; uint8_t v_tag_589_; 
lean_dec(v___x_573_);
lean_dec(v_c_567_);
v_val_588_ = lean_ctor_get(v___x_575_, 0);
lean_inc(v_val_588_);
lean_dec_ref_known(v___x_575_, 1);
v_tag_589_ = 0;
struct lean_results_1 _res = {v_val_588_, v_tag_589_};
return _res;
}
else
{
lean_object* v_env_576_; lean_object* v___x_577_; 
v_env_576_ = lean_ctor_get(v___x_573_, 0);
lean_inc_ref(v_env_576_);
lean_dec(v___x_573_);
v___x_577_ = l_Lean_IR_findEnvDecl(v_env_576_, v_c_567_);
lean_dec_ref(v_env_576_);
if (!lean_is_scalar(v___x_577_))
{
lean_object* v_val_586_; uint8_t v_tag_587_; 
lean_dec(v_c_567_);
v_val_586_ = lean_ctor_get(v___x_577_, 0);
lean_inc(v_val_586_);
lean_dec_ref_known(v___x_577_, 1);
v_tag_587_ = 0;
struct lean_results_1 _res = {v_val_586_, v_tag_587_};
return _res;
}
else
{
lean_object* v___x_578_; uint8_t v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_578_ = ((lean_object*)(l_Lean_IR_Checker_getDecl___closed__0));
v___x_579_ = 1;
v___x_580_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_567_, v___x_579_);
v___x_581_ = lean_string_append(v___x_578_, v___x_580_);
lean_dec_ref(v___x_580_);
v___x_582_ = ((lean_object*)(l_Lean_IR_Checker_getDecl___closed__1));
v___x_583_ = lean_string_append(v___x_581_, v___x_582_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_583_, v_a_568_, v_a_569_, v_a_570_, v_a_571_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getDecl___boxed(lean_object* v_c_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_res_596_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_getDecl(v_c_590_, v_a_591_, v_a_592_, v_a_593_, v_a_594_);
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
lean_dec(v_a_594_);
lean_dec_ref(v_a_593_);
lean_dec(v_a_592_);
lean_dec_ref(v_a_591_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0(lean_object* v_00_u03b2_597_, lean_object* v_x_598_, lean_object* v_x_599_){
_start:
{
lean_object* v___x_600_; 
v___x_600_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg(v_x_598_, v_x_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___boxed(lean_object* v_00_u03b2_601_, lean_object* v_x_602_, lean_object* v_x_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0(v_00_u03b2_601_, v_x_602_, v_x_603_);
lean_dec(v_x_603_);
lean_dec_ref(v_x_602_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0(lean_object* v_00_u03b2_605_, lean_object* v_x_606_, size_t v_x_607_, lean_object* v_x_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg(v_x_606_, v_x_607_, v_x_608_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_610_, lean_object* v_x_611_, lean_object* v_x_612_, lean_object* v_x_613_){
_start:
{
size_t v_x_1057__boxed_614_; lean_object* v_res_615_; 
v_x_1057__boxed_614_ = lean_unbox_usize(v_x_612_);
lean_dec(v_x_612_);
v_res_615_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0(v_00_u03b2_610_, v_x_611_, v_x_1057__boxed_614_, v_x_613_);
lean_dec(v_x_613_);
lean_dec_ref(v_x_611_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_616_, lean_object* v_keys_617_, lean_object* v_vals_618_, lean_object* v_heq_619_, lean_object* v_k_620_, lean_object* v_miss_621_, size_t v_i_622_){
_start:
{
lean_object* v___x_623_; 
v___x_623_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg(v_keys_617_, v_vals_618_, v_k_620_, v_miss_621_, v_i_622_);
return v___x_623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_624_, lean_object* v_keys_625_, lean_object* v_vals_626_, lean_object* v_heq_627_, lean_object* v_k_628_, lean_object* v_miss_629_, lean_object* v_i_630_){
_start:
{
size_t v_i_boxed_631_; lean_object* v_res_632_; 
v_i_boxed_631_ = lean_unbox_usize(v_i_630_);
lean_dec(v_i_630_);
v_res_632_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1(v_00_u03b2_624_, v_keys_625_, v_vals_626_, v_heq_627_, v_k_628_, v_miss_629_, v_i_boxed_631_);
lean_dec(v_miss_629_);
lean_dec(v_k_628_);
lean_dec_ref(v_vals_626_);
lean_dec_ref(v_keys_625_);
return v_res_632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkVar(lean_object* v_x_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_){
_start:
{
lean_object* v_localCtx_645_; uint8_t v___x_646_; 
v_localCtx_645_ = lean_ctor_get(v_a_637_, 0);
v___x_646_ = l_Lean_IR_LocalContext_isLocalVar(v_localCtx_645_, v_x_636_);
if (v___x_646_ == 0)
{
uint8_t v___x_647_; 
v___x_647_ = l_Lean_IR_LocalContext_isParam(v_localCtx_645_, v_x_636_);
if (v___x_647_ == 0)
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_648_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__0));
v___x_649_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__1));
v___x_650_ = l_Nat_reprFast(v_x_636_);
v___x_651_ = lean_string_append(v___x_649_, v___x_650_);
lean_dec_ref(v___x_650_);
v___x_652_ = lean_string_append(v___x_648_, v___x_651_);
lean_dec_ref(v___x_651_);
v___x_653_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v___x_654_ = lean_string_append(v___x_652_, v___x_653_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_654_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
}
else
{
goto v___jp_642_;
}
}
else
{
goto v___jp_642_;
}
v___jp_642_:
{
lean_object* v___x_643_; uint8_t v_tag_644_; 
v___x_643_ = lean_box(0);
v_tag_644_ = 0;
struct lean_results_1 _res = {v___x_643_, v_tag_644_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVar___boxed(lean_object* v_x_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_){
_start:
{
lean_object* v_res_663_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVar(v_x_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_);
v_res_663_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_663_, 0, _res.v0);
}
lean_dec(v_a_661_);
lean_dec_ref(v_a_660_);
lean_dec(v_a_659_);
lean_dec_ref(v_a_658_);
lean_dec(v_x_657_);
return v_res_663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkJP(lean_object* v_j_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_){
_start:
{
lean_object* v_localCtx_672_; uint8_t v___x_673_; 
v_localCtx_672_ = lean_ctor_get(v_a_667_, 0);
v___x_673_ = l_Lean_IR_LocalContext_isJP(v_localCtx_672_, v_j_666_);
if (v___x_673_ == 0)
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_674_ = ((lean_object*)(l_Lean_IR_Checker_checkJP___closed__0));
v___x_675_ = ((lean_object*)(l_Lean_IR_Checker_checkJP___closed__1));
v___x_676_ = l_Nat_reprFast(v_j_666_);
v___x_677_ = lean_string_append(v___x_675_, v___x_676_);
lean_dec_ref(v___x_676_);
v___x_678_ = lean_string_append(v___x_674_, v___x_677_);
lean_dec_ref(v___x_677_);
v___x_679_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v___x_680_ = lean_string_append(v___x_678_, v___x_679_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_680_, v_a_667_, v_a_668_, v_a_669_, v_a_670_);
}
else
{
lean_object* v___x_683_; uint8_t v_tag_684_; 
v___x_683_ = lean_box(0);
v_tag_684_ = 0;
struct lean_results_1 _res = {v___x_683_, v_tag_684_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkJP___boxed(lean_object* v_j_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_){
_start:
{
lean_object* v_res_691_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkJP(v_j_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_);
v_res_691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_691_, 0, _res.v0);
}
lean_dec(v_a_689_);
lean_dec_ref(v_a_688_);
lean_dec(v_a_687_);
lean_dec_ref(v_a_686_);
lean_dec(v_j_685_);
return v_res_691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkArg(lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_){
_start:
{
if (!lean_is_scalar(v_a_692_))
{
lean_object* v_id_698_; 
v_id_698_ = lean_ctor_get(v_a_692_, 0);
return l_Lean_IR_Checker_checkVar(v_id_698_, v_a_693_, v_a_694_, v_a_695_, v_a_696_);
}
else
{
lean_object* v___x_701_; uint8_t v_tag_702_; 
v___x_701_ = lean_box(0);
v_tag_702_ = 0;
struct lean_results_1 _res = {v___x_701_, v_tag_702_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArg___boxed(lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_){
_start:
{
lean_object* v_res_709_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkArg(v_a_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v_res_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_709_, 0, _res.v0);
}
lean_dec(v_a_707_);
lean_dec_ref(v_a_706_);
lean_dec(v_a_705_);
lean_dec_ref(v_a_704_);
lean_dec(v_a_703_);
return v_res_709_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0(lean_object* v_as_710_, size_t v_i_711_, size_t v_stop_712_, lean_object* v_b_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
uint8_t v___x_719_; 
v___x_719_ = lean_usize_dec_eq(v_i_711_, v_stop_712_);
if (v___x_719_ == 0)
{
lean_object* v___x_720_; lean_object* v___y_721_; uint8_t v___y_722_; 
v___x_720_ = lean_array_uget_borrowed(v_as_710_, v_i_711_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkArg(v___x_720_, v___y_714_, v___y_715_, v___y_716_, v___y_717_);
v___y_721_ = _res.v0;
v___y_722_ = _res.v1;
}
if (v___y_722_ == 0)
{
size_t v___x_723_; size_t v___x_724_; 
v___x_723_ = ((size_t)1ULL);
v___x_724_ = lean_usize_add(v_i_711_, v___x_723_);
v_i_711_ = v___x_724_;
v_b_713_ = v___y_721_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_721_, v___y_722_};
return _res;
}
}
else
{
uint8_t v_tag_727_; 
v_tag_727_ = 0;
struct lean_results_1 _res = {v_b_713_, v_tag_727_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0___boxed(lean_object* v_as_728_, lean_object* v_i_729_, lean_object* v_stop_730_, lean_object* v_b_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
size_t v_i_boxed_737_; size_t v_stop_boxed_738_; lean_object* v_res_739_; 
v_i_boxed_737_ = lean_unbox_usize(v_i_729_);
lean_dec(v_i_729_);
v_stop_boxed_738_ = lean_unbox_usize(v_stop_730_);
lean_dec(v_stop_730_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0(v_as_728_, v_i_boxed_737_, v_stop_boxed_738_, v_b_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_);
v_res_739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_739_, 0, _res.v0);
}
lean_dec(v___y_735_);
lean_dec_ref(v___y_734_);
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
lean_dec_ref(v_as_728_);
return v_res_739_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkArgs(lean_object* v_as_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_){
_start:
{
lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v___x_749_; 
v___x_746_ = lean_unsigned_to_nat(0u);
v___x_747_ = lean_array_get_size(v_as_740_);
v___x_748_ = lean_box(0);
v___x_749_ = lean_nat_dec_lt(v___x_746_, v___x_747_);
if (v___x_749_ == 0)
{
uint8_t v_tag_750_; 
v_tag_750_ = 0;
struct lean_results_1 _res = {v___x_748_, v_tag_750_};
return _res;
}
else
{
size_t v___x_751_; size_t v___x_752_; 
v___x_751_ = ((size_t)0ULL);
v___x_752_ = lean_usize_of_nat(v___x_747_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0(v_as_740_, v___x_751_, v___x_752_, v___x_748_, v_a_741_, v_a_742_, v_a_743_, v_a_744_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArgs___boxed(lean_object* v_as_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_){
_start:
{
lean_object* v_res_761_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkArgs(v_as_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_);
v_res_761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_761_, 0, _res.v0);
}
lean_dec(v_a_759_);
lean_dec_ref(v_a_758_);
lean_dec(v_a_757_);
lean_dec_ref(v_a_756_);
lean_dec_ref(v_as_755_);
return v_res_761_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkEqTypes(lean_object* v_ty_u2081_763_, lean_object* v_ty_u2082_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_){
_start:
{
uint8_t v___x_770_; 
v___x_770_ = l_Lean_IR_instBEqIRType_beq(v_ty_u2081_763_, v_ty_u2082_764_);
if (v___x_770_ == 0)
{
lean_object* v___x_771_; 
v___x_771_ = ((lean_object*)(l_Lean_IR_Checker_checkEqTypes___closed__0));
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_771_, v_a_765_, v_a_766_, v_a_767_, v_a_768_);
}
else
{
lean_object* v___x_774_; uint8_t v_tag_775_; 
v___x_774_ = lean_box(0);
v_tag_775_ = 0;
struct lean_results_1 _res = {v___x_774_, v_tag_775_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkEqTypes___boxed(lean_object* v_ty_u2081_776_, lean_object* v_ty_u2082_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_){
_start:
{
lean_object* v_res_783_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkEqTypes(v_ty_u2081_776_, v_ty_u2082_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_);
v_res_783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_783_, 0, _res.v0);
}
lean_dec(v_a_781_);
lean_dec_ref(v_a_780_);
lean_dec(v_a_779_);
lean_dec_ref(v_a_778_);
lean_dec(v_ty_u2082_777_);
lean_dec(v_ty_u2081_776_);
return v_res_783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkType(lean_object* v_ty_786_, lean_object* v_p_787_, lean_object* v_suffix_x3f_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_){
_start:
{
lean_object* v___x_794_; uint8_t v___x_795_; 
lean_inc(v_ty_786_);
v___x_794_ = lean_apply_1(v_p_787_, v_ty_786_);
v___x_795_ = lean_unbox(v___x_794_);
if (v___x_795_ == 0)
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v_msg_803_; 
v___x_796_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_797_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_ty_786_);
v___x_798_ = l_Std_Format_defWidth;
v___x_799_ = lean_unsigned_to_nat(0u);
v___x_800_ = l_Std_Format_pretty(v___x_797_, v___x_798_, v___x_799_, v___x_799_);
v___x_801_ = lean_string_append(v___x_796_, v___x_800_);
lean_dec_ref(v___x_800_);
v___x_802_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_803_ = lean_string_append(v___x_801_, v___x_802_);
if (lean_obj_tag(v_suffix_x3f_788_) == 1)
{
lean_object* v_val_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v_msg_807_; 
v_val_804_ = lean_ctor_get(v_suffix_x3f_788_, 0);
v___x_805_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_806_ = lean_string_append(v_msg_803_, v___x_805_);
v_msg_807_ = lean_string_append(v___x_806_, v_val_804_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_807_, v_a_789_, v_a_790_, v_a_791_, v_a_792_);
}
else
{
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_803_, v_a_789_, v_a_790_, v_a_791_, v_a_792_);
}
}
else
{
lean_object* v___x_812_; uint8_t v_tag_813_; 
lean_dec(v_ty_786_);
v___x_812_ = lean_box(0);
v_tag_813_ = 0;
struct lean_results_1 _res = {v___x_812_, v_tag_813_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkType___boxed(lean_object* v_ty_814_, lean_object* v_p_815_, lean_object* v_suffix_x3f_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_){
_start:
{
lean_object* v_res_822_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkType(v_ty_814_, v_p_815_, v_suffix_x3f_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_);
v_res_822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_822_, 0, _res.v0);
}
lean_dec(v_a_820_);
lean_dec_ref(v_a_819_);
lean_dec(v_a_818_);
lean_dec_ref(v_a_817_);
lean_dec(v_suffix_x3f_816_);
return v_res_822_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkObjType(lean_object* v_ty_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_){
_start:
{
uint8_t v___x_830_; 
v___x_830_ = l_Lean_IR_IRType_isObj(v_ty_824_);
if (v___x_830_ == 0)
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v_msg_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v_msg_842_; 
v___x_831_ = ((lean_object*)(l_Lean_IR_Checker_checkObjType___closed__0));
v___x_832_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_833_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_ty_824_);
v___x_834_ = l_Std_Format_defWidth;
v___x_835_ = lean_unsigned_to_nat(0u);
v___x_836_ = l_Std_Format_pretty(v___x_833_, v___x_834_, v___x_835_, v___x_835_);
v___x_837_ = lean_string_append(v___x_832_, v___x_836_);
lean_dec_ref(v___x_836_);
v___x_838_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_839_ = lean_string_append(v___x_837_, v___x_838_);
v___x_840_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_841_ = lean_string_append(v_msg_839_, v___x_840_);
v_msg_842_ = lean_string_append(v___x_841_, v___x_831_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_842_, v_a_825_, v_a_826_, v_a_827_, v_a_828_);
}
else
{
lean_object* v___x_845_; uint8_t v_tag_846_; 
lean_dec(v_ty_824_);
v___x_845_ = lean_box(0);
v_tag_846_ = 0;
struct lean_results_1 _res = {v___x_845_, v_tag_846_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjType___boxed(lean_object* v_ty_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_){
_start:
{
lean_object* v_res_853_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjType(v_ty_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_);
v_res_853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_853_, 0, _res.v0);
}
lean_dec(v_a_851_);
lean_dec_ref(v_a_850_);
lean_dec(v_a_849_);
lean_dec_ref(v_a_848_);
return v_res_853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkScalarType(lean_object* v_ty_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_){
_start:
{
uint8_t v___x_861_; 
v___x_861_ = l_Lean_IR_IRType_isScalar(v_ty_855_);
if (v___x_861_ == 0)
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v_msg_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v_msg_873_; 
v___x_862_ = ((lean_object*)(l_Lean_IR_Checker_checkScalarType___closed__0));
v___x_863_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_864_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_ty_855_);
v___x_865_ = l_Std_Format_defWidth;
v___x_866_ = lean_unsigned_to_nat(0u);
v___x_867_ = l_Std_Format_pretty(v___x_864_, v___x_865_, v___x_866_, v___x_866_);
v___x_868_ = lean_string_append(v___x_863_, v___x_867_);
lean_dec_ref(v___x_867_);
v___x_869_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_870_ = lean_string_append(v___x_868_, v___x_869_);
v___x_871_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_872_ = lean_string_append(v_msg_870_, v___x_871_);
v_msg_873_ = lean_string_append(v___x_872_, v___x_862_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_873_, v_a_856_, v_a_857_, v_a_858_, v_a_859_);
}
else
{
lean_object* v___x_876_; uint8_t v_tag_877_; 
lean_dec(v_ty_855_);
v___x_876_ = lean_box(0);
v_tag_877_ = 0;
struct lean_results_1 _res = {v___x_876_, v_tag_877_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarType___boxed(lean_object* v_ty_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_){
_start:
{
lean_object* v_res_884_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkScalarType(v_ty_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_);
v_res_884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_884_, 0, _res.v0);
}
lean_dec(v_a_882_);
lean_dec_ref(v_a_881_);
lean_dec(v_a_880_);
lean_dec_ref(v_a_879_);
return v_res_884_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_getType(lean_object* v_x_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_){
_start:
{
lean_object* v_localCtx_891_; lean_object* v___x_892_; 
v_localCtx_891_ = lean_ctor_get(v_a_886_, 0);
v___x_892_ = l_Lean_IR_LocalContext_getType(v_localCtx_891_, v_x_885_);
if (!lean_is_scalar(v___x_892_))
{
lean_object* v_val_902_; uint8_t v_tag_903_; 
v_val_902_ = lean_ctor_get(v___x_892_, 0);
lean_inc(v_val_902_);
lean_dec_ref_known(v___x_892_, 1);
v_tag_903_ = 0;
struct lean_results_1 _res = {v_val_902_, v_tag_903_};
return _res;
}
else
{
lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; 
v___x_893_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__0));
v___x_894_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__1));
v___x_895_ = l_Nat_reprFast(v_x_885_);
v___x_896_ = lean_string_append(v___x_894_, v___x_895_);
lean_dec_ref(v___x_895_);
v___x_897_ = lean_string_append(v___x_893_, v___x_896_);
lean_dec_ref(v___x_896_);
v___x_898_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v___x_899_ = lean_string_append(v___x_897_, v___x_898_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_899_, v_a_886_, v_a_887_, v_a_888_, v_a_889_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getType___boxed(lean_object* v_x_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_){
_start:
{
lean_object* v_res_910_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_getType(v_x_904_, v_a_905_, v_a_906_, v_a_907_, v_a_908_);
v_res_910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_910_, 0, _res.v0);
}
lean_dec(v_a_908_);
lean_dec_ref(v_a_907_);
lean_dec(v_a_906_);
lean_dec_ref(v_a_905_);
lean_dec(v_x_904_);
return v_res_910_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkVarType(lean_object* v_x_911_, lean_object* v_p_912_, lean_object* v_suffix_x3f_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_){
_start:
{
lean_object* v___y_919_; uint8_t v___y_920_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_getType(v_x_911_, v_a_914_, v_a_915_, v_a_916_, v_a_917_);
v___y_919_ = _res.v0;
v___y_920_ = _res.v1;
}
if (v___y_920_ == 0)
{
lean_object* v___x_921_; uint8_t v___x_922_; 
lean_inc(v___y_919_);
v___x_921_ = lean_apply_1(v_p_912_, v___y_919_);
v___x_922_ = lean_unbox(v___x_921_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v_msg_930_; 
v___x_923_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_924_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v___y_919_);
v___x_925_ = l_Std_Format_defWidth;
v___x_926_ = lean_unsigned_to_nat(0u);
v___x_927_ = l_Std_Format_pretty(v___x_924_, v___x_925_, v___x_926_, v___x_926_);
v___x_928_ = lean_string_append(v___x_923_, v___x_927_);
lean_dec_ref(v___x_927_);
v___x_929_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_930_ = lean_string_append(v___x_928_, v___x_929_);
if (lean_obj_tag(v_suffix_x3f_913_) == 1)
{
lean_object* v_val_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v_msg_934_; 
v_val_931_ = lean_ctor_get(v_suffix_x3f_913_, 0);
v___x_932_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_933_ = lean_string_append(v_msg_930_, v___x_932_);
v_msg_934_ = lean_string_append(v___x_933_, v_val_931_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_934_, v_a_914_, v_a_915_, v_a_916_, v_a_917_);
}
else
{
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_930_, v_a_914_, v_a_915_, v_a_916_, v_a_917_);
}
}
else
{
lean_object* v___x_939_; uint8_t v_tag_940_; 
lean_dec(v___y_919_);
v___x_939_ = lean_box(0);
v_tag_940_ = 0;
struct lean_results_1 _res = {v___x_939_, v_tag_940_};
return _res;
}
}
else
{
uint8_t v_tag_941_; 
lean_dec_ref(v_p_912_);
v_tag_941_ = 1;
struct lean_results_1 _res = {v___y_919_, v_tag_941_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVarType___boxed(lean_object* v_x_942_, lean_object* v_p_943_, lean_object* v_suffix_x3f_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_){
_start:
{
lean_object* v_res_950_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVarType(v_x_942_, v_p_943_, v_suffix_x3f_944_, v_a_945_, v_a_946_, v_a_947_, v_a_948_);
v_res_950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_950_, 0, _res.v0);
}
lean_dec(v_a_948_);
lean_dec_ref(v_a_947_);
lean_dec(v_a_946_);
lean_dec_ref(v_a_945_);
lean_dec(v_suffix_x3f_944_);
lean_dec(v_x_942_);
return v_res_950_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkObjVar(lean_object* v_x_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_){
_start:
{
lean_object* v___x_957_; lean_object* v___y_958_; uint8_t v___y_959_; 
v___x_957_ = ((lean_object*)(l_Lean_IR_Checker_checkObjType___closed__0));
{
struct lean_results_1 _res = l_Lean_IR_Checker_getType(v_x_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_);
v___y_958_ = _res.v0;
v___y_959_ = _res.v1;
}
if (v___y_959_ == 0)
{
uint8_t v___x_960_; 
v___x_960_ = l_Lean_IR_IRType_isObj(v___y_958_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v_msg_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v_msg_971_; 
v___x_961_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_962_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v___y_958_);
v___x_963_ = l_Std_Format_defWidth;
v___x_964_ = lean_unsigned_to_nat(0u);
v___x_965_ = l_Std_Format_pretty(v___x_962_, v___x_963_, v___x_964_, v___x_964_);
v___x_966_ = lean_string_append(v___x_961_, v___x_965_);
lean_dec_ref(v___x_965_);
v___x_967_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_968_ = lean_string_append(v___x_966_, v___x_967_);
v___x_969_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_970_ = lean_string_append(v_msg_968_, v___x_969_);
v_msg_971_ = lean_string_append(v___x_970_, v___x_957_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_971_, v_a_952_, v_a_953_, v_a_954_, v_a_955_);
}
else
{
lean_object* v___x_974_; uint8_t v_tag_975_; 
lean_dec(v___y_958_);
v___x_974_ = lean_box(0);
v_tag_975_ = 0;
struct lean_results_1 _res = {v___x_974_, v_tag_975_};
return _res;
}
}
else
{
uint8_t v_tag_976_; 
v_tag_976_ = 1;
struct lean_results_1 _res = {v___y_958_, v_tag_976_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjVar___boxed(lean_object* v_x_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_){
_start:
{
lean_object* v_res_983_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjVar(v_x_977_, v_a_978_, v_a_979_, v_a_980_, v_a_981_);
v_res_983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_983_, 0, _res.v0);
}
lean_dec(v_a_981_);
lean_dec_ref(v_a_980_);
lean_dec(v_a_979_);
lean_dec_ref(v_a_978_);
lean_dec(v_x_977_);
return v_res_983_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkScalarVar(lean_object* v_x_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_){
_start:
{
lean_object* v___x_990_; lean_object* v___y_991_; uint8_t v___y_992_; 
v___x_990_ = ((lean_object*)(l_Lean_IR_Checker_checkScalarType___closed__0));
{
struct lean_results_1 _res = l_Lean_IR_Checker_getType(v_x_984_, v_a_985_, v_a_986_, v_a_987_, v_a_988_);
v___y_991_ = _res.v0;
v___y_992_ = _res.v1;
}
if (v___y_992_ == 0)
{
uint8_t v___x_993_; 
v___x_993_ = l_Lean_IR_IRType_isScalar(v___y_991_);
if (v___x_993_ == 0)
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v_msg_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v_msg_1004_; 
v___x_994_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_995_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v___y_991_);
v___x_996_ = l_Std_Format_defWidth;
v___x_997_ = lean_unsigned_to_nat(0u);
v___x_998_ = l_Std_Format_pretty(v___x_995_, v___x_996_, v___x_997_, v___x_997_);
v___x_999_ = lean_string_append(v___x_994_, v___x_998_);
lean_dec_ref(v___x_998_);
v___x_1000_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_1001_ = lean_string_append(v___x_999_, v___x_1000_);
v___x_1002_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_1003_ = lean_string_append(v_msg_1001_, v___x_1002_);
v_msg_1004_ = lean_string_append(v___x_1003_, v___x_990_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_1004_, v_a_985_, v_a_986_, v_a_987_, v_a_988_);
}
else
{
lean_object* v___x_1007_; uint8_t v_tag_1008_; 
lean_dec(v___y_991_);
v___x_1007_ = lean_box(0);
v_tag_1008_ = 0;
struct lean_results_1 _res = {v___x_1007_, v_tag_1008_};
return _res;
}
}
else
{
uint8_t v_tag_1009_; 
v_tag_1009_ = 1;
struct lean_results_1 _res = {v___y_991_, v_tag_1009_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarVar___boxed(lean_object* v_x_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_){
_start:
{
lean_object* v_res_1016_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkScalarVar(v_x_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
v_res_1016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1016_, 0, _res.v0);
}
lean_dec(v_a_1014_);
lean_dec_ref(v_a_1013_);
lean_dec(v_a_1012_);
lean_dec_ref(v_a_1011_);
lean_dec(v_x_1010_);
return v_res_1016_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkFullApp(lean_object* v_c_1021_, lean_object* v_ys_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_){
_start:
{
lean_object* v___y_1028_; uint8_t v___y_1029_; 
lean_inc(v_c_1021_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_getDecl(v_c_1021_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_);
v___y_1028_ = _res.v0;
v___y_1029_ = _res.v1;
}
if (v___y_1029_ == 0)
{
lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; uint8_t v___x_1033_; 
v___x_1030_ = lean_array_get_size(v_ys_1022_);
v___x_1031_ = l_Lean_IR_Decl_params(v___y_1028_);
lean_dec(v___y_1028_);
v___x_1032_ = lean_array_get_size(v___x_1031_);
lean_dec_ref(v___x_1031_);
v___x_1033_ = lean_nat_dec_eq(v___x_1030_, v___x_1032_);
if (v___x_1033_ == 0)
{
lean_object* v___x_1034_; uint8_t v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1034_ = ((lean_object*)(l_Lean_IR_Checker_checkFullApp___closed__0));
v___x_1035_ = 1;
v___x_1036_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_1021_, v___x_1035_);
v___x_1037_ = lean_string_append(v___x_1034_, v___x_1036_);
lean_dec_ref(v___x_1036_);
v___x_1038_ = ((lean_object*)(l_Lean_IR_Checker_checkFullApp___closed__1));
v___x_1039_ = lean_string_append(v___x_1037_, v___x_1038_);
v___x_1040_ = l_Nat_reprFast(v___x_1030_);
v___x_1041_ = lean_string_append(v___x_1039_, v___x_1040_);
lean_dec_ref(v___x_1040_);
v___x_1042_ = ((lean_object*)(l_Lean_IR_Checker_checkFullApp___closed__2));
v___x_1043_ = lean_string_append(v___x_1041_, v___x_1042_);
v___x_1044_ = l_Nat_reprFast(v___x_1032_);
v___x_1045_ = lean_string_append(v___x_1043_, v___x_1044_);
lean_dec_ref(v___x_1044_);
v___x_1046_ = ((lean_object*)(l_Lean_IR_Checker_checkFullApp___closed__3));
v___x_1047_ = lean_string_append(v___x_1045_, v___x_1046_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1047_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_);
}
else
{
lean_dec(v_c_1021_);
return l_Lean_IR_Checker_checkArgs(v_ys_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_);
}
}
else
{
uint8_t v_tag_1052_; 
lean_dec(v_c_1021_);
v_tag_1052_ = 1;
struct lean_results_1 _res = {v___y_1028_, v_tag_1052_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFullApp___boxed(lean_object* v_c_1053_, lean_object* v_ys_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v_res_1060_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkFullApp(v_c_1053_, v_ys_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_);
v_res_1060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1060_, 0, _res.v0);
}
lean_dec(v_a_1058_);
lean_dec_ref(v_a_1057_);
lean_dec(v_a_1056_);
lean_dec_ref(v_a_1055_);
lean_dec_ref(v_ys_1054_);
return v_res_1060_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkPartialApp(lean_object* v_c_1064_, lean_object* v_ys_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_){
_start:
{
lean_object* v___y_1071_; uint8_t v___y_1072_; 
lean_inc(v_c_1064_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_getDecl(v_c_1064_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
v___y_1071_ = _res.v0;
v___y_1072_ = _res.v1;
}
if (v___y_1072_ == 0)
{
lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; uint8_t v___x_1076_; 
v___x_1073_ = lean_array_get_size(v_ys_1065_);
v___x_1074_ = l_Lean_IR_Decl_params(v___y_1071_);
lean_dec(v___y_1071_);
v___x_1075_ = lean_array_get_size(v___x_1074_);
lean_dec_ref(v___x_1074_);
v___x_1076_ = lean_nat_dec_lt(v___x_1073_, v___x_1075_);
if (v___x_1076_ == 0)
{
lean_object* v___x_1077_; uint8_t v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1077_ = ((lean_object*)(l_Lean_IR_Checker_checkPartialApp___closed__0));
v___x_1078_ = 1;
v___x_1079_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_1064_, v___x_1078_);
v___x_1080_ = lean_string_append(v___x_1077_, v___x_1079_);
lean_dec_ref(v___x_1079_);
v___x_1081_ = ((lean_object*)(l_Lean_IR_Checker_checkPartialApp___closed__1));
v___x_1082_ = lean_string_append(v___x_1080_, v___x_1081_);
v___x_1083_ = l_Nat_reprFast(v___x_1073_);
v___x_1084_ = lean_string_append(v___x_1082_, v___x_1083_);
lean_dec_ref(v___x_1083_);
v___x_1085_ = ((lean_object*)(l_Lean_IR_Checker_checkPartialApp___closed__2));
v___x_1086_ = lean_string_append(v___x_1084_, v___x_1085_);
v___x_1087_ = l_Nat_reprFast(v___x_1075_);
v___x_1088_ = lean_string_append(v___x_1086_, v___x_1087_);
lean_dec_ref(v___x_1087_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1088_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
}
else
{
lean_dec(v_c_1064_);
return l_Lean_IR_Checker_checkArgs(v_ys_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_);
}
}
else
{
uint8_t v_tag_1093_; 
lean_dec(v_c_1064_);
v_tag_1093_ = 1;
struct lean_results_1 _res = {v___y_1071_, v_tag_1093_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkPartialApp___boxed(lean_object* v_c_1094_, lean_object* v_ys_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_){
_start:
{
lean_object* v_res_1101_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkPartialApp(v_c_1094_, v_ys_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_);
v_res_1101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1101_, 0, _res.v0);
}
lean_dec(v_a_1099_);
lean_dec_ref(v_a_1098_);
lean_dec(v_a_1097_);
lean_dec_ref(v_a_1096_);
lean_dec_ref(v_ys_1095_);
return v_res_1101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkExpr(lean_object* v_ty_1109_, lean_object* v_e_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_){
_start:
{
switch(lean_ptr_tag(v_e_1110_))
{
case 0:
{
lean_object* v_i_1116_; lean_object* v_ys_1117_; lean_object* v___y_1119_; lean_object* v___y_1120_; lean_object* v___y_1121_; lean_object* v___y_1122_; lean_object* v_name_1130_; lean_object* v_cidx_1131_; lean_object* v_size_1132_; lean_object* v_usize_1133_; lean_object* v_ssize_1134_; lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v___y_1138_; lean_object* v___y_1139_; lean_object* v___y_1153_; lean_object* v___y_1154_; lean_object* v___y_1155_; lean_object* v___y_1156_; lean_object* v___x_1166_; uint8_t v___x_1167_; 
v_i_1116_ = lean_ctor_get(v_e_1110_, 0);
lean_inc_ref(v_i_1116_);
v_ys_1117_ = lean_ctor_get(v_e_1110_, 1);
lean_inc_ref(v_ys_1117_);
lean_dec_ref_known(v_e_1110_, 2);
v_name_1130_ = lean_ctor_get(v_i_1116_, 0);
v_cidx_1131_ = lean_ctor_get(v_i_1116_, 1);
v_size_1132_ = lean_ctor_get(v_i_1116_, 2);
v_usize_1133_ = lean_ctor_get(v_i_1116_, 3);
v_ssize_1134_ = lean_ctor_get(v_i_1116_, 4);
v___x_1166_ = l_Lean_maxCtorTag;
v___x_1167_ = lean_nat_dec_lt(v___x_1166_, v_cidx_1131_);
if (v___x_1167_ == 0)
{
v___y_1153_ = v_a_1111_;
v___y_1154_ = v_a_1112_;
v___y_1155_ = v_a_1113_;
v___y_1156_ = v_a_1114_;
goto v___jp_1152_;
}
else
{
uint8_t v___x_1168_; 
v___x_1168_ = l_Lean_IR_CtorInfo_isRef(v_i_1116_);
if (v___x_1168_ == 0)
{
v___y_1153_ = v_a_1111_;
v___y_1154_ = v_a_1112_;
v___y_1155_ = v_a_1113_;
v___y_1156_ = v_a_1114_;
goto v___jp_1152_;
}
else
{
lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
lean_inc(v_name_1130_);
lean_dec_ref(v_ys_1117_);
lean_dec_ref(v_i_1116_);
lean_dec(v_ty_1109_);
v___x_1169_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__3));
v___x_1170_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1130_, v___x_1168_);
v___x_1171_ = lean_string_append(v___x_1169_, v___x_1170_);
lean_dec_ref(v___x_1170_);
v___x_1172_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__4));
v___x_1173_ = lean_string_append(v___x_1171_, v___x_1172_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1173_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
}
v___jp_1118_:
{
uint8_t v___x_1123_; 
v___x_1123_ = l_Lean_IR_CtorInfo_isRef(v_i_1116_);
lean_dec_ref(v_i_1116_);
if (v___x_1123_ == 0)
{
lean_object* v___x_1124_; uint8_t v_tag_1125_; 
lean_dec_ref(v_ys_1117_);
lean_dec(v_ty_1109_);
v___x_1124_ = lean_box(0);
v_tag_1125_ = 0;
struct lean_results_1 _res = {v___x_1124_, v_tag_1125_};
return _res;
}
else
{
lean_object* v___y_1126_; uint8_t v___y_1127_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjType(v_ty_1109_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_);
v___y_1126_ = _res.v0;
v___y_1127_ = _res.v1;
}
if (v___y_1127_ == 0)
{
lean_object* v___y_1128_; uint8_t v___y_1129_; 
lean_dec(v___y_1126_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkArgs(v_ys_1117_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_);
v___y_1128_ = _res.v0;
v___y_1129_ = _res.v1;
}
lean_dec_ref(v_ys_1117_);
struct lean_results_1 _res = {v___y_1128_, v___y_1129_};
return _res;
}
else
{
lean_dec_ref(v_ys_1117_);
struct lean_results_1 _res = {v___y_1126_, v___y_1127_};
return _res;
}
}
}
v___jp_1135_:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; uint8_t v___x_1144_; 
v___x_1140_ = l_Lean_maxCtorScalarsSize;
v___x_1141_ = l_Lean_usizeSize;
v___x_1142_ = lean_nat_mul(v_usize_1133_, v___x_1141_);
v___x_1143_ = lean_nat_add(v_ssize_1134_, v___x_1142_);
lean_dec(v___x_1142_);
v___x_1144_ = lean_nat_dec_lt(v___x_1140_, v___x_1143_);
lean_dec(v___x_1143_);
if (v___x_1144_ == 0)
{
v___y_1119_ = v___y_1136_;
v___y_1120_ = v___y_1137_;
v___y_1121_ = v___y_1138_;
v___y_1122_ = v___y_1139_;
goto v___jp_1118_;
}
else
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
lean_inc(v_name_1130_);
lean_dec_ref(v_ys_1117_);
lean_dec_ref(v_i_1116_);
lean_dec(v_ty_1109_);
v___x_1145_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__0));
v___x_1146_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1130_, v___x_1144_);
v___x_1147_ = lean_string_append(v___x_1145_, v___x_1146_);
lean_dec_ref(v___x_1146_);
v___x_1148_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__1));
v___x_1149_ = lean_string_append(v___x_1147_, v___x_1148_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1149_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
}
}
v___jp_1152_:
{
lean_object* v___x_1157_; uint8_t v___x_1158_; 
v___x_1157_ = l_Lean_maxCtorNumObjs;
v___x_1158_ = lean_nat_dec_lt(v___x_1157_, v_size_1132_);
if (v___x_1158_ == 0)
{
v___y_1136_ = v___y_1153_;
v___y_1137_ = v___y_1154_;
v___y_1138_ = v___y_1155_;
v___y_1139_ = v___y_1156_;
goto v___jp_1135_;
}
else
{
lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
lean_inc(v_name_1130_);
lean_dec_ref(v_ys_1117_);
lean_dec_ref(v_i_1116_);
lean_dec(v_ty_1109_);
v___x_1159_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__0));
v___x_1160_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1130_, v___x_1158_);
v___x_1161_ = lean_string_append(v___x_1159_, v___x_1160_);
lean_dec_ref(v___x_1160_);
v___x_1162_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__2));
v___x_1163_ = lean_string_append(v___x_1161_, v___x_1162_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1163_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_);
}
}
}
case 1:
{
lean_object* v_x_1176_; lean_object* v___y_1177_; uint8_t v___y_1178_; 
v_x_1176_ = lean_ctor_get(v_e_1110_, 1);
lean_inc(v_x_1176_);
lean_dec_ref_known(v_e_1110_, 2);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjVar(v_x_1176_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1177_ = _res.v0;
v___y_1178_ = _res.v1;
}
lean_dec(v_x_1176_);
if (v___y_1178_ == 0)
{
lean_dec(v___y_1177_);
return l_Lean_IR_Checker_checkObjType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_dec(v_ty_1109_);
struct lean_results_1 _res = {v___y_1177_, v___y_1178_};
return _res;
}
}
case 2:
{
lean_object* v_x_1181_; lean_object* v_ys_1182_; lean_object* v___y_1183_; uint8_t v___y_1184_; 
v_x_1181_ = lean_ctor_get(v_e_1110_, 0);
lean_inc(v_x_1181_);
v_ys_1182_ = lean_ctor_get(v_e_1110_, 2);
lean_inc_ref(v_ys_1182_);
lean_dec_ref_known(v_e_1110_, 3);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjVar(v_x_1181_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1183_ = _res.v0;
v___y_1184_ = _res.v1;
}
lean_dec(v_x_1181_);
if (v___y_1184_ == 0)
{
lean_object* v___y_1185_; uint8_t v___y_1186_; 
lean_dec(v___y_1183_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkArgs(v_ys_1182_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
lean_dec_ref(v_ys_1182_);
if (v___y_1186_ == 0)
{
lean_dec(v___y_1185_);
return l_Lean_IR_Checker_checkObjType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_dec(v_ty_1109_);
struct lean_results_1 _res = {v___y_1185_, v___y_1186_};
return _res;
}
}
else
{
lean_dec_ref(v_ys_1182_);
lean_dec(v_ty_1109_);
struct lean_results_1 _res = {v___y_1183_, v___y_1184_};
return _res;
}
}
case 3:
{
lean_object* v_i_1189_; lean_object* v_x_1190_; lean_object* v___y_1191_; uint8_t v___y_1192_; 
v_i_1189_ = lean_ctor_get(v_e_1110_, 0);
lean_inc(v_i_1189_);
v_x_1190_ = lean_ctor_get(v_e_1110_, 1);
lean_inc(v_x_1190_);
lean_dec_ref_known(v_e_1110_, 2);
{
struct lean_results_1 _res = l_Lean_IR_Checker_getType(v_x_1190_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1191_ = _res.v0;
v___y_1192_ = _res.v1;
}
lean_dec(v_x_1190_);
if (v___y_1192_ == 0)
{
switch(lean_obj_tag(v___y_1191_))
{
case 7:
{
lean_dec(v_i_1189_);
return l_Lean_IR_Checker_checkObjType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
case 8:
{
lean_dec(v_i_1189_);
return l_Lean_IR_Checker_checkObjType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
case 10:
{
lean_object* v_types_1197_; lean_object* v___x_1198_; uint8_t v___x_1199_; 
v_types_1197_ = lean_ctor_get(v___y_1191_, 1);
lean_inc_ref(v_types_1197_);
lean_dec_ref_known(v___y_1191_, 2);
v___x_1198_ = lean_array_get_size(v_types_1197_);
v___x_1199_ = lean_nat_dec_lt(v_i_1189_, v___x_1198_);
if (v___x_1199_ == 0)
{
lean_object* v___x_1200_; 
lean_dec_ref(v_types_1197_);
lean_dec(v_i_1189_);
lean_dec(v_ty_1109_);
v___x_1200_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__5));
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1200_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_object* v___x_1203_; uint8_t v___x_1204_; 
v___x_1203_ = lean_array_fget(v_types_1197_, v_i_1189_);
lean_dec(v_i_1189_);
lean_dec_ref(v_types_1197_);
v___x_1204_ = l_Lean_IR_instBEqIRType_beq(v___x_1203_, v_ty_1109_);
lean_dec(v_ty_1109_);
lean_dec(v___x_1203_);
if (v___x_1204_ == 0)
{
lean_object* v___x_1205_; 
v___x_1205_ = ((lean_object*)(l_Lean_IR_Checker_checkEqTypes___closed__0));
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1205_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_object* v___x_1208_; uint8_t v_tag_1209_; 
v___x_1208_ = lean_box(0);
v_tag_1209_ = 0;
struct lean_results_1 _res = {v___x_1208_, v_tag_1209_};
return _res;
}
}
}
case 11:
{
lean_object* v_types_1210_; lean_object* v___x_1211_; uint8_t v___x_1212_; 
v_types_1210_ = lean_ctor_get(v___y_1191_, 1);
lean_inc_ref(v_types_1210_);
lean_dec_ref_known(v___y_1191_, 2);
v___x_1211_ = lean_array_get_size(v_types_1210_);
v___x_1212_ = lean_nat_dec_lt(v_i_1189_, v___x_1211_);
if (v___x_1212_ == 0)
{
lean_object* v___x_1213_; 
lean_dec_ref(v_types_1210_);
lean_dec(v_i_1189_);
lean_dec(v_ty_1109_);
v___x_1213_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__5));
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1213_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_object* v___x_1216_; uint8_t v___x_1217_; 
v___x_1216_ = lean_array_fget(v_types_1210_, v_i_1189_);
lean_dec(v_i_1189_);
lean_dec_ref(v_types_1210_);
v___x_1217_ = l_Lean_IR_instBEqIRType_beq(v___x_1216_, v_ty_1109_);
lean_dec(v_ty_1109_);
lean_dec(v___x_1216_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; 
v___x_1218_ = ((lean_object*)(l_Lean_IR_Checker_checkEqTypes___closed__0));
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1218_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_object* v___x_1221_; uint8_t v_tag_1222_; 
v___x_1221_ = lean_box(0);
v_tag_1222_ = 0;
struct lean_results_1 _res = {v___x_1221_, v_tag_1222_};
return _res;
}
}
}
case 12:
{
lean_object* v___x_1223_; uint8_t v_tag_1224_; 
lean_dec(v_i_1189_);
lean_dec(v_ty_1109_);
v___x_1223_ = lean_box(0);
v_tag_1224_ = 0;
struct lean_results_1 _res = {v___x_1223_, v_tag_1224_};
return _res;
}
default: 
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
lean_dec(v_i_1189_);
lean_dec(v_ty_1109_);
v___x_1225_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__6));
v___x_1226_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v___y_1191_);
v___x_1227_ = l_Std_Format_defWidth;
v___x_1228_ = lean_unsigned_to_nat(0u);
v___x_1229_ = l_Std_Format_pretty(v___x_1226_, v___x_1227_, v___x_1228_, v___x_1228_);
v___x_1230_ = lean_string_append(v___x_1225_, v___x_1229_);
lean_dec_ref(v___x_1229_);
v___x_1231_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v___x_1232_ = lean_string_append(v___x_1230_, v___x_1231_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1232_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
}
}
else
{
uint8_t v_tag_1235_; 
lean_dec(v_i_1189_);
lean_dec(v_ty_1109_);
v_tag_1235_ = 1;
struct lean_results_1 _res = {v___y_1191_, v_tag_1235_};
return _res;
}
}
case 4:
{
lean_object* v_x_1236_; lean_object* v___y_1237_; uint8_t v___y_1238_; 
v_x_1236_ = lean_ctor_get(v_e_1110_, 1);
lean_inc(v_x_1236_);
lean_dec_ref_known(v_e_1110_, 2);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjVar(v_x_1236_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1237_ = _res.v0;
v___y_1238_ = _res.v1;
}
lean_dec(v_x_1236_);
if (v___y_1238_ == 0)
{
lean_object* v___x_1239_; uint8_t v___x_1240_; 
lean_dec(v___y_1237_);
v___x_1239_ = lean_box(5);
v___x_1240_ = l_Lean_IR_instBEqIRType_beq(v_ty_1109_, v___x_1239_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v_msg_1248_; 
v___x_1241_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_1242_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_ty_1109_);
v___x_1243_ = l_Std_Format_defWidth;
v___x_1244_ = lean_unsigned_to_nat(0u);
v___x_1245_ = l_Std_Format_pretty(v___x_1242_, v___x_1243_, v___x_1244_, v___x_1244_);
v___x_1246_ = lean_string_append(v___x_1241_, v___x_1245_);
lean_dec_ref(v___x_1245_);
v___x_1247_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_1248_ = lean_string_append(v___x_1246_, v___x_1247_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_1248_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_object* v___x_1251_; uint8_t v_tag_1252_; 
lean_dec(v_ty_1109_);
v___x_1251_ = lean_box(0);
v_tag_1252_ = 0;
struct lean_results_1 _res = {v___x_1251_, v_tag_1252_};
return _res;
}
}
else
{
lean_dec(v_ty_1109_);
struct lean_results_1 _res = {v___y_1237_, v___y_1238_};
return _res;
}
}
case 5:
{
lean_object* v_x_1253_; lean_object* v___y_1254_; uint8_t v___y_1255_; 
v_x_1253_ = lean_ctor_get(v_e_1110_, 2);
lean_inc(v_x_1253_);
lean_dec_ref_known(v_e_1110_, 3);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjVar(v_x_1253_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
lean_dec(v_x_1253_);
if (v___y_1255_ == 0)
{
lean_dec(v___y_1254_);
return l_Lean_IR_Checker_checkScalarType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_dec(v_ty_1109_);
struct lean_results_1 _res = {v___y_1254_, v___y_1255_};
return _res;
}
}
case 6:
{
lean_object* v_c_1258_; lean_object* v_ys_1259_; lean_object* v___y_1260_; uint8_t v___y_1261_; 
lean_dec(v_ty_1109_);
v_c_1258_ = lean_ctor_get(v_e_1110_, 0);
lean_inc(v_c_1258_);
v_ys_1259_ = lean_ctor_get(v_e_1110_, 1);
lean_inc_ref(v_ys_1259_);
lean_dec_ref_known(v_e_1110_, 3);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkFullApp(v_c_1258_, v_ys_1259_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1260_ = _res.v0;
v___y_1261_ = _res.v1;
}
lean_dec_ref(v_ys_1259_);
struct lean_results_1 _res = {v___y_1260_, v___y_1261_};
return _res;
}
case 7:
{
lean_object* v_c_1262_; lean_object* v_ys_1263_; lean_object* v___y_1264_; uint8_t v___y_1265_; 
v_c_1262_ = lean_ctor_get(v_e_1110_, 0);
lean_inc(v_c_1262_);
v_ys_1263_ = lean_ctor_get(v_e_1110_, 1);
lean_inc_ref(v_ys_1263_);
lean_dec_ref_known(v_e_1110_, 3);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkPartialApp(v_c_1262_, v_ys_1263_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1264_ = _res.v0;
v___y_1265_ = _res.v1;
}
lean_dec_ref(v_ys_1263_);
if (v___y_1265_ == 0)
{
lean_dec(v___y_1264_);
return l_Lean_IR_Checker_checkObjType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_dec(v_ty_1109_);
struct lean_results_1 _res = {v___y_1264_, v___y_1265_};
return _res;
}
}
case 8:
{
lean_object* v_x_1268_; lean_object* v_ys_1269_; lean_object* v___y_1270_; uint8_t v___y_1271_; 
v_x_1268_ = lean_ctor_get(v_e_1110_, 0);
lean_inc(v_x_1268_);
v_ys_1269_ = lean_ctor_get(v_e_1110_, 1);
lean_inc_ref(v_ys_1269_);
lean_dec_ref_known(v_e_1110_, 2);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjVar(v_x_1268_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1270_ = _res.v0;
v___y_1271_ = _res.v1;
}
lean_dec(v_x_1268_);
if (v___y_1271_ == 0)
{
lean_object* v___y_1272_; uint8_t v___y_1273_; 
lean_dec(v___y_1270_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkArgs(v_ys_1269_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1272_ = _res.v0;
v___y_1273_ = _res.v1;
}
lean_dec_ref(v_ys_1269_);
if (v___y_1273_ == 0)
{
lean_dec(v___y_1272_);
return l_Lean_IR_Checker_checkObjType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_dec(v_ty_1109_);
struct lean_results_1 _res = {v___y_1272_, v___y_1273_};
return _res;
}
}
else
{
lean_dec_ref(v_ys_1269_);
lean_dec(v_ty_1109_);
struct lean_results_1 _res = {v___y_1270_, v___y_1271_};
return _res;
}
}
case 9:
{
lean_object* v_ty_1276_; lean_object* v_x_1277_; lean_object* v___y_1278_; uint8_t v___y_1279_; 
v_ty_1276_ = lean_ctor_get(v_e_1110_, 0);
lean_inc(v_ty_1276_);
v_x_1277_ = lean_ctor_get(v_e_1110_, 1);
lean_inc(v_x_1277_);
lean_dec_ref_known(v_e_1110_, 2);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1278_ = _res.v0;
v___y_1279_ = _res.v1;
}
if (v___y_1279_ == 0)
{
lean_object* v___y_1280_; uint8_t v___y_1281_; 
lean_dec(v___y_1278_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkScalarVar(v_x_1277_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1280_ = _res.v0;
v___y_1281_ = _res.v1;
}
if (v___y_1281_ == 0)
{
lean_object* v___y_1282_; uint8_t v___y_1283_; 
lean_dec(v___y_1280_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_getType(v_x_1277_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
lean_dec(v_x_1277_);
if (v___y_1283_ == 0)
{
uint8_t v___x_1284_; 
v___x_1284_ = l_Lean_IR_instBEqIRType_beq(v___y_1282_, v_ty_1276_);
lean_dec(v_ty_1276_);
if (v___x_1284_ == 0)
{
lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v_msg_1292_; 
v___x_1285_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_1286_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v___y_1282_);
v___x_1287_ = l_Std_Format_defWidth;
v___x_1288_ = lean_unsigned_to_nat(0u);
v___x_1289_ = l_Std_Format_pretty(v___x_1286_, v___x_1287_, v___x_1288_, v___x_1288_);
v___x_1290_ = lean_string_append(v___x_1285_, v___x_1289_);
lean_dec_ref(v___x_1289_);
v___x_1291_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_1292_ = lean_string_append(v___x_1290_, v___x_1291_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_1292_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_object* v___x_1295_; uint8_t v_tag_1296_; 
lean_dec(v___y_1282_);
v___x_1295_ = lean_box(0);
v_tag_1296_ = 0;
struct lean_results_1 _res = {v___x_1295_, v_tag_1296_};
return _res;
}
}
else
{
uint8_t v_tag_1297_; 
lean_dec(v_ty_1276_);
v_tag_1297_ = 1;
struct lean_results_1 _res = {v___y_1282_, v_tag_1297_};
return _res;
}
}
else
{
lean_dec(v_x_1277_);
lean_dec(v_ty_1276_);
struct lean_results_1 _res = {v___y_1280_, v___y_1281_};
return _res;
}
}
else
{
lean_dec(v_x_1277_);
lean_dec(v_ty_1276_);
struct lean_results_1 _res = {v___y_1278_, v___y_1279_};
return _res;
}
}
case 10:
{
lean_object* v_x_1298_; lean_object* v___y_1299_; uint8_t v___y_1300_; 
v_x_1298_ = lean_ctor_get(v_e_1110_, 0);
lean_inc(v_x_1298_);
lean_dec_ref_known(v_e_1110_, 1);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkScalarType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
if (v___y_1300_ == 0)
{
lean_object* v___y_1301_; uint8_t v___y_1302_; 
lean_dec(v___y_1299_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjVar(v_x_1298_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1301_ = _res.v0;
v___y_1302_ = _res.v1;
}
lean_dec(v_x_1298_);
struct lean_results_1 _res = {v___y_1301_, v___y_1302_};
return _res;
}
else
{
lean_dec(v_x_1298_);
struct lean_results_1 _res = {v___y_1299_, v___y_1300_};
return _res;
}
}
case 11:
{
lean_object* v_v_1303_; 
v_v_1303_ = lean_ctor_get(v_e_1110_, 0);
lean_inc_ref(v_v_1303_);
lean_dec_ref_known(v_e_1110_, 1);
switch(lean_ptr_tag(v_v_1303_))
{
case 1:
{
lean_dec_ref_known(v_v_1303_, 1);
return l_Lean_IR_Checker_checkObjType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
case 2:
{
lean_dec_ref_known(v_v_1303_, 1);
return l_Lean_IR_Checker_checkObjType(v_ty_1109_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
default: 
{
lean_object* v___x_1308_; uint8_t v_tag_1309_; 
lean_dec_ref(v_v_1303_);
lean_dec(v_ty_1109_);
v___x_1308_ = lean_box(0);
v_tag_1309_ = 0;
struct lean_results_1 _res = {v___x_1308_, v_tag_1309_};
return _res;
}
}
}
case 12:
{
lean_object* v_x_1310_; lean_object* v___y_1311_; uint8_t v___y_1312_; 
v_x_1310_ = lean_ctor_get(v_e_1110_, 0);
lean_inc(v_x_1310_);
lean_dec_ref_known(v_e_1110_, 1);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkObjVar(v_x_1310_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1311_ = _res.v0;
v___y_1312_ = _res.v1;
}
lean_dec(v_x_1310_);
if (v___y_1312_ == 0)
{
lean_object* v___x_1313_; uint8_t v___x_1314_; 
lean_dec(v___y_1311_);
v___x_1313_ = lean_box(1);
v___x_1314_ = l_Lean_IR_instBEqIRType_beq(v_ty_1109_, v___x_1313_);
if (v___x_1314_ == 0)
{
lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v_msg_1322_; 
v___x_1315_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_1316_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_ty_1109_);
v___x_1317_ = l_Std_Format_defWidth;
v___x_1318_ = lean_unsigned_to_nat(0u);
v___x_1319_ = l_Std_Format_pretty(v___x_1316_, v___x_1317_, v___x_1318_, v___x_1318_);
v___x_1320_ = lean_string_append(v___x_1315_, v___x_1319_);
lean_dec_ref(v___x_1319_);
v___x_1321_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_1322_ = lean_string_append(v___x_1320_, v___x_1321_);
return l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_1322_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
}
else
{
lean_object* v___x_1325_; uint8_t v_tag_1326_; 
lean_dec(v_ty_1109_);
v___x_1325_ = lean_box(0);
v_tag_1326_ = 0;
struct lean_results_1 _res = {v___x_1325_, v_tag_1326_};
return _res;
}
}
else
{
lean_dec(v_ty_1109_);
struct lean_results_1 _res = {v___y_1311_, v___y_1312_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkExpr___boxed(lean_object* v_ty_1327_, lean_object* v_e_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_){
_start:
{
lean_object* v_res_1334_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkExpr(v_ty_1327_, v_e_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
v_res_1334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1334_, 0, _res.v0);
}
lean_dec(v_a_1332_);
lean_dec_ref(v_a_1331_);
lean_dec(v_a_1330_);
lean_dec_ref(v_a_1329_);
return v_res_1334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_withParams___lam__0(lean_object* v_ctx_1335_, lean_object* v_p_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_){
_start:
{
lean_object* v_x_1342_; lean_object* v___y_1343_; uint8_t v___y_1344_; 
v_x_1342_ = lean_ctor_get(v_p_1336_, 0);
lean_inc(v_x_1342_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_markVar(v_x_1342_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
v___y_1343_ = _res.v0;
v___y_1344_ = _res.v1;
}
if (v___y_1344_ == 0)
{
lean_object* v___x_1345_; uint8_t v_tag_1346_; 
lean_dec(v___y_1343_);
v___x_1345_ = l_Lean_IR_LocalContext_addParam(v_ctx_1335_, v_p_1336_);
v_tag_1346_ = 0;
struct lean_results_1 _res = {v___x_1345_, v_tag_1346_};
return _res;
}
else
{
uint8_t v_tag_1347_; 
lean_dec_ref(v_p_1336_);
lean_dec_ref(v_ctx_1335_);
v_tag_1347_ = 1;
struct lean_results_1 _res = {v___y_1343_, v_tag_1347_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams___lam__0___boxed(lean_object* v_ctx_1348_, lean_object* v_p_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_){
_start:
{
lean_object* v_res_1355_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_withParams___lam__0(v_ctx_1348_, v_p_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_);
v_res_1355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1355_, 0, _res.v0);
}
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
return v_res_1355_;
}
}
static lean_object* _init_l_Lean_IR_Checker_withParams___closed__0(void){
_start:
{
lean_object* v___x_1356_; 
v___x_1356_ = l_instMonadEIO___redArg();
return v___x_1356_;
}
}
static lean_object* _init_l_Lean_IR_Checker_withParams___closed__1(void){
_start:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1357_ = lean_obj_once(&l_Lean_IR_Checker_withParams___closed__0, &l_Lean_IR_Checker_withParams___closed__0_once, _init_l_Lean_IR_Checker_withParams___closed__0);
v___x_1358_ = l_StateRefT_x27_instMonad___redArg(v___x_1357_);
return v___x_1358_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_withParams(lean_object* v_ps_1362_, lean_object* v_k_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_){
_start:
{
lean_object* v___x_1369_; lean_object* v_toApplicative_1370_; lean_object* v_toFunctor_1371_; lean_object* v_toSeq_1372_; lean_object* v_toSeqLeft_1373_; lean_object* v_toSeqRight_1374_; lean_object* v___f_1375_; lean_object* v___f_1376_; lean_object* v___f_1377_; lean_object* v___f_1378_; lean_object* v___x_1379_; lean_object* v___f_1380_; lean_object* v___f_1381_; lean_object* v___f_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v_localCtx_1387_; lean_object* v_currentDecl_1388_; lean_object* v_decls_1389_; lean_object* v_a_1391_; lean_object* v___x_1394_; lean_object* v___x_1395_; uint8_t v___x_1396_; 
v___x_1369_ = lean_obj_once(&l_Lean_IR_Checker_withParams___closed__1, &l_Lean_IR_Checker_withParams___closed__1_once, _init_l_Lean_IR_Checker_withParams___closed__1);
v_toApplicative_1370_ = lean_ctor_get(v___x_1369_, 0);
v_toFunctor_1371_ = lean_ctor_get(v_toApplicative_1370_, 0);
v_toSeq_1372_ = lean_ctor_get(v_toApplicative_1370_, 2);
v_toSeqLeft_1373_ = lean_ctor_get(v_toApplicative_1370_, 3);
v_toSeqRight_1374_ = lean_ctor_get(v_toApplicative_1370_, 4);
v___f_1375_ = ((lean_object*)(l_Lean_IR_Checker_withParams___closed__2));
v___f_1376_ = ((lean_object*)(l_Lean_IR_Checker_withParams___closed__3));
lean_inc_ref_n(v_toFunctor_1371_, 2);
v___f_1377_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1377_, 0, v_toFunctor_1371_);
v___f_1378_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1378_, 0, v_toFunctor_1371_);
v___x_1379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1379_, 0, v___f_1377_);
lean_ctor_set(v___x_1379_, 1, v___f_1378_);
lean_inc(v_toSeqRight_1374_);
v___f_1380_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1380_, 0, v_toSeqRight_1374_);
lean_inc(v_toSeqLeft_1373_);
v___f_1381_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1381_, 0, v_toSeqLeft_1373_);
lean_inc(v_toSeq_1372_);
v___f_1382_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1382_, 0, v_toSeq_1372_);
v___x_1383_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1379_);
lean_ctor_set(v___x_1383_, 1, v___f_1375_);
lean_ctor_set(v___x_1383_, 2, v___f_1382_);
lean_ctor_set(v___x_1383_, 3, v___f_1381_);
lean_ctor_set(v___x_1383_, 4, v___f_1380_);
v___x_1384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1383_);
lean_ctor_set(v___x_1384_, 1, v___f_1376_);
v___x_1385_ = l_StateRefT_x27_instMonad___redArg(v___x_1384_);
v___x_1386_ = l_ReaderT_instMonad___redArg(v___x_1385_);
v_localCtx_1387_ = lean_ctor_get(v_a_1364_, 0);
v_currentDecl_1388_ = lean_ctor_get(v_a_1364_, 1);
v_decls_1389_ = lean_ctor_get(v_a_1364_, 2);
v___x_1394_ = lean_unsigned_to_nat(0u);
v___x_1395_ = lean_array_get_size(v_ps_1362_);
v___x_1396_ = lean_nat_dec_lt(v___x_1394_, v___x_1395_);
if (v___x_1396_ == 0)
{
lean_dec_ref(v___x_1386_);
lean_dec_ref(v_ps_1362_);
lean_inc_ref(v_localCtx_1387_);
v_a_1391_ = v_localCtx_1387_;
goto v___jp_1390_;
}
else
{
lean_object* v___f_1397_; size_t v___x_1398_; size_t v___x_1399_; lean_object* v___x_756__overap_1400_; lean_object* v___x_1401_; 
v___f_1397_ = ((lean_object*)(l_Lean_IR_Checker_withParams___closed__4));
v___x_1398_ = ((size_t)0ULL);
v___x_1399_ = lean_usize_of_nat(v___x_1395_);
lean_inc_ref(v_localCtx_1387_);
v___x_756__overap_1400_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1386_, v___f_1397_, v_ps_1362_, v___x_1398_, v___x_1399_, v_localCtx_1387_);
lean_inc(v_a_1367_);
lean_inc_ref(v_a_1366_);
lean_inc(v_a_1365_);
lean_inc_ref(v_a_1364_);
v___x_1401_ = lean_apply_5(v___x_756__overap_1400_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, lean_box(0));
if (lean_ptr_tag(v___x_1401_) == 0)
{
lean_object* v_a_1402_; 
v_a_1402_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_a_1402_);
lean_dec_ref_known(v___x_1401_, 1);
v_a_1391_ = v_a_1402_;
goto v___jp_1390_;
}
else
{
lean_object* v_a_1403_; uint8_t v_tag_1404_; 
lean_dec_ref(v_k_1363_);
v_a_1403_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_a_1403_);
lean_dec_ref_known(v___x_1401_, 1);
v_tag_1404_ = 1;
struct lean_results_1 _res = {v_a_1403_, v_tag_1404_};
return _res;
}
}
v___jp_1390_:
{
lean_object* v___x_1392_; lean_object* v___x_1393_; 
lean_inc_ref(v_decls_1389_);
lean_inc_ref(v_currentDecl_1388_);
v___x_1392_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1392_, 0, v_a_1391_);
lean_ctor_set(v___x_1392_, 1, v_currentDecl_1388_);
lean_ctor_set(v___x_1392_, 2, v_decls_1389_);
lean_inc(v_a_1367_);
lean_inc_ref(v_a_1366_);
lean_inc(v_a_1365_);
v___x_1393_ = lean_apply_5(v_k_1363_, v___x_1392_, v_a_1365_, v_a_1366_, v_a_1367_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1393_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1393_);
lean_dec_ref(v___x_1393_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams___boxed(lean_object* v_ps_1405_, lean_object* v_k_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_){
_start:
{
lean_object* v_res_1412_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_withParams(v_ps_1405_, v_k_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_);
v_res_1412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1412_, 0, _res.v0);
}
lean_dec(v_a_1410_);
lean_dec_ref(v_a_1409_);
lean_dec(v_a_1408_);
lean_dec_ref(v_a_1407_);
return v_res_1412_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(lean_object* v_as_1413_, size_t v_i_1414_, size_t v_stop_1415_, lean_object* v_b_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
uint8_t v___x_1422_; 
v___x_1422_ = lean_usize_dec_eq(v_i_1414_, v_stop_1415_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1423_; lean_object* v_x_1424_; lean_object* v___y_1425_; uint8_t v___y_1426_; 
v___x_1423_ = lean_array_uget_borrowed(v_as_1413_, v_i_1414_);
v_x_1424_ = lean_ctor_get(v___x_1423_, 0);
lean_inc(v_x_1424_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_markVar(v_x_1424_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
v___y_1425_ = _res.v0;
v___y_1426_ = _res.v1;
}
if (v___y_1426_ == 0)
{
lean_object* v___x_1427_; size_t v___x_1428_; size_t v___x_1429_; 
lean_dec(v___y_1425_);
lean_inc(v___x_1423_);
v___x_1427_ = l_Lean_IR_LocalContext_addParam(v_b_1416_, v___x_1423_);
v___x_1428_ = ((size_t)1ULL);
v___x_1429_ = lean_usize_add(v_i_1414_, v___x_1428_);
v_i_1414_ = v___x_1429_;
v_b_1416_ = v___x_1427_;
goto _start;
}
else
{
uint8_t v_tag_1432_; 
lean_dec_ref(v_b_1416_);
v_tag_1432_ = 1;
struct lean_results_1 _res = {v___y_1425_, v_tag_1432_};
return _res;
}
}
else
{
uint8_t v_tag_1433_; 
v_tag_1433_ = 0;
struct lean_results_1 _res = {v_b_1416_, v_tag_1433_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0___boxed(lean_object* v_as_1434_, lean_object* v_i_1435_, lean_object* v_stop_1436_, lean_object* v_b_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_){
_start:
{
size_t v_i_boxed_1443_; size_t v_stop_boxed_1444_; lean_object* v_res_1445_; 
v_i_boxed_1443_ = lean_unbox_usize(v_i_1435_);
lean_dec(v_i_1435_);
v_stop_boxed_1444_ = lean_unbox_usize(v_stop_1436_);
lean_dec(v_stop_1436_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(v_as_1434_, v_i_boxed_1443_, v_stop_boxed_1444_, v_b_1437_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_);
v_res_1445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1445_, 0, _res.v0);
}
lean_dec(v___y_1441_);
lean_dec_ref(v___y_1440_);
lean_dec(v___y_1439_);
lean_dec_ref(v___y_1438_);
lean_dec_ref(v_as_1434_);
return v_res_1445_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkFnBody(lean_object* v_fnBody_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_){
_start:
{
lean_object* v_x_1453_; lean_object* v_b_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___y_1457_; lean_object* v___y_1458_; 
switch(lean_obj_tag(v_fnBody_1446_))
{
case 0:
{
lean_object* v_x_1463_; lean_object* v_ty_1464_; lean_object* v_e_1465_; lean_object* v_b_1466_; lean_object* v___y_1467_; uint8_t v___y_1468_; 
v_x_1463_ = lean_ctor_get(v_fnBody_1446_, 0);
lean_inc(v_x_1463_);
v_ty_1464_ = lean_ctor_get(v_fnBody_1446_, 1);
lean_inc_n(v_ty_1464_, 2);
v_e_1465_ = lean_ctor_get(v_fnBody_1446_, 2);
lean_inc_ref_n(v_e_1465_, 2);
v_b_1466_ = lean_ctor_get(v_fnBody_1446_, 3);
lean_inc(v_b_1466_);
lean_dec_ref_known(v_fnBody_1446_, 4);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkExpr(v_ty_1464_, v_e_1465_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1467_ = _res.v0;
v___y_1468_ = _res.v1;
}
if (v___y_1468_ == 0)
{
lean_object* v___y_1469_; uint8_t v___y_1470_; 
lean_dec(v___y_1467_);
lean_inc(v_x_1463_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_markVar(v_x_1463_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1469_ = _res.v0;
v___y_1470_ = _res.v1;
}
if (v___y_1470_ == 0)
{
lean_object* v_localCtx_1471_; lean_object* v_currentDecl_1472_; lean_object* v_decls_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; 
lean_dec(v___y_1469_);
v_localCtx_1471_ = lean_ctor_get(v_a_1447_, 0);
lean_inc_ref(v_localCtx_1471_);
v_currentDecl_1472_ = lean_ctor_get(v_a_1447_, 1);
lean_inc_ref(v_currentDecl_1472_);
v_decls_1473_ = lean_ctor_get(v_a_1447_, 2);
lean_inc_ref(v_decls_1473_);
lean_dec_ref(v_a_1447_);
v___x_1474_ = l_Lean_IR_LocalContext_addLocal(v_localCtx_1471_, v_x_1463_, v_ty_1464_, v_e_1465_);
v___x_1475_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1474_);
lean_ctor_set(v___x_1475_, 1, v_currentDecl_1472_);
lean_ctor_set(v___x_1475_, 2, v_decls_1473_);
v_fnBody_1446_ = v_b_1466_;
v_a_1447_ = v___x_1475_;
goto _start;
}
else
{
lean_dec(v_b_1466_);
lean_dec_ref(v_e_1465_);
lean_dec(v_ty_1464_);
lean_dec(v_x_1463_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1469_, v___y_1470_};
return _res;
}
}
else
{
lean_dec(v_b_1466_);
lean_dec_ref(v_e_1465_);
lean_dec(v_ty_1464_);
lean_dec(v_x_1463_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1467_, v___y_1468_};
return _res;
}
}
case 1:
{
lean_object* v_j_1478_; lean_object* v_xs_1479_; lean_object* v_v_1480_; lean_object* v_b_1481_; lean_object* v_a_1483_; lean_object* v___y_1494_; uint8_t v___y_1495_; 
v_j_1478_ = lean_ctor_get(v_fnBody_1446_, 0);
lean_inc_n(v_j_1478_, 2);
v_xs_1479_ = lean_ctor_get(v_fnBody_1446_, 1);
lean_inc_ref(v_xs_1479_);
v_v_1480_ = lean_ctor_get(v_fnBody_1446_, 2);
lean_inc(v_v_1480_);
v_b_1481_ = lean_ctor_get(v_fnBody_1446_, 3);
lean_inc(v_b_1481_);
lean_dec_ref_known(v_fnBody_1446_, 4);
{
struct lean_results_1 _res = l_Lean_IR_Checker_markJP(v_j_1478_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1494_ = _res.v0;
v___y_1495_ = _res.v1;
}
if (v___y_1495_ == 0)
{
lean_object* v_localCtx_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; uint8_t v___x_1499_; 
lean_dec(v___y_1494_);
v_localCtx_1496_ = lean_ctor_get(v_a_1447_, 0);
v___x_1497_ = lean_unsigned_to_nat(0u);
v___x_1498_ = lean_array_get_size(v_xs_1479_);
v___x_1499_ = lean_nat_dec_lt(v___x_1497_, v___x_1498_);
if (v___x_1499_ == 0)
{
lean_inc_ref(v_localCtx_1496_);
v_a_1483_ = v_localCtx_1496_;
goto v___jp_1482_;
}
else
{
size_t v___x_1500_; size_t v___x_1501_; lean_object* v___y_1502_; uint8_t v___y_1503_; 
v___x_1500_ = ((size_t)0ULL);
v___x_1501_ = lean_usize_of_nat(v___x_1498_);
lean_inc_ref(v_localCtx_1496_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(v_xs_1479_, v___x_1500_, v___x_1501_, v_localCtx_1496_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1502_ = _res.v0;
v___y_1503_ = _res.v1;
}
if (v___y_1503_ == 0)
{
v_a_1483_ = v___y_1502_;
goto v___jp_1482_;
}
else
{
uint8_t v_tag_1504_; 
lean_dec(v_b_1481_);
lean_dec(v_v_1480_);
lean_dec_ref(v_xs_1479_);
lean_dec(v_j_1478_);
lean_dec_ref(v_a_1447_);
v_tag_1504_ = 1;
struct lean_results_1 _res = {v___y_1502_, v_tag_1504_};
return _res;
}
}
}
else
{
lean_dec(v_b_1481_);
lean_dec(v_v_1480_);
lean_dec_ref(v_xs_1479_);
lean_dec(v_j_1478_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1494_, v___y_1495_};
return _res;
}
v___jp_1482_:
{
lean_object* v_localCtx_1484_; lean_object* v_currentDecl_1485_; lean_object* v_decls_1486_; lean_object* v___x_1487_; lean_object* v___y_1488_; uint8_t v___y_1489_; 
v_localCtx_1484_ = lean_ctor_get(v_a_1447_, 0);
lean_inc_ref(v_localCtx_1484_);
v_currentDecl_1485_ = lean_ctor_get(v_a_1447_, 1);
lean_inc_ref_n(v_currentDecl_1485_, 2);
v_decls_1486_ = lean_ctor_get(v_a_1447_, 2);
lean_inc_ref_n(v_decls_1486_, 2);
lean_dec_ref(v_a_1447_);
v___x_1487_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1487_, 0, v_a_1483_);
lean_ctor_set(v___x_1487_, 1, v_currentDecl_1485_);
lean_ctor_set(v___x_1487_, 2, v_decls_1486_);
lean_inc(v_v_1480_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkFnBody(v_v_1480_, v___x_1487_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1488_ = _res.v0;
v___y_1489_ = _res.v1;
}
if (v___y_1489_ == 0)
{
lean_object* v___x_1490_; lean_object* v___x_1491_; 
lean_dec(v___y_1488_);
v___x_1490_ = l_Lean_IR_LocalContext_addJP(v_localCtx_1484_, v_j_1478_, v_xs_1479_, v_v_1480_);
v___x_1491_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1490_);
lean_ctor_set(v___x_1491_, 1, v_currentDecl_1485_);
lean_ctor_set(v___x_1491_, 2, v_decls_1486_);
v_fnBody_1446_ = v_b_1481_;
v_a_1447_ = v___x_1491_;
goto _start;
}
else
{
lean_dec_ref(v_decls_1486_);
lean_dec_ref(v_currentDecl_1485_);
lean_dec_ref(v_localCtx_1484_);
lean_dec(v_b_1481_);
lean_dec(v_v_1480_);
lean_dec_ref(v_xs_1479_);
lean_dec(v_j_1478_);
struct lean_results_1 _res = {v___y_1488_, v___y_1489_};
return _res;
}
}
}
case 2:
{
lean_object* v_x_1505_; lean_object* v_y_1506_; lean_object* v_b_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; 
v_x_1505_ = lean_ctor_get(v_fnBody_1446_, 0);
lean_inc(v_x_1505_);
v_y_1506_ = lean_ctor_get(v_fnBody_1446_, 2);
lean_inc(v_y_1506_);
v_b_1507_ = lean_ctor_get(v_fnBody_1446_, 3);
lean_inc(v_b_1507_);
lean_dec_ref_known(v_fnBody_1446_, 4);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVar(v_x_1505_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1508_ = _res.v0;
v___y_1509_ = _res.v1;
}
lean_dec(v_x_1505_);
if (v___y_1509_ == 0)
{
lean_object* v___y_1510_; uint8_t v___y_1511_; 
lean_dec(v___y_1508_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkArg(v_y_1506_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1510_ = _res.v0;
v___y_1511_ = _res.v1;
}
lean_dec(v_y_1506_);
if (v___y_1511_ == 0)
{
lean_dec(v___y_1510_);
v_fnBody_1446_ = v_b_1507_;
goto _start;
}
else
{
lean_dec(v_b_1507_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1510_, v___y_1511_};
return _res;
}
}
else
{
lean_dec(v_b_1507_);
lean_dec(v_y_1506_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1508_, v___y_1509_};
return _res;
}
}
case 3:
{
lean_object* v_x_1514_; lean_object* v_b_1515_; lean_object* v___y_1516_; uint8_t v___y_1517_; 
v_x_1514_ = lean_ctor_get(v_fnBody_1446_, 0);
lean_inc(v_x_1514_);
v_b_1515_ = lean_ctor_get(v_fnBody_1446_, 2);
lean_inc(v_b_1515_);
lean_dec_ref_known(v_fnBody_1446_, 3);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVar(v_x_1514_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1516_ = _res.v0;
v___y_1517_ = _res.v1;
}
lean_dec(v_x_1514_);
if (v___y_1517_ == 0)
{
lean_dec(v___y_1516_);
v_fnBody_1446_ = v_b_1515_;
goto _start;
}
else
{
lean_dec(v_b_1515_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1516_, v___y_1517_};
return _res;
}
}
case 4:
{
lean_object* v_x_1520_; lean_object* v_y_1521_; lean_object* v_b_1522_; lean_object* v___y_1523_; uint8_t v___y_1524_; 
v_x_1520_ = lean_ctor_get(v_fnBody_1446_, 0);
lean_inc(v_x_1520_);
v_y_1521_ = lean_ctor_get(v_fnBody_1446_, 2);
lean_inc(v_y_1521_);
v_b_1522_ = lean_ctor_get(v_fnBody_1446_, 3);
lean_inc(v_b_1522_);
lean_dec_ref_known(v_fnBody_1446_, 4);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVar(v_x_1520_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1523_ = _res.v0;
v___y_1524_ = _res.v1;
}
lean_dec(v_x_1520_);
if (v___y_1524_ == 0)
{
lean_object* v___y_1525_; uint8_t v___y_1526_; 
lean_dec(v___y_1523_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVar(v_y_1521_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1525_ = _res.v0;
v___y_1526_ = _res.v1;
}
lean_dec(v_y_1521_);
if (v___y_1526_ == 0)
{
lean_dec(v___y_1525_);
v_fnBody_1446_ = v_b_1522_;
goto _start;
}
else
{
lean_dec(v_b_1522_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1525_, v___y_1526_};
return _res;
}
}
else
{
lean_dec(v_b_1522_);
lean_dec(v_y_1521_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1523_, v___y_1524_};
return _res;
}
}
case 5:
{
lean_object* v_x_1529_; lean_object* v_y_1530_; lean_object* v_b_1531_; lean_object* v___y_1532_; uint8_t v___y_1533_; 
v_x_1529_ = lean_ctor_get(v_fnBody_1446_, 0);
lean_inc(v_x_1529_);
v_y_1530_ = lean_ctor_get(v_fnBody_1446_, 3);
lean_inc(v_y_1530_);
v_b_1531_ = lean_ctor_get(v_fnBody_1446_, 5);
lean_inc(v_b_1531_);
lean_dec_ref_known(v_fnBody_1446_, 6);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVar(v_x_1529_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1532_ = _res.v0;
v___y_1533_ = _res.v1;
}
lean_dec(v_x_1529_);
if (v___y_1533_ == 0)
{
lean_object* v___y_1534_; uint8_t v___y_1535_; 
lean_dec(v___y_1532_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVar(v_y_1530_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1534_ = _res.v0;
v___y_1535_ = _res.v1;
}
lean_dec(v_y_1530_);
if (v___y_1535_ == 0)
{
lean_dec(v___y_1534_);
v_fnBody_1446_ = v_b_1531_;
goto _start;
}
else
{
lean_dec(v_b_1531_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1534_, v___y_1535_};
return _res;
}
}
else
{
lean_dec(v_b_1531_);
lean_dec(v_y_1530_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1532_, v___y_1533_};
return _res;
}
}
case 8:
{
lean_object* v_x_1538_; lean_object* v_b_1539_; lean_object* v___y_1540_; uint8_t v___y_1541_; 
v_x_1538_ = lean_ctor_get(v_fnBody_1446_, 0);
lean_inc(v_x_1538_);
v_b_1539_ = lean_ctor_get(v_fnBody_1446_, 1);
lean_inc(v_b_1539_);
lean_dec_ref_known(v_fnBody_1446_, 2);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVar(v_x_1538_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
lean_dec(v_x_1538_);
if (v___y_1541_ == 0)
{
lean_dec(v___y_1540_);
v_fnBody_1446_ = v_b_1539_;
goto _start;
}
else
{
lean_dec(v_b_1539_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1540_, v___y_1541_};
return _res;
}
}
case 9:
{
lean_object* v_x_1544_; lean_object* v_cs_1545_; lean_object* v___y_1546_; uint8_t v___y_1547_; 
v_x_1544_ = lean_ctor_get(v_fnBody_1446_, 1);
lean_inc(v_x_1544_);
v_cs_1545_ = lean_ctor_get(v_fnBody_1446_, 3);
lean_inc_ref(v_cs_1545_);
lean_dec_ref_known(v_fnBody_1446_, 4);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVar(v_x_1544_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1546_ = _res.v0;
v___y_1547_ = _res.v1;
}
lean_dec(v_x_1544_);
if (v___y_1547_ == 0)
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; uint8_t v___x_1551_; 
lean_dec(v___y_1546_);
v___x_1548_ = lean_unsigned_to_nat(0u);
v___x_1549_ = lean_array_get_size(v_cs_1545_);
v___x_1550_ = lean_box(0);
v___x_1551_ = lean_nat_dec_lt(v___x_1548_, v___x_1549_);
if (v___x_1551_ == 0)
{
uint8_t v_tag_1552_; 
lean_dec_ref(v_cs_1545_);
lean_dec_ref(v_a_1447_);
v_tag_1552_ = 0;
struct lean_results_1 _res = {v___x_1550_, v_tag_1552_};
return _res;
}
else
{
size_t v___x_1553_; size_t v___x_1554_; lean_object* v___y_1555_; uint8_t v___y_1556_; 
v___x_1553_ = ((size_t)0ULL);
v___x_1554_ = lean_usize_of_nat(v___x_1549_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1(v_cs_1545_, v___x_1553_, v___x_1554_, v___x_1550_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1555_ = _res.v0;
v___y_1556_ = _res.v1;
}
lean_dec_ref(v_a_1447_);
lean_dec_ref(v_cs_1545_);
struct lean_results_1 _res = {v___y_1555_, v___y_1556_};
return _res;
}
}
else
{
lean_dec_ref(v_cs_1545_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1546_, v___y_1547_};
return _res;
}
}
case 10:
{
lean_object* v_x_1557_; lean_object* v___y_1558_; uint8_t v___y_1559_; 
v_x_1557_ = lean_ctor_get(v_fnBody_1446_, 0);
lean_inc(v_x_1557_);
lean_dec_ref_known(v_fnBody_1446_, 1);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkArg(v_x_1557_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1558_ = _res.v0;
v___y_1559_ = _res.v1;
}
lean_dec_ref(v_a_1447_);
lean_dec(v_x_1557_);
struct lean_results_1 _res = {v___y_1558_, v___y_1559_};
return _res;
}
case 11:
{
lean_object* v_j_1560_; lean_object* v_ys_1561_; lean_object* v___y_1562_; uint8_t v___y_1563_; 
v_j_1560_ = lean_ctor_get(v_fnBody_1446_, 0);
lean_inc(v_j_1560_);
v_ys_1561_ = lean_ctor_get(v_fnBody_1446_, 1);
lean_inc_ref(v_ys_1561_);
lean_dec_ref_known(v_fnBody_1446_, 2);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkJP(v_j_1560_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1562_ = _res.v0;
v___y_1563_ = _res.v1;
}
lean_dec(v_j_1560_);
if (v___y_1563_ == 0)
{
lean_object* v___y_1564_; uint8_t v___y_1565_; 
lean_dec(v___y_1562_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkArgs(v_ys_1561_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1564_ = _res.v0;
v___y_1565_ = _res.v1;
}
lean_dec_ref(v_a_1447_);
lean_dec_ref(v_ys_1561_);
struct lean_results_1 _res = {v___y_1564_, v___y_1565_};
return _res;
}
else
{
lean_dec_ref(v_ys_1561_);
lean_dec_ref(v_a_1447_);
struct lean_results_1 _res = {v___y_1562_, v___y_1563_};
return _res;
}
}
case 12:
{
lean_object* v___x_1566_; uint8_t v_tag_1567_; 
lean_dec_ref(v_a_1447_);
v___x_1566_ = lean_box(0);
v_tag_1567_ = 0;
struct lean_results_1 _res = {v___x_1566_, v_tag_1567_};
return _res;
}
default: 
{
lean_object* v_x_1568_; lean_object* v_b_1569_; 
v_x_1568_ = lean_ctor_get(v_fnBody_1446_, 0);
lean_inc(v_x_1568_);
v_b_1569_ = lean_ctor_get(v_fnBody_1446_, 2);
lean_inc(v_b_1569_);
lean_dec(v_fnBody_1446_);
v_x_1453_ = v_x_1568_;
v_b_1454_ = v_b_1569_;
v___y_1455_ = v_a_1447_;
v___y_1456_ = v_a_1448_;
v___y_1457_ = v_a_1449_;
v___y_1458_ = v_a_1450_;
goto v___jp_1452_;
}
}
v___jp_1452_:
{
lean_object* v___y_1459_; uint8_t v___y_1460_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkVar(v_x_1453_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_);
v___y_1459_ = _res.v0;
v___y_1460_ = _res.v1;
}
lean_dec(v_x_1453_);
if (v___y_1460_ == 0)
{
lean_dec(v___y_1459_);
v_fnBody_1446_ = v_b_1454_;
v_a_1447_ = v___y_1455_;
v_a_1448_ = v___y_1456_;
v_a_1449_ = v___y_1457_;
v_a_1450_ = v___y_1458_;
goto _start;
}
else
{
lean_dec_ref(v___y_1455_);
lean_dec(v_b_1454_);
struct lean_results_1 _res = {v___y_1459_, v___y_1460_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1(lean_object* v_as_1570_, size_t v_i_1571_, size_t v_stop_1572_, lean_object* v_b_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_){
_start:
{
uint8_t v___x_1579_; 
v___x_1579_ = lean_usize_dec_eq(v_i_1571_, v_stop_1572_);
if (v___x_1579_ == 0)
{
lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___y_1582_; uint8_t v___y_1583_; 
v___x_1580_ = lean_array_uget_borrowed(v_as_1570_, v_i_1571_);
v___x_1581_ = l_Lean_IR_Alt_body(v___x_1580_);
lean_inc_ref(v___y_1574_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkFnBody(v___x_1581_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_);
v___y_1582_ = _res.v0;
v___y_1583_ = _res.v1;
}
if (v___y_1583_ == 0)
{
size_t v___x_1584_; size_t v___x_1585_; 
v___x_1584_ = ((size_t)1ULL);
v___x_1585_ = lean_usize_add(v_i_1571_, v___x_1584_);
v_i_1571_ = v___x_1585_;
v_b_1573_ = v___y_1582_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1582_, v___y_1583_};
return _res;
}
}
else
{
uint8_t v_tag_1588_; 
v_tag_1588_ = 0;
struct lean_results_1 _res = {v_b_1573_, v_tag_1588_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1___boxed(lean_object* v_as_1589_, lean_object* v_i_1590_, lean_object* v_stop_1591_, lean_object* v_b_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
size_t v_i_boxed_1598_; size_t v_stop_boxed_1599_; lean_object* v_res_1600_; 
v_i_boxed_1598_ = lean_unbox_usize(v_i_1590_);
lean_dec(v_i_1590_);
v_stop_boxed_1599_ = lean_unbox_usize(v_stop_1591_);
lean_dec(v_stop_1591_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1(v_as_1589_, v_i_boxed_1598_, v_stop_boxed_1599_, v_b_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_);
v_res_1600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1600_, 0, _res.v0);
}
lean_dec(v___y_1596_);
lean_dec_ref(v___y_1595_);
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec_ref(v_as_1589_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFnBody___boxed(lean_object* v_fnBody_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_){
_start:
{
lean_object* v_res_1607_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkFnBody(v_fnBody_1601_, v_a_1602_, v_a_1603_, v_a_1604_, v_a_1605_);
v_res_1607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1607_, 0, _res.v0);
}
lean_dec(v_a_1605_);
lean_dec_ref(v_a_1604_);
lean_dec(v_a_1603_);
return v_res_1607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_Checker_checkDecl(lean_object* v_x_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_){
_start:
{
if (lean_ptr_tag(v_x_1608_) == 0)
{
lean_object* v_xs_1614_; lean_object* v_body_1615_; lean_object* v_localCtx_1616_; lean_object* v_currentDecl_1617_; lean_object* v_decls_1618_; lean_object* v_a_1620_; lean_object* v___x_1624_; lean_object* v___x_1625_; uint8_t v___x_1626_; 
v_xs_1614_ = lean_ctor_get(v_x_1608_, 1);
lean_inc_ref(v_xs_1614_);
v_body_1615_ = lean_ctor_get(v_x_1608_, 3);
lean_inc(v_body_1615_);
lean_dec_ref_known(v_x_1608_, 5);
v_localCtx_1616_ = lean_ctor_get(v_a_1609_, 0);
v_currentDecl_1617_ = lean_ctor_get(v_a_1609_, 1);
v_decls_1618_ = lean_ctor_get(v_a_1609_, 2);
v___x_1624_ = lean_unsigned_to_nat(0u);
v___x_1625_ = lean_array_get_size(v_xs_1614_);
v___x_1626_ = lean_nat_dec_lt(v___x_1624_, v___x_1625_);
if (v___x_1626_ == 0)
{
lean_dec_ref(v_xs_1614_);
lean_inc_ref(v_localCtx_1616_);
v_a_1620_ = v_localCtx_1616_;
goto v___jp_1619_;
}
else
{
size_t v___x_1627_; size_t v___x_1628_; lean_object* v___y_1629_; uint8_t v___y_1630_; 
v___x_1627_ = ((size_t)0ULL);
v___x_1628_ = lean_usize_of_nat(v___x_1625_);
lean_inc_ref(v_localCtx_1616_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(v_xs_1614_, v___x_1627_, v___x_1628_, v_localCtx_1616_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_);
v___y_1629_ = _res.v0;
v___y_1630_ = _res.v1;
}
lean_dec_ref(v_xs_1614_);
if (v___y_1630_ == 0)
{
v_a_1620_ = v___y_1629_;
goto v___jp_1619_;
}
else
{
uint8_t v_tag_1631_; 
lean_dec(v_body_1615_);
v_tag_1631_ = 1;
struct lean_results_1 _res = {v___y_1629_, v_tag_1631_};
return _res;
}
}
v___jp_1619_:
{
lean_object* v___x_1621_; 
lean_inc_ref(v_decls_1618_);
lean_inc_ref(v_currentDecl_1617_);
v___x_1621_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1621_, 0, v_a_1620_);
lean_ctor_set(v___x_1621_, 1, v_currentDecl_1617_);
lean_ctor_set(v___x_1621_, 2, v_decls_1618_);
return l_Lean_IR_Checker_checkFnBody(v_body_1615_, v___x_1621_, v_a_1610_, v_a_1611_, v_a_1612_);
}
}
else
{
lean_object* v_xs_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; uint8_t v___x_1636_; 
v_xs_1632_ = lean_ctor_get(v_x_1608_, 1);
lean_inc_ref(v_xs_1632_);
lean_dec_ref_known(v_x_1608_, 4);
v___x_1633_ = lean_box(0);
v___x_1634_ = lean_unsigned_to_nat(0u);
v___x_1635_ = lean_array_get_size(v_xs_1632_);
v___x_1636_ = lean_nat_dec_lt(v___x_1634_, v___x_1635_);
if (v___x_1636_ == 0)
{
uint8_t v_tag_1637_; 
lean_dec_ref(v_xs_1632_);
v_tag_1637_ = 0;
struct lean_results_1 _res = {v___x_1633_, v_tag_1637_};
return _res;
}
else
{
lean_object* v_localCtx_1638_; size_t v___x_1639_; size_t v___x_1640_; lean_object* v___y_1641_; uint8_t v___y_1642_; 
v_localCtx_1638_ = lean_ctor_get(v_a_1609_, 0);
v___x_1639_ = ((size_t)0ULL);
v___x_1640_ = lean_usize_of_nat(v___x_1635_);
lean_inc_ref(v_localCtx_1638_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(v_xs_1632_, v___x_1639_, v___x_1640_, v_localCtx_1638_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_);
v___y_1641_ = _res.v0;
v___y_1642_ = _res.v1;
}
lean_dec_ref(v_xs_1632_);
if (v___y_1642_ == 0)
{
uint8_t v_tag_1643_; 
lean_dec(v___y_1641_);
v_tag_1643_ = 0;
struct lean_results_1 _res = {v___x_1633_, v_tag_1643_};
return _res;
}
else
{
uint8_t v_tag_1644_; 
v_tag_1644_ = 1;
struct lean_results_1 _res = {v___y_1641_, v_tag_1644_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkDecl___boxed(lean_object* v_x_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_){
_start:
{
lean_object* v_res_1651_; 
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkDecl(v_x_1645_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_);
v_res_1651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1651_, 0, _res.v0);
}
lean_dec(v_a_1649_);
lean_dec_ref(v_a_1648_);
lean_dec(v_a_1647_);
lean_dec_ref(v_a_1646_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_1652_, lean_object* v_x_1653_, lean_object* v_x_1654_, lean_object* v_x_1655_){
_start:
{
lean_object* v_ks_1656_; lean_object* v_vs_1657_; lean_object* v___x_1659_; uint8_t v_isShared_1660_; uint8_t v_isSharedCheck_1681_; 
v_ks_1656_ = lean_ctor_get(v_x_1652_, 0);
v_vs_1657_ = lean_ctor_get(v_x_1652_, 1);
v_isSharedCheck_1681_ = !lean_is_exclusive(v_x_1652_);
if (v_isSharedCheck_1681_ == 0)
{
v___x_1659_ = v_x_1652_;
v_isShared_1660_ = v_isSharedCheck_1681_;
goto v_resetjp_1658_;
}
else
{
lean_inc(v_vs_1657_);
lean_inc(v_ks_1656_);
lean_dec(v_x_1652_);
v___x_1659_ = lean_box(0);
v_isShared_1660_ = v_isSharedCheck_1681_;
goto v_resetjp_1658_;
}
v_resetjp_1658_:
{
lean_object* v___x_1661_; uint8_t v___x_1662_; 
v___x_1661_ = lean_array_get_size(v_ks_1656_);
v___x_1662_ = lean_nat_dec_lt(v_x_1653_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1666_; 
lean_dec(v_x_1653_);
v___x_1663_ = lean_array_push(v_ks_1656_, v_x_1654_);
v___x_1664_ = lean_array_push(v_vs_1657_, v_x_1655_);
if (v_isShared_1660_ == 0)
{
lean_ctor_set(v___x_1659_, 1, v___x_1664_);
lean_ctor_set(v___x_1659_, 0, v___x_1663_);
v___x_1666_ = v___x_1659_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v___x_1663_);
lean_ctor_set(v_reuseFailAlloc_1667_, 1, v___x_1664_);
v___x_1666_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
return v___x_1666_;
}
}
else
{
lean_object* v_k_x27_1668_; uint8_t v___x_1669_; 
v_k_x27_1668_ = lean_array_fget_borrowed(v_ks_1656_, v_x_1653_);
v___x_1669_ = lean_name_eq(v_x_1654_, v_k_x27_1668_);
if (v___x_1669_ == 0)
{
lean_object* v___x_1671_; 
if (v_isShared_1660_ == 0)
{
v___x_1671_ = v___x_1659_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v_ks_1656_);
lean_ctor_set(v_reuseFailAlloc_1675_, 1, v_vs_1657_);
v___x_1671_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
lean_object* v___x_1672_; lean_object* v___x_1673_; 
v___x_1672_ = lean_unsigned_to_nat(1u);
v___x_1673_ = lean_nat_add(v_x_1653_, v___x_1672_);
lean_dec(v_x_1653_);
v_x_1652_ = v___x_1671_;
v_x_1653_ = v___x_1673_;
goto _start;
}
}
else
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1679_; 
v___x_1676_ = lean_array_fset(v_ks_1656_, v_x_1653_, v_x_1654_);
v___x_1677_ = lean_array_fset(v_vs_1657_, v_x_1653_, v_x_1655_);
lean_dec(v_x_1653_);
if (v_isShared_1660_ == 0)
{
lean_ctor_set(v___x_1659_, 1, v___x_1677_);
lean_ctor_set(v___x_1659_, 0, v___x_1676_);
v___x_1679_ = v___x_1659_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v___x_1676_);
lean_ctor_set(v_reuseFailAlloc_1680_, 1, v___x_1677_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1___redArg(lean_object* v_n_1682_, lean_object* v_k_1683_, lean_object* v_v_1684_){
_start:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1685_ = lean_unsigned_to_nat(0u);
v___x_1686_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1_spec__3___redArg(v_n_1682_, v___x_1685_, v_k_1683_, v_v_1684_);
return v___x_1686_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1687_; 
v___x_1687_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1687_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(lean_object* v_x_1688_, size_t v_x_1689_, size_t v_x_1690_, lean_object* v_x_1691_, lean_object* v_x_1692_){
_start:
{
if (lean_ptr_tag(v_x_1688_) == 0)
{
lean_object* v_es_1693_; size_t v___x_1694_; size_t v___x_1695_; lean_object* v_j_1696_; lean_object* v___x_1697_; uint8_t v___x_1698_; 
v_es_1693_ = lean_ctor_get(v_x_1688_, 0);
v___x_1694_ = ((size_t)31ULL);
v___x_1695_ = lean_usize_land(v_x_1689_, v___x_1694_);
v_j_1696_ = lean_usize_to_nat(v___x_1695_);
v___x_1697_ = lean_array_get_size(v_es_1693_);
v___x_1698_ = lean_nat_dec_lt(v_j_1696_, v___x_1697_);
if (v___x_1698_ == 0)
{
lean_dec(v_j_1696_);
lean_dec(v_x_1692_);
lean_dec(v_x_1691_);
return v_x_1688_;
}
else
{
lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1738_; 
lean_inc_ref(v_es_1693_);
v_isSharedCheck_1738_ = !lean_is_exclusive(v_x_1688_);
if (v_isSharedCheck_1738_ == 0)
{
lean_object* v_unused_1739_; 
v_unused_1739_ = lean_ctor_get(v_x_1688_, 0);
lean_dec(v_unused_1739_);
v___x_1700_ = v_x_1688_;
v_isShared_1701_ = v_isSharedCheck_1738_;
goto v_resetjp_1699_;
}
else
{
lean_dec(v_x_1688_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1738_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v_xs_1702_; lean_object* v_v_1703_; lean_object* v___x_1704_; lean_object* v_xs_x27_1705_; lean_object* v___y_1707_; 
v_xs_1702_ = lean_ensure_exclusive_array(v_es_1693_);
v_v_1703_ = lean_array_fget_borrowed(v_xs_1702_, v_j_1696_);
v___x_1704_ = lean_box(0);
v_xs_x27_1705_ = lean_array_fset_exclusive_no_dec(v_xs_1702_, v_j_1696_, v___x_1704_);
switch(lean_obj_tag(v_v_1703_))
{
case 0:
{
lean_object* v_key_1712_; lean_object* v_val_1713_; lean_object* v___x_1715_; uint8_t v_isShared_1716_; uint8_t v_isSharedCheck_1723_; 
v_key_1712_ = lean_ctor_get(v_v_1703_, 0);
v_val_1713_ = lean_ctor_get(v_v_1703_, 1);
v_isSharedCheck_1723_ = !lean_is_exclusive(v_v_1703_);
if (v_isSharedCheck_1723_ == 0)
{
v___x_1715_ = v_v_1703_;
v_isShared_1716_ = v_isSharedCheck_1723_;
goto v_resetjp_1714_;
}
else
{
lean_inc(v_val_1713_);
lean_inc(v_key_1712_);
lean_dec(v_v_1703_);
v___x_1715_ = lean_box(0);
v_isShared_1716_ = v_isSharedCheck_1723_;
goto v_resetjp_1714_;
}
v_resetjp_1714_:
{
uint8_t v___x_1717_; 
v___x_1717_ = lean_name_eq(v_x_1691_, v_key_1712_);
if (v___x_1717_ == 0)
{
lean_object* v___x_1718_; lean_object* v___x_1719_; 
lean_del_object(v___x_1715_);
v___x_1718_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1712_, v_val_1713_, v_x_1691_, v_x_1692_);
v___x_1719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1719_, 0, v___x_1718_);
v___y_1707_ = v___x_1719_;
goto v___jp_1706_;
}
else
{
lean_object* v___x_1721_; 
lean_dec(v_val_1713_);
lean_dec(v_key_1712_);
if (v_isShared_1716_ == 0)
{
lean_ctor_set(v___x_1715_, 1, v_x_1692_);
lean_ctor_set(v___x_1715_, 0, v_x_1691_);
v___x_1721_ = v___x_1715_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1722_; 
v_reuseFailAlloc_1722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1722_, 0, v_x_1691_);
lean_ctor_set(v_reuseFailAlloc_1722_, 1, v_x_1692_);
v___x_1721_ = v_reuseFailAlloc_1722_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
v___y_1707_ = v___x_1721_;
goto v___jp_1706_;
}
}
}
}
case 1:
{
lean_object* v_node_1724_; lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1736_; 
v_node_1724_ = lean_ctor_get(v_v_1703_, 0);
v_isSharedCheck_1736_ = !lean_is_exclusive(v_v_1703_);
if (v_isSharedCheck_1736_ == 0)
{
v___x_1726_ = v_v_1703_;
v_isShared_1727_ = v_isSharedCheck_1736_;
goto v_resetjp_1725_;
}
else
{
lean_inc(v_node_1724_);
lean_dec(v_v_1703_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1736_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
size_t v___x_1728_; size_t v___x_1729_; size_t v___x_1730_; size_t v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1734_; 
v___x_1728_ = ((size_t)5ULL);
v___x_1729_ = lean_usize_shift_right(v_x_1689_, v___x_1728_);
v___x_1730_ = ((size_t)1ULL);
v___x_1731_ = lean_usize_add(v_x_1690_, v___x_1730_);
v___x_1732_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(v_node_1724_, v___x_1729_, v___x_1731_, v_x_1691_, v_x_1692_);
if (v_isShared_1727_ == 0)
{
lean_ctor_set(v___x_1726_, 0, v___x_1732_);
v___x_1734_ = v___x_1726_;
goto v_reusejp_1733_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v___x_1732_);
v___x_1734_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1733_;
}
v_reusejp_1733_:
{
v___y_1707_ = v___x_1734_;
goto v___jp_1706_;
}
}
}
case 2:
{
lean_object* v___x_1737_; 
v___x_1737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1737_, 0, v_x_1691_);
lean_ctor_set(v___x_1737_, 1, v_x_1692_);
v___y_1707_ = v___x_1737_;
goto v___jp_1706_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1706_:
{
lean_object* v___x_1708_; lean_object* v___x_1710_; 
v___x_1708_ = lean_array_fset(v_xs_x27_1705_, v_j_1696_, v___y_1707_);
lean_dec(v_j_1696_);
if (v_isShared_1701_ == 0)
{
lean_ctor_set(v___x_1700_, 0, v___x_1708_);
v___x_1710_ = v___x_1700_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v___x_1708_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
return v___x_1710_;
}
}
}
}
}
else
{
lean_object* v_ks_1740_; lean_object* v_vs_1741_; lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1759_; 
v_ks_1740_ = lean_ctor_get(v_x_1688_, 0);
v_vs_1741_ = lean_ctor_get(v_x_1688_, 1);
v_isSharedCheck_1759_ = !lean_is_exclusive(v_x_1688_);
if (v_isSharedCheck_1759_ == 0)
{
v___x_1743_ = v_x_1688_;
v_isShared_1744_ = v_isSharedCheck_1759_;
goto v_resetjp_1742_;
}
else
{
lean_inc(v_vs_1741_);
lean_inc(v_ks_1740_);
lean_dec(v_x_1688_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1759_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v___x_1746_; 
if (v_isShared_1744_ == 0)
{
v___x_1746_ = v___x_1743_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v_ks_1740_);
lean_ctor_set(v_reuseFailAlloc_1758_, 1, v_vs_1741_);
v___x_1746_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
lean_object* v_newNode_1747_; size_t v___x_1748_; uint8_t v___x_1749_; 
v_newNode_1747_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1___redArg(v___x_1746_, v_x_1691_, v_x_1692_);
v___x_1748_ = ((size_t)7ULL);
v___x_1749_ = lean_usize_dec_le(v___x_1748_, v_x_1690_);
if (v___x_1749_ == 0)
{
lean_object* v___x_1750_; lean_object* v___x_1751_; uint8_t v___x_1752_; 
v___x_1750_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1747_);
v___x_1751_ = lean_unsigned_to_nat(4u);
v___x_1752_ = lean_nat_dec_lt(v___x_1750_, v___x_1751_);
lean_dec(v___x_1750_);
if (v___x_1752_ == 0)
{
lean_object* v_ks_1753_; lean_object* v_vs_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v_ks_1753_ = lean_ctor_get(v_newNode_1747_, 0);
lean_inc_ref(v_ks_1753_);
v_vs_1754_ = lean_ctor_get(v_newNode_1747_, 1);
lean_inc_ref(v_vs_1754_);
lean_dec_ref(v_newNode_1747_);
v___x_1755_ = lean_unsigned_to_nat(0u);
v___x_1756_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___closed__0);
v___x_1757_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg(v_x_1690_, v_ks_1753_, v_vs_1754_, v___x_1755_, v___x_1756_);
lean_dec_ref(v_vs_1754_);
lean_dec_ref(v_ks_1753_);
return v___x_1757_;
}
else
{
return v_newNode_1747_;
}
}
else
{
return v_newNode_1747_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg(size_t v_depth_1760_, lean_object* v_keys_1761_, lean_object* v_vals_1762_, lean_object* v_i_1763_, lean_object* v_entries_1764_){
_start:
{
lean_object* v___x_1765_; uint8_t v___x_1766_; 
v___x_1765_ = lean_array_get_size(v_keys_1761_);
v___x_1766_ = lean_nat_dec_lt(v_i_1763_, v___x_1765_);
if (v___x_1766_ == 0)
{
lean_dec(v_i_1763_);
return v_entries_1764_;
}
else
{
lean_object* v_k_1767_; lean_object* v_v_1768_; uint64_t v___y_1770_; 
v_k_1767_ = lean_array_fget_borrowed(v_keys_1761_, v_i_1763_);
v_v_1768_ = lean_array_fget_borrowed(v_vals_1762_, v_i_1763_);
if (lean_obj_tag(v_k_1767_) == 0)
{
uint64_t v___x_1781_; 
v___x_1781_ = 1723ULL;
v___y_1770_ = v___x_1781_;
goto v___jp_1769_;
}
else
{
uint64_t v_hash_1782_; 
v_hash_1782_ = lean_ctor_get_uint64(v_k_1767_, sizeof(void*)*2);
v___y_1770_ = v_hash_1782_;
goto v___jp_1769_;
}
v___jp_1769_:
{
size_t v_h_1771_; size_t v___x_1772_; lean_object* v___x_1773_; size_t v___x_1774_; size_t v___x_1775_; size_t v___x_1776_; size_t v_h_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
v_h_1771_ = lean_uint64_to_usize(v___y_1770_);
v___x_1772_ = ((size_t)5ULL);
v___x_1773_ = lean_unsigned_to_nat(1u);
v___x_1774_ = ((size_t)1ULL);
v___x_1775_ = lean_usize_sub(v_depth_1760_, v___x_1774_);
v___x_1776_ = lean_usize_mul(v___x_1772_, v___x_1775_);
v_h_1777_ = lean_usize_shift_right(v_h_1771_, v___x_1776_);
v___x_1778_ = lean_nat_add(v_i_1763_, v___x_1773_);
lean_dec(v_i_1763_);
lean_inc(v_v_1768_);
lean_inc(v_k_1767_);
v___x_1779_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(v_entries_1764_, v_h_1777_, v_depth_1760_, v_k_1767_, v_v_1768_);
v_i_1763_ = v___x_1778_;
v_entries_1764_ = v___x_1779_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_1783_, lean_object* v_keys_1784_, lean_object* v_vals_1785_, lean_object* v_i_1786_, lean_object* v_entries_1787_){
_start:
{
size_t v_depth_boxed_1788_; lean_object* v_res_1789_; 
v_depth_boxed_1788_ = lean_unbox_usize(v_depth_1783_);
lean_dec(v_depth_1783_);
v_res_1789_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg(v_depth_boxed_1788_, v_keys_1784_, v_vals_1785_, v_i_1786_, v_entries_1787_);
lean_dec_ref(v_vals_1785_);
lean_dec_ref(v_keys_1784_);
return v_res_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___boxed(lean_object* v_x_1790_, lean_object* v_x_1791_, lean_object* v_x_1792_, lean_object* v_x_1793_, lean_object* v_x_1794_){
_start:
{
size_t v_x_500__boxed_1795_; size_t v_x_501__boxed_1796_; lean_object* v_res_1797_; 
v_x_500__boxed_1795_ = lean_unbox_usize(v_x_1791_);
lean_dec(v_x_1791_);
v_x_501__boxed_1796_ = lean_unbox_usize(v_x_1792_);
lean_dec(v_x_1792_);
v_res_1797_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(v_x_1790_, v_x_500__boxed_1795_, v_x_501__boxed_1796_, v_x_1793_, v_x_1794_);
return v_res_1797_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0___redArg(lean_object* v_x_1798_, lean_object* v_x_1799_, lean_object* v_x_1800_){
_start:
{
uint64_t v___y_1802_; 
if (lean_obj_tag(v_x_1799_) == 0)
{
uint64_t v___x_1806_; 
v___x_1806_ = 1723ULL;
v___y_1802_ = v___x_1806_;
goto v___jp_1801_;
}
else
{
uint64_t v_hash_1807_; 
v_hash_1807_ = lean_ctor_get_uint64(v_x_1799_, sizeof(void*)*2);
v___y_1802_ = v_hash_1807_;
goto v___jp_1801_;
}
v___jp_1801_:
{
size_t v___x_1803_; size_t v___x_1804_; lean_object* v___x_1805_; 
v___x_1803_ = lean_uint64_to_usize(v___y_1802_);
v___x_1804_ = ((size_t)1ULL);
v___x_1805_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(v_x_1798_, v___x_1803_, v___x_1804_, v_x_1799_, v_x_1800_);
return v___x_1805_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__1(lean_object* v_as_1808_, size_t v_i_1809_, size_t v_stop_1810_, lean_object* v_b_1811_){
_start:
{
uint8_t v___x_1812_; 
v___x_1812_ = lean_usize_dec_eq(v_i_1809_, v_stop_1810_);
if (v___x_1812_ == 0)
{
size_t v___x_1813_; size_t v___x_1814_; lean_object* v___x_1815_; lean_object* v_f_1816_; lean_object* v___x_1817_; 
v___x_1813_ = ((size_t)1ULL);
v___x_1814_ = lean_usize_sub(v_i_1809_, v___x_1813_);
v___x_1815_ = lean_array_uget_borrowed(v_as_1808_, v___x_1814_);
v_f_1816_ = lean_ctor_get(v___x_1815_, 0);
lean_inc(v___x_1815_);
lean_inc(v_f_1816_);
v___x_1817_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0___redArg(v_b_1811_, v_f_1816_, v___x_1815_);
v_i_1809_ = v___x_1814_;
v_b_1811_ = v___x_1817_;
goto _start;
}
else
{
return v_b_1811_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__1___boxed(lean_object* v_as_1819_, lean_object* v_i_1820_, lean_object* v_stop_1821_, lean_object* v_b_1822_){
_start:
{
size_t v_i_boxed_1823_; size_t v_stop_boxed_1824_; lean_object* v_res_1825_; 
v_i_boxed_1823_ = lean_unbox_usize(v_i_1820_);
lean_dec(v_i_1820_);
v_stop_boxed_1824_ = lean_unbox_usize(v_stop_1821_);
lean_dec(v_stop_1821_);
v_res_1825_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__1(v_as_1819_, v_i_boxed_1823_, v_stop_boxed_1824_, v_b_1822_);
lean_dec_ref(v_as_1819_);
return v_res_1825_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___closed__0(void){
_start:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1826_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0);
v___x_1827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1827_, 0, v___x_1826_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap(lean_object* v_decls_1828_){
_start:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; uint8_t v___x_1832_; 
v___x_1829_ = lean_obj_once(&l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___closed__0, &l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___closed__0_once, _init_l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___closed__0);
v___x_1830_ = lean_array_get_size(v_decls_1828_);
v___x_1831_ = lean_unsigned_to_nat(0u);
v___x_1832_ = lean_nat_dec_lt(v___x_1831_, v___x_1830_);
if (v___x_1832_ == 0)
{
return v___x_1829_;
}
else
{
size_t v___x_1833_; size_t v___x_1834_; lean_object* v___x_1835_; 
v___x_1833_ = lean_usize_of_nat(v___x_1830_);
v___x_1834_ = ((size_t)0ULL);
v___x_1835_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__1(v_decls_1828_, v___x_1833_, v___x_1834_, v___x_1829_);
return v___x_1835_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___boxed(lean_object* v_decls_1836_){
_start:
{
lean_object* v_res_1837_; 
v_res_1837_ = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap(v_decls_1836_);
lean_dec_ref(v_decls_1836_);
return v_res_1837_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0(lean_object* v_00_u03b2_1838_, lean_object* v_x_1839_, lean_object* v_x_1840_, lean_object* v_x_1841_){
_start:
{
lean_object* v___x_1842_; 
v___x_1842_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0___redArg(v_x_1839_, v_x_1840_, v_x_1841_);
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0(lean_object* v_00_u03b2_1843_, lean_object* v_x_1844_, size_t v_x_1845_, size_t v_x_1846_, lean_object* v_x_1847_, lean_object* v_x_1848_){
_start:
{
lean_object* v___x_1849_; 
v___x_1849_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(v_x_1844_, v_x_1845_, v_x_1846_, v_x_1847_, v_x_1848_);
return v___x_1849_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1850_, lean_object* v_x_1851_, lean_object* v_x_1852_, lean_object* v_x_1853_, lean_object* v_x_1854_, lean_object* v_x_1855_){
_start:
{
size_t v_x_727__boxed_1856_; size_t v_x_728__boxed_1857_; lean_object* v_res_1858_; 
v_x_727__boxed_1856_ = lean_unbox_usize(v_x_1852_);
lean_dec(v_x_1852_);
v_x_728__boxed_1857_ = lean_unbox_usize(v_x_1853_);
lean_dec(v_x_1853_);
v_res_1858_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0(v_00_u03b2_1850_, v_x_1851_, v_x_727__boxed_1856_, v_x_728__boxed_1857_, v_x_1854_, v_x_1855_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1859_, lean_object* v_n_1860_, lean_object* v_k_1861_, lean_object* v_v_1862_){
_start:
{
lean_object* v___x_1863_; 
v___x_1863_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1___redArg(v_n_1860_, v_k_1861_, v_v_1862_);
return v___x_1863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1864_, size_t v_depth_1865_, lean_object* v_keys_1866_, lean_object* v_vals_1867_, lean_object* v_heq_1868_, lean_object* v_i_1869_, lean_object* v_entries_1870_){
_start:
{
lean_object* v___x_1871_; 
v___x_1871_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg(v_depth_1865_, v_keys_1866_, v_vals_1867_, v_i_1869_, v_entries_1870_);
return v___x_1871_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1872_, lean_object* v_depth_1873_, lean_object* v_keys_1874_, lean_object* v_vals_1875_, lean_object* v_heq_1876_, lean_object* v_i_1877_, lean_object* v_entries_1878_){
_start:
{
size_t v_depth_boxed_1879_; lean_object* v_res_1880_; 
v_depth_boxed_1879_ = lean_unbox_usize(v_depth_1873_);
lean_dec(v_depth_1873_);
v_res_1880_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2(v_00_u03b2_1872_, v_depth_boxed_1879_, v_keys_1874_, v_vals_1875_, v_heq_1876_, v_i_1877_, v_entries_1878_);
lean_dec_ref(v_vals_1875_);
lean_dec_ref(v_keys_1874_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1881_, lean_object* v_x_1882_, lean_object* v_x_1883_, lean_object* v_x_1884_, lean_object* v_x_1885_){
_start:
{
lean_object* v___x_1886_; 
v___x_1886_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1_spec__3___redArg(v_x_1882_, v_x_1883_, v_x_1884_, v_x_1885_);
return v___x_1886_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap(lean_object* v_decls_1891_, lean_object* v_decl_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_){
_start:
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___y_1900_; uint8_t v___y_1901_; 
v___x_1896_ = ((lean_object*)(l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___closed__0));
lean_inc_ref(v_decl_1892_);
v___x_1897_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1897_, 0, v___x_1896_);
lean_ctor_set(v___x_1897_, 1, v_decl_1892_);
lean_ctor_set(v___x_1897_, 2, v_decls_1891_);
v___x_1898_ = ((lean_object*)(l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___closed__1));
v___x_1899_ = lean_st_mk_ref(v___x_1898_);
{
struct lean_results_1 _res = l_Lean_IR_Checker_checkDecl(v_decl_1892_, v___x_1897_, v___x_1899_, v_a_1893_, v_a_1894_);
v___y_1900_ = _res.v0;
v___y_1901_ = _res.v1;
}
lean_dec_ref_known(v___x_1897_, 3);
if (v___y_1901_ == 0)
{
lean_object* v___x_1902_; uint8_t v_tag_1903_; 
v___x_1902_ = lean_st_ref_get(v___x_1899_);
lean_dec(v___x_1899_);
lean_dec(v___x_1902_);
v_tag_1903_ = 0;
struct lean_results_1 _res = {v___y_1900_, v_tag_1903_};
return _res;
}
else
{
lean_dec(v___x_1899_);
struct lean_results_1 _res = {v___y_1900_, v___y_1901_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___boxed(lean_object* v_decls_1904_, lean_object* v_decl_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_){
_start:
{
lean_object* v_res_1909_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap(v_decls_1904_, v_decl_1905_, v_a_1906_, v_a_1907_);
v_res_1909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1909_, 0, _res.v0);
}
lean_dec(v_a_1907_);
lean_dec_ref(v_a_1906_);
return v_res_1909_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_checkDecl(lean_object* v_decls_1910_, lean_object* v_decl_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_){
_start:
{
lean_object* v___x_1915_; 
v___x_1915_ = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap(v_decls_1910_);
return l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap(v___x_1915_, v_decl_1911_, v_a_1912_, v_a_1913_);
}
}
LEAN_EXPORT lean_object* l_Lean_IR_checkDecl___boxed(lean_object* v_decls_1918_, lean_object* v_decl_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_){
_start:
{
lean_object* v_res_1923_; 
{
struct lean_results_1 _res = l_Lean_IR_checkDecl(v_decls_1918_, v_decl_1919_, v_a_1920_, v_a_1921_);
v_res_1923_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1923_, 0, _res.v0);
}
lean_dec(v_a_1921_);
lean_dec_ref(v_a_1920_);
lean_dec_ref(v_decls_1918_);
return v_res_1923_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0(lean_object* v_declMap_1924_, lean_object* v_as_1925_, size_t v_i_1926_, size_t v_stop_1927_, lean_object* v_b_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_){
_start:
{
uint8_t v___x_1932_; 
v___x_1932_ = lean_usize_dec_eq(v_i_1926_, v_stop_1927_);
if (v___x_1932_ == 0)
{
lean_object* v___x_1933_; lean_object* v___y_1934_; uint8_t v___y_1935_; 
v___x_1933_ = lean_array_uget_borrowed(v_as_1925_, v_i_1926_);
lean_inc(v___x_1933_);
lean_inc_ref(v_declMap_1924_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap(v_declMap_1924_, v___x_1933_, v___y_1929_, v___y_1930_);
v___y_1934_ = _res.v0;
v___y_1935_ = _res.v1;
}
if (v___y_1935_ == 0)
{
size_t v___x_1936_; size_t v___x_1937_; 
v___x_1936_ = ((size_t)1ULL);
v___x_1937_ = lean_usize_add(v_i_1926_, v___x_1936_);
v_i_1926_ = v___x_1937_;
v_b_1928_ = v___y_1934_;
goto _start;
}
else
{
lean_dec_ref(v_declMap_1924_);
struct lean_results_1 _res = {v___y_1934_, v___y_1935_};
return _res;
}
}
else
{
uint8_t v_tag_1940_; 
lean_dec_ref(v_declMap_1924_);
v_tag_1940_ = 0;
struct lean_results_1 _res = {v_b_1928_, v_tag_1940_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0___boxed(lean_object* v_declMap_1941_, lean_object* v_as_1942_, lean_object* v_i_1943_, lean_object* v_stop_1944_, lean_object* v_b_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_){
_start:
{
size_t v_i_boxed_1949_; size_t v_stop_boxed_1950_; lean_object* v_res_1951_; 
v_i_boxed_1949_ = lean_unbox_usize(v_i_1943_);
lean_dec(v_i_1943_);
v_stop_boxed_1950_ = lean_unbox_usize(v_stop_1944_);
lean_dec(v_stop_1944_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0(v_declMap_1941_, v_as_1942_, v_i_boxed_1949_, v_stop_boxed_1950_, v_b_1945_, v___y_1946_, v___y_1947_);
v_res_1951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1951_, 0, _res.v0);
}
lean_dec(v___y_1947_);
lean_dec_ref(v___y_1946_);
lean_dec_ref(v_as_1942_);
return v_res_1951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_IR_checkDecls(lean_object* v_decls_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_){
_start:
{
lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; uint8_t v___x_1959_; 
v___x_1956_ = lean_unsigned_to_nat(0u);
v___x_1957_ = lean_array_get_size(v_decls_1952_);
v___x_1958_ = lean_box(0);
v___x_1959_ = lean_nat_dec_lt(v___x_1956_, v___x_1957_);
if (v___x_1959_ == 0)
{
uint8_t v_tag_1960_; 
v_tag_1960_ = 0;
struct lean_results_1 _res = {v___x_1958_, v_tag_1960_};
return _res;
}
else
{
lean_object* v_declMap_1961_; size_t v___x_1962_; size_t v___x_1963_; 
v_declMap_1961_ = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap(v_decls_1952_);
v___x_1962_ = ((size_t)0ULL);
v___x_1963_ = lean_usize_of_nat(v___x_1957_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0(v_declMap_1961_, v_decls_1952_, v___x_1962_, v___x_1963_, v___x_1958_, v_a_1953_, v_a_1954_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_checkDecls___boxed(lean_object* v_decls_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_){
_start:
{
lean_object* v_res_1970_; 
{
struct lean_results_1 _res = l_Lean_IR_checkDecls(v_decls_1966_, v_a_1967_, v_a_1968_);
v_res_1970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1970_, 0, _res.v0);
}
lean_dec(v_a_1968_);
lean_dec_ref(v_a_1967_);
lean_dec_ref(v_decls_1966_);
return v_res_1970_;
}
}
lean_object* runtime_initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Runtime(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_IR_Checker(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Runtime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_IR_Checker(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_IR_CompilerM(uint8_t builtin);
lean_object* initialize_Lean_Runtime(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_IR_Checker(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_IR_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Runtime(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_IR_Checker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_IR_Checker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_IR_Checker(builtin);
}
#ifdef __cplusplus
}
#endif
