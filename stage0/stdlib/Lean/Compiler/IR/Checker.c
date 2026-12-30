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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_throwCheckerError___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "failed to compile definition, compiler IR check failed at `"};
static const lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___closed__0 = (const lean_object*)&l_Lean_IR_Checker_throwCheckerError___redArg___closed__0_value;
static lean_once_cell_t l_Lean_IR_Checker_throwCheckerError___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___closed__1;
static const lean_string_object l_Lean_IR_Checker_throwCheckerError___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "`. Error: "};
static const lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___closed__2 = (const lean_object*)&l_Lean_IR_Checker_throwCheckerError___redArg___closed__2_value;
static lean_once_cell_t l_Lean_IR_Checker_throwCheckerError___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_markVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "variable index "};
static const lean_object* l_Lean_IR_Checker_markVar___closed__0 = (const lean_object*)&l_Lean_IR_Checker_markVar___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_markVar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = " has already been used"};
static const lean_object* l_Lean_IR_Checker_markVar___closed__1 = (const lean_object*)&l_Lean_IR_Checker_markVar___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_markJP___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "join point index "};
static const lean_object* l_Lean_IR_Checker_markJP___closed__0 = (const lean_object*)&l_Lean_IR_Checker_markJP___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markJP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkJP___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "unknown join point '"};
static const lean_object* l_Lean_IR_Checker_checkJP___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkJP___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_checkJP___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "block_"};
static const lean_object* l_Lean_IR_Checker_checkJP___closed__1 = (const lean_object*)&l_Lean_IR_Checker_checkJP___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkJP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkJP___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkEqTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 34, .m_data = "unexpected type '{ty₁}' != '{ty₂}'"};
static const lean_object* l_Lean_IR_Checker_checkEqTypes___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkEqTypes___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkEqTypes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkEqTypes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "unexpected type '"};
static const lean_object* l_Lean_IR_Checker_checkType___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkType___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_checkType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_IR_Checker_checkType___closed__1 = (const lean_object*)&l_Lean_IR_Checker_checkType___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkObjType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "object expected"};
static const lean_object* l_Lean_IR_Checker_checkObjType___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkObjType___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkScalarType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "scalar expected"};
static const lean_object* l_Lean_IR_Checker_checkScalarType___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkScalarType___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVarType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVarType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkFullApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "incorrect number of arguments to '"};
static const lean_object* l_Lean_IR_Checker_checkFullApp___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkFullApp___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_checkFullApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "', "};
static const lean_object* l_Lean_IR_Checker_checkFullApp___closed__1 = (const lean_object*)&l_Lean_IR_Checker_checkFullApp___closed__1_value;
static const lean_string_object l_Lean_IR_Checker_checkFullApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " provided, "};
static const lean_object* l_Lean_IR_Checker_checkFullApp___closed__2 = (const lean_object*)&l_Lean_IR_Checker_checkFullApp___closed__2_value;
static const lean_string_object l_Lean_IR_Checker_checkFullApp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " expected"};
static const lean_object* l_Lean_IR_Checker_checkFullApp___closed__3 = (const lean_object*)&l_Lean_IR_Checker_checkFullApp___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFullApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFullApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_IR_Checker_checkPartialApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "too many arguments to partial application '"};
static const lean_object* l_Lean_IR_Checker_checkPartialApp___closed__0 = (const lean_object*)&l_Lean_IR_Checker_checkPartialApp___closed__0_value;
static const lean_string_object l_Lean_IR_Checker_checkPartialApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "', num. args: "};
static const lean_object* l_Lean_IR_Checker_checkPartialApp___closed__1 = (const lean_object*)&l_Lean_IR_Checker_checkPartialApp___closed__1_value;
static const lean_string_object l_Lean_IR_Checker_checkPartialApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ", arity: "};
static const lean_object* l_Lean_IR_Checker_checkPartialApp___closed__2 = (const lean_object*)&l_Lean_IR_Checker_checkPartialApp___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkPartialApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFnBody(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFnBody___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_checkDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_checkDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_IR_checkDecls(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0(lean_object* v_msgData_20_, lean_object* v___y_21_, lean_object* v___y_22_){
_start:
{
lean_object* v___x_24_; lean_object* v_toCold_25_; lean_object* v_env_26_; lean_object* v_options_27_; uint8_t v___x_28_; lean_object* v_env_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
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
v___x_34_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_34_, 0, v___x_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___boxed(lean_object* v_msgData_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0(v_msgData_35_, v___y_36_, v___y_37_);
lean_dec(v___y_37_);
lean_dec_ref(v___y_36_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg(lean_object* v_msg_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_ref_44_; lean_object* v___x_45_; lean_object* v_a_46_; lean_object* v___x_48_; uint8_t v_isShared_49_; uint8_t v_isSharedCheck_54_; 
v_ref_44_ = lean_ctor_get(v___y_41_, 2);
v___x_45_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0(v_msg_40_, v___y_41_, v___y_42_);
v_a_46_ = lean_ctor_get(v___x_45_, 0);
v_isSharedCheck_54_ = !lean_is_exclusive(v___x_45_);
if (v_isSharedCheck_54_ == 0)
{
v___x_48_ = v___x_45_;
v_isShared_49_ = v_isSharedCheck_54_;
goto v_resetjp_47_;
}
else
{
lean_inc(v_a_46_);
lean_dec(v___x_45_);
v___x_48_ = lean_box(0);
v_isShared_49_ = v_isSharedCheck_54_;
goto v_resetjp_47_;
}
v_resetjp_47_:
{
lean_object* v___x_50_; lean_object* v___x_52_; 
lean_inc(v_ref_44_);
v___x_50_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_50_, 0, v_ref_44_);
lean_ctor_set(v___x_50_, 1, v_a_46_);
if (v_isShared_49_ == 0)
{
lean_ctor_set_tag(v___x_48_, 1);
lean_ctor_set(v___x_48_, 0, v___x_50_);
v___x_52_ = v___x_48_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v___x_50_);
v___x_52_ = v_reuseFailAlloc_53_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
return v___x_52_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg___boxed(lean_object* v_msg_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg(v_msg_55_, v___y_56_, v___y_57_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
return v_res_59_;
}
}
static lean_object* _init_l_Lean_IR_Checker_throwCheckerError___redArg___closed__1(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = ((lean_object*)(l_Lean_IR_Checker_throwCheckerError___redArg___closed__0));
v___x_62_ = l_Lean_stringToMessageData(v___x_61_);
return v___x_62_;
}
}
static lean_object* _init_l_Lean_IR_Checker_throwCheckerError___redArg___closed__3(void){
_start:
{
lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_64_ = ((lean_object*)(l_Lean_IR_Checker_throwCheckerError___redArg___closed__2));
v___x_65_ = l_Lean_stringToMessageData(v___x_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError___redArg(lean_object* v_msg_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_){
_start:
{
lean_object* v___y_73_; lean_object* v_currentDecl_83_; lean_object* v_f_84_; 
v_currentDecl_83_ = lean_ctor_get(v_a_67_, 1);
v_f_84_ = lean_ctor_get(v_currentDecl_83_, 0);
v___y_73_ = v_f_84_;
goto v___jp_72_;
v___jp_72_:
{
lean_object* v___x_74_; uint8_t v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_74_ = lean_obj_once(&l_Lean_IR_Checker_throwCheckerError___redArg___closed__1, &l_Lean_IR_Checker_throwCheckerError___redArg___closed__1_once, _init_l_Lean_IR_Checker_throwCheckerError___redArg___closed__1);
v___x_75_ = 0;
lean_inc(v___y_73_);
v___x_76_ = l_Lean_MessageData_ofConstName(v___y_73_, v___x_75_);
v___x_77_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_74_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
v___x_78_ = lean_obj_once(&l_Lean_IR_Checker_throwCheckerError___redArg___closed__3, &l_Lean_IR_Checker_throwCheckerError___redArg___closed__3_once, _init_l_Lean_IR_Checker_throwCheckerError___redArg___closed__3);
v___x_79_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_79_, 0, v___x_77_);
lean_ctor_set(v___x_79_, 1, v___x_78_);
v___x_80_ = l_Lean_stringToMessageData(v_msg_66_);
v___x_81_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_79_);
lean_ctor_set(v___x_81_, 1, v___x_80_);
v___x_82_ = l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg(v___x_81_, v_a_69_, v_a_70_);
return v___x_82_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError___redArg___boxed(lean_object* v_msg_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_);
lean_dec(v_a_89_);
lean_dec_ref(v_a_88_);
lean_dec(v_a_87_);
lean_dec_ref(v_a_86_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError(lean_object* v_00_u03b1_92_, lean_object* v_msg_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
lean_object* v___x_99_; 
v___x_99_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_throwCheckerError___boxed(lean_object* v_00_u03b1_100_, lean_object* v_msg_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_Lean_IR_Checker_throwCheckerError(v_00_u03b1_100_, v_msg_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
lean_dec(v_a_105_);
lean_dec_ref(v_a_104_);
lean_dec(v_a_103_);
lean_dec_ref(v_a_102_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0(lean_object* v_00_u03b1_108_, lean_object* v_msg_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___redArg(v_msg_109_, v___y_112_, v___y_113_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0___boxed(lean_object* v_00_u03b1_116_, lean_object* v_msg_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0(v_00_u03b1_116_, v_msg_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
lean_dec(v___y_121_);
lean_dec_ref(v___y_120_);
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
return v_res_123_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(lean_object* v_k_124_, lean_object* v_t_125_){
_start:
{
if (!lean_is_scalar(v_t_125_))
{
lean_object* v_k_126_; lean_object* v_l_127_; lean_object* v_r_128_; uint8_t v___x_129_; 
v_k_126_ = lean_ctor_get(v_t_125_, 1);
v_l_127_ = lean_ctor_get(v_t_125_, 3);
v_r_128_ = lean_ctor_get(v_t_125_, 4);
v___x_129_ = lean_nat_dec_lt(v_k_124_, v_k_126_);
if (v___x_129_ == 0)
{
uint8_t v___x_130_; 
v___x_130_ = lean_nat_dec_eq(v_k_124_, v_k_126_);
if (v___x_130_ == 0)
{
v_t_125_ = v_r_128_;
goto _start;
}
else
{
return v___x_130_;
}
}
else
{
v_t_125_ = v_l_127_;
goto _start;
}
}
else
{
uint8_t v___x_133_; 
v___x_133_ = 0;
return v___x_133_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg___boxed(lean_object* v_k_134_, lean_object* v_t_135_){
_start:
{
uint8_t v_res_136_; lean_object* v_r_137_; 
v_res_136_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_k_134_, v_t_135_);
lean_dec(v_t_135_);
lean_dec(v_k_134_);
v_r_137_ = lean_box(v_res_136_);
return v_r_137_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(lean_object* v_k_138_, lean_object* v_v_139_, lean_object* v_t_140_){
_start:
{
if (!lean_is_scalar(v_t_140_))
{
lean_object* v_size_141_; lean_object* v_k_142_; lean_object* v_v_143_; lean_object* v_l_144_; lean_object* v_r_145_; lean_object* v___x_147_; uint8_t v_isShared_148_; uint8_t v_isSharedCheck_426_; 
v_size_141_ = lean_ctor_get(v_t_140_, 0);
v_k_142_ = lean_ctor_get(v_t_140_, 1);
v_v_143_ = lean_ctor_get(v_t_140_, 2);
v_l_144_ = lean_ctor_get(v_t_140_, 3);
v_r_145_ = lean_ctor_get(v_t_140_, 4);
v_isSharedCheck_426_ = !lean_is_exclusive(v_t_140_);
if (v_isSharedCheck_426_ == 0)
{
v___x_147_ = v_t_140_;
v_isShared_148_ = v_isSharedCheck_426_;
goto v_resetjp_146_;
}
else
{
lean_inc(v_r_145_);
lean_inc(v_l_144_);
lean_inc(v_v_143_);
lean_inc(v_k_142_);
lean_inc(v_size_141_);
lean_dec(v_t_140_);
v___x_147_ = lean_box(0);
v_isShared_148_ = v_isSharedCheck_426_;
goto v_resetjp_146_;
}
v_resetjp_146_:
{
uint8_t v___x_149_; 
v___x_149_ = lean_nat_dec_lt(v_k_138_, v_k_142_);
if (v___x_149_ == 0)
{
uint8_t v___x_150_; 
v___x_150_ = lean_nat_dec_eq(v_k_138_, v_k_142_);
if (v___x_150_ == 0)
{
lean_object* v_impl_151_; lean_object* v___x_152_; 
lean_dec(v_size_141_);
v_impl_151_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(v_k_138_, v_v_139_, v_r_145_);
v___x_152_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_144_))
{
lean_object* v_size_153_; lean_object* v_size_154_; lean_object* v_k_155_; lean_object* v_v_156_; lean_object* v_l_157_; lean_object* v_r_158_; lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v___x_161_; 
v_size_153_ = lean_ctor_get(v_l_144_, 0);
v_size_154_ = lean_ctor_get(v_impl_151_, 0);
v_k_155_ = lean_ctor_get(v_impl_151_, 1);
v_v_156_ = lean_ctor_get(v_impl_151_, 2);
v_l_157_ = lean_ctor_get(v_impl_151_, 3);
lean_inc(v_l_157_);
v_r_158_ = lean_ctor_get(v_impl_151_, 4);
v___x_159_ = lean_unsigned_to_nat(3u);
v___x_160_ = lean_nat_mul(v___x_159_, v_size_153_);
v___x_161_ = lean_nat_dec_lt(v___x_160_, v_size_154_);
lean_dec(v___x_160_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_165_; 
lean_dec(v_l_157_);
v___x_162_ = lean_nat_add(v___x_152_, v_size_153_);
v___x_163_ = lean_nat_add(v___x_162_, v_size_154_);
lean_dec(v___x_162_);
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 4, v_impl_151_);
lean_ctor_set(v___x_147_, 0, v___x_163_);
v___x_165_ = v___x_147_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v___x_163_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_166_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_166_, 3, v_l_144_);
lean_ctor_set(v_reuseFailAlloc_166_, 4, v_impl_151_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
}
}
else
{
lean_object* v___x_168_; uint8_t v_isShared_169_; uint8_t v_isSharedCheck_230_; 
lean_inc(v_r_158_);
lean_inc(v_v_156_);
lean_inc(v_k_155_);
lean_inc(v_size_154_);
v_isSharedCheck_230_ = !lean_is_exclusive(v_impl_151_);
if (v_isSharedCheck_230_ == 0)
{
lean_object* v_unused_231_; lean_object* v_unused_232_; lean_object* v_unused_233_; lean_object* v_unused_234_; lean_object* v_unused_235_; 
v_unused_231_ = lean_ctor_get(v_impl_151_, 4);
lean_dec(v_unused_231_);
v_unused_232_ = lean_ctor_get(v_impl_151_, 3);
lean_dec(v_unused_232_);
v_unused_233_ = lean_ctor_get(v_impl_151_, 2);
lean_dec(v_unused_233_);
v_unused_234_ = lean_ctor_get(v_impl_151_, 1);
lean_dec(v_unused_234_);
v_unused_235_ = lean_ctor_get(v_impl_151_, 0);
lean_dec(v_unused_235_);
v___x_168_ = v_impl_151_;
v_isShared_169_ = v_isSharedCheck_230_;
goto v_resetjp_167_;
}
else
{
lean_dec(v_impl_151_);
v___x_168_ = lean_box(0);
v_isShared_169_ = v_isSharedCheck_230_;
goto v_resetjp_167_;
}
v_resetjp_167_:
{
lean_object* v_size_170_; lean_object* v_k_171_; lean_object* v_v_172_; lean_object* v_l_173_; lean_object* v_r_174_; lean_object* v_size_175_; lean_object* v___x_176_; lean_object* v___x_177_; uint8_t v___x_178_; 
v_size_170_ = lean_ctor_get(v_l_157_, 0);
v_k_171_ = lean_ctor_get(v_l_157_, 1);
v_v_172_ = lean_ctor_get(v_l_157_, 2);
v_l_173_ = lean_ctor_get(v_l_157_, 3);
v_r_174_ = lean_ctor_get(v_l_157_, 4);
v_size_175_ = lean_ctor_get(v_r_158_, 0);
v___x_176_ = lean_unsigned_to_nat(2u);
v___x_177_ = lean_nat_mul(v___x_176_, v_size_175_);
v___x_178_ = lean_nat_dec_lt(v_size_170_, v___x_177_);
lean_dec(v___x_177_);
if (v___x_178_ == 0)
{
lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_206_; 
lean_inc(v_r_174_);
lean_inc(v_l_173_);
lean_inc(v_v_172_);
lean_inc(v_k_171_);
v_isSharedCheck_206_ = !lean_is_exclusive(v_l_157_);
if (v_isSharedCheck_206_ == 0)
{
lean_object* v_unused_207_; lean_object* v_unused_208_; lean_object* v_unused_209_; lean_object* v_unused_210_; lean_object* v_unused_211_; 
v_unused_207_ = lean_ctor_get(v_l_157_, 4);
lean_dec(v_unused_207_);
v_unused_208_ = lean_ctor_get(v_l_157_, 3);
lean_dec(v_unused_208_);
v_unused_209_ = lean_ctor_get(v_l_157_, 2);
lean_dec(v_unused_209_);
v_unused_210_ = lean_ctor_get(v_l_157_, 1);
lean_dec(v_unused_210_);
v_unused_211_ = lean_ctor_get(v_l_157_, 0);
lean_dec(v_unused_211_);
v___x_180_ = v_l_157_;
v_isShared_181_ = v_isSharedCheck_206_;
goto v_resetjp_179_;
}
else
{
lean_dec(v_l_157_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_206_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___y_185_; lean_object* v___y_186_; lean_object* v___y_187_; lean_object* v___y_196_; 
v___x_182_ = lean_nat_add(v___x_152_, v_size_153_);
v___x_183_ = lean_nat_add(v___x_182_, v_size_154_);
lean_dec(v_size_154_);
if (!lean_is_scalar(v_l_173_))
{
lean_object* v_size_204_; 
v_size_204_ = lean_ctor_get(v_l_173_, 0);
lean_inc(v_size_204_);
v___y_196_ = v_size_204_;
goto v___jp_195_;
}
else
{
lean_object* v___x_205_; 
v___x_205_ = lean_unsigned_to_nat(0u);
v___y_196_ = v___x_205_;
goto v___jp_195_;
}
v___jp_184_:
{
lean_object* v___x_188_; lean_object* v___x_190_; 
v___x_188_ = lean_nat_add(v___y_185_, v___y_187_);
lean_dec(v___y_187_);
lean_dec(v___y_185_);
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 4, v_r_158_);
lean_ctor_set(v___x_180_, 3, v_r_174_);
lean_ctor_set(v___x_180_, 2, v_v_156_);
lean_ctor_set(v___x_180_, 1, v_k_155_);
lean_ctor_set(v___x_180_, 0, v___x_188_);
v___x_190_ = v___x_180_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v_k_155_);
lean_ctor_set(v_reuseFailAlloc_194_, 2, v_v_156_);
lean_ctor_set(v_reuseFailAlloc_194_, 3, v_r_174_);
lean_ctor_set(v_reuseFailAlloc_194_, 4, v_r_158_);
v___x_190_ = v_reuseFailAlloc_194_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
lean_object* v___x_192_; 
if (v_isShared_169_ == 0)
{
lean_ctor_set(v___x_168_, 4, v___x_190_);
lean_ctor_set(v___x_168_, 3, v___y_186_);
lean_ctor_set(v___x_168_, 2, v_v_172_);
lean_ctor_set(v___x_168_, 1, v_k_171_);
lean_ctor_set(v___x_168_, 0, v___x_183_);
v___x_192_ = v___x_168_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_k_171_);
lean_ctor_set(v_reuseFailAlloc_193_, 2, v_v_172_);
lean_ctor_set(v_reuseFailAlloc_193_, 3, v___y_186_);
lean_ctor_set(v_reuseFailAlloc_193_, 4, v___x_190_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
}
v___jp_195_:
{
lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_197_ = lean_nat_add(v___x_182_, v___y_196_);
lean_dec(v___y_196_);
lean_dec(v___x_182_);
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 4, v_l_173_);
lean_ctor_set(v___x_147_, 0, v___x_197_);
v___x_199_ = v___x_147_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_203_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_203_, 3, v_l_144_);
lean_ctor_set(v_reuseFailAlloc_203_, 4, v_l_173_);
v___x_199_ = v_reuseFailAlloc_203_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_200_; 
v___x_200_ = lean_nat_add(v___x_152_, v_size_175_);
if (!lean_is_scalar(v_r_174_))
{
lean_object* v_size_201_; 
v_size_201_ = lean_ctor_get(v_r_174_, 0);
lean_inc(v_size_201_);
v___y_185_ = v___x_200_;
v___y_186_ = v___x_199_;
v___y_187_ = v_size_201_;
goto v___jp_184_;
}
else
{
lean_object* v___x_202_; 
v___x_202_ = lean_unsigned_to_nat(0u);
v___y_185_ = v___x_200_;
v___y_186_ = v___x_199_;
v___y_187_ = v___x_202_;
goto v___jp_184_;
}
}
}
}
}
else
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_216_; 
lean_del_object(v___x_147_);
v___x_212_ = lean_nat_add(v___x_152_, v_size_153_);
v___x_213_ = lean_nat_add(v___x_212_, v_size_154_);
lean_dec(v_size_154_);
v___x_214_ = lean_nat_add(v___x_212_, v_size_170_);
lean_dec(v___x_212_);
lean_inc_ref(v_l_144_);
if (v_isShared_169_ == 0)
{
lean_ctor_set(v___x_168_, 4, v_l_157_);
lean_ctor_set(v___x_168_, 3, v_l_144_);
lean_ctor_set(v___x_168_, 2, v_v_143_);
lean_ctor_set(v___x_168_, 1, v_k_142_);
lean_ctor_set(v___x_168_, 0, v___x_214_);
v___x_216_ = v___x_168_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v___x_214_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_229_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_229_, 3, v_l_144_);
lean_ctor_set(v_reuseFailAlloc_229_, 4, v_l_157_);
v___x_216_ = v_reuseFailAlloc_229_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_223_; 
v_isSharedCheck_223_ = !lean_is_exclusive(v_l_144_);
if (v_isSharedCheck_223_ == 0)
{
lean_object* v_unused_224_; lean_object* v_unused_225_; lean_object* v_unused_226_; lean_object* v_unused_227_; lean_object* v_unused_228_; 
v_unused_224_ = lean_ctor_get(v_l_144_, 4);
lean_dec(v_unused_224_);
v_unused_225_ = lean_ctor_get(v_l_144_, 3);
lean_dec(v_unused_225_);
v_unused_226_ = lean_ctor_get(v_l_144_, 2);
lean_dec(v_unused_226_);
v_unused_227_ = lean_ctor_get(v_l_144_, 1);
lean_dec(v_unused_227_);
v_unused_228_ = lean_ctor_get(v_l_144_, 0);
lean_dec(v_unused_228_);
v___x_218_ = v_l_144_;
v_isShared_219_ = v_isSharedCheck_223_;
goto v_resetjp_217_;
}
else
{
lean_dec(v_l_144_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_223_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v___x_221_; 
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 4, v_r_158_);
lean_ctor_set(v___x_218_, 3, v___x_216_);
lean_ctor_set(v___x_218_, 2, v_v_156_);
lean_ctor_set(v___x_218_, 1, v_k_155_);
lean_ctor_set(v___x_218_, 0, v___x_213_);
v___x_221_ = v___x_218_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_213_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_k_155_);
lean_ctor_set(v_reuseFailAlloc_222_, 2, v_v_156_);
lean_ctor_set(v_reuseFailAlloc_222_, 3, v___x_216_);
lean_ctor_set(v_reuseFailAlloc_222_, 4, v_r_158_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_236_; 
v_l_236_ = lean_ctor_get(v_impl_151_, 3);
lean_inc(v_l_236_);
if (!lean_is_scalar(v_l_236_))
{
lean_object* v_r_237_; lean_object* v_k_238_; lean_object* v_v_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_262_; 
v_r_237_ = lean_ctor_get(v_impl_151_, 4);
v_k_238_ = lean_ctor_get(v_impl_151_, 1);
v_v_239_ = lean_ctor_get(v_impl_151_, 2);
v_isSharedCheck_262_ = !lean_is_exclusive(v_impl_151_);
if (v_isSharedCheck_262_ == 0)
{
lean_object* v_unused_263_; lean_object* v_unused_264_; 
v_unused_263_ = lean_ctor_get(v_impl_151_, 3);
lean_dec(v_unused_263_);
v_unused_264_ = lean_ctor_get(v_impl_151_, 0);
lean_dec(v_unused_264_);
v___x_241_ = v_impl_151_;
v_isShared_242_ = v_isSharedCheck_262_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_r_237_);
lean_inc(v_v_239_);
lean_inc(v_k_238_);
lean_dec(v_impl_151_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_262_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v_k_243_; lean_object* v_v_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_258_; 
v_k_243_ = lean_ctor_get(v_l_236_, 1);
v_v_244_ = lean_ctor_get(v_l_236_, 2);
v_isSharedCheck_258_ = !lean_is_exclusive(v_l_236_);
if (v_isSharedCheck_258_ == 0)
{
lean_object* v_unused_259_; lean_object* v_unused_260_; lean_object* v_unused_261_; 
v_unused_259_ = lean_ctor_get(v_l_236_, 4);
lean_dec(v_unused_259_);
v_unused_260_ = lean_ctor_get(v_l_236_, 3);
lean_dec(v_unused_260_);
v_unused_261_ = lean_ctor_get(v_l_236_, 0);
lean_dec(v_unused_261_);
v___x_246_ = v_l_236_;
v_isShared_247_ = v_isSharedCheck_258_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_v_244_);
lean_inc(v_k_243_);
lean_dec(v_l_236_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_258_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_248_; lean_object* v___x_250_; 
v___x_248_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_237_, 2);
if (v_isShared_247_ == 0)
{
lean_ctor_set(v___x_246_, 4, v_r_237_);
lean_ctor_set(v___x_246_, 3, v_r_237_);
lean_ctor_set(v___x_246_, 2, v_v_143_);
lean_ctor_set(v___x_246_, 1, v_k_142_);
lean_ctor_set(v___x_246_, 0, v___x_152_);
v___x_250_ = v___x_246_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v___x_152_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_257_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_257_, 3, v_r_237_);
lean_ctor_set(v_reuseFailAlloc_257_, 4, v_r_237_);
v___x_250_ = v_reuseFailAlloc_257_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
lean_object* v___x_252_; 
lean_inc(v_r_237_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 3, v_r_237_);
lean_ctor_set(v___x_241_, 0, v___x_152_);
v___x_252_ = v___x_241_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v___x_152_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_k_238_);
lean_ctor_set(v_reuseFailAlloc_256_, 2, v_v_239_);
lean_ctor_set(v_reuseFailAlloc_256_, 3, v_r_237_);
lean_ctor_set(v_reuseFailAlloc_256_, 4, v_r_237_);
v___x_252_ = v_reuseFailAlloc_256_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
lean_object* v___x_254_; 
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 4, v___x_252_);
lean_ctor_set(v___x_147_, 3, v___x_250_);
lean_ctor_set(v___x_147_, 2, v_v_244_);
lean_ctor_set(v___x_147_, 1, v_k_243_);
lean_ctor_set(v___x_147_, 0, v___x_248_);
v___x_254_ = v___x_147_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_248_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_k_243_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_v_244_);
lean_ctor_set(v_reuseFailAlloc_255_, 3, v___x_250_);
lean_ctor_set(v_reuseFailAlloc_255_, 4, v___x_252_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
}
}
}
else
{
lean_object* v_r_265_; 
v_r_265_ = lean_ctor_get(v_impl_151_, 4);
lean_inc(v_r_265_);
if (!lean_is_scalar(v_r_265_))
{
lean_object* v_k_266_; lean_object* v_v_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_278_; 
v_k_266_ = lean_ctor_get(v_impl_151_, 1);
v_v_267_ = lean_ctor_get(v_impl_151_, 2);
v_isSharedCheck_278_ = !lean_is_exclusive(v_impl_151_);
if (v_isSharedCheck_278_ == 0)
{
lean_object* v_unused_279_; lean_object* v_unused_280_; lean_object* v_unused_281_; 
v_unused_279_ = lean_ctor_get(v_impl_151_, 4);
lean_dec(v_unused_279_);
v_unused_280_ = lean_ctor_get(v_impl_151_, 3);
lean_dec(v_unused_280_);
v_unused_281_ = lean_ctor_get(v_impl_151_, 0);
lean_dec(v_unused_281_);
v___x_269_ = v_impl_151_;
v_isShared_270_ = v_isSharedCheck_278_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_v_267_);
lean_inc(v_k_266_);
lean_dec(v_impl_151_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_278_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_271_; lean_object* v___x_273_; 
v___x_271_ = lean_unsigned_to_nat(3u);
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 4, v_l_236_);
lean_ctor_set(v___x_269_, 2, v_v_143_);
lean_ctor_set(v___x_269_, 1, v_k_142_);
lean_ctor_set(v___x_269_, 0, v___x_152_);
v___x_273_ = v___x_269_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_152_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_277_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_277_, 3, v_l_236_);
lean_ctor_set(v_reuseFailAlloc_277_, 4, v_l_236_);
v___x_273_ = v_reuseFailAlloc_277_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
lean_object* v___x_275_; 
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 4, v_r_265_);
lean_ctor_set(v___x_147_, 3, v___x_273_);
lean_ctor_set(v___x_147_, 2, v_v_267_);
lean_ctor_set(v___x_147_, 1, v_k_266_);
lean_ctor_set(v___x_147_, 0, v___x_271_);
v___x_275_ = v___x_147_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v___x_271_);
lean_ctor_set(v_reuseFailAlloc_276_, 1, v_k_266_);
lean_ctor_set(v_reuseFailAlloc_276_, 2, v_v_267_);
lean_ctor_set(v_reuseFailAlloc_276_, 3, v___x_273_);
lean_ctor_set(v_reuseFailAlloc_276_, 4, v_r_265_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
}
else
{
lean_object* v___x_282_; lean_object* v___x_284_; 
v___x_282_ = lean_unsigned_to_nat(2u);
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 4, v_impl_151_);
lean_ctor_set(v___x_147_, 3, v_r_265_);
lean_ctor_set(v___x_147_, 0, v___x_282_);
v___x_284_ = v___x_147_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_282_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_285_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_285_, 3, v_r_265_);
lean_ctor_set(v_reuseFailAlloc_285_, 4, v_impl_151_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
}
}
}
else
{
lean_object* v___x_287_; 
lean_dec(v_v_143_);
lean_dec(v_k_142_);
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 2, v_v_139_);
lean_ctor_set(v___x_147_, 1, v_k_138_);
v___x_287_ = v___x_147_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v_size_141_);
lean_ctor_set(v_reuseFailAlloc_288_, 1, v_k_138_);
lean_ctor_set(v_reuseFailAlloc_288_, 2, v_v_139_);
lean_ctor_set(v_reuseFailAlloc_288_, 3, v_l_144_);
lean_ctor_set(v_reuseFailAlloc_288_, 4, v_r_145_);
v___x_287_ = v_reuseFailAlloc_288_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
return v___x_287_;
}
}
}
else
{
lean_object* v_impl_289_; lean_object* v___x_290_; 
lean_dec(v_size_141_);
v_impl_289_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(v_k_138_, v_v_139_, v_l_144_);
v___x_290_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_145_))
{
lean_object* v_size_291_; lean_object* v_size_292_; lean_object* v_k_293_; lean_object* v_v_294_; lean_object* v_l_295_; lean_object* v_r_296_; lean_object* v___x_297_; lean_object* v___x_298_; uint8_t v___x_299_; 
v_size_291_ = lean_ctor_get(v_r_145_, 0);
v_size_292_ = lean_ctor_get(v_impl_289_, 0);
v_k_293_ = lean_ctor_get(v_impl_289_, 1);
v_v_294_ = lean_ctor_get(v_impl_289_, 2);
v_l_295_ = lean_ctor_get(v_impl_289_, 3);
v_r_296_ = lean_ctor_get(v_impl_289_, 4);
lean_inc(v_r_296_);
v___x_297_ = lean_unsigned_to_nat(3u);
v___x_298_ = lean_nat_mul(v___x_297_, v_size_291_);
v___x_299_ = lean_nat_dec_lt(v___x_298_, v_size_292_);
lean_dec(v___x_298_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_303_; 
lean_dec(v_r_296_);
v___x_300_ = lean_nat_add(v___x_290_, v_size_292_);
v___x_301_ = lean_nat_add(v___x_300_, v_size_291_);
lean_dec(v___x_300_);
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 3, v_impl_289_);
lean_ctor_set(v___x_147_, 0, v___x_301_);
v___x_303_ = v___x_147_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v___x_301_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_304_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_304_, 3, v_impl_289_);
lean_ctor_set(v_reuseFailAlloc_304_, 4, v_r_145_);
v___x_303_ = v_reuseFailAlloc_304_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
return v___x_303_;
}
}
else
{
lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_370_; 
lean_inc(v_l_295_);
lean_inc(v_v_294_);
lean_inc(v_k_293_);
lean_inc(v_size_292_);
v_isSharedCheck_370_ = !lean_is_exclusive(v_impl_289_);
if (v_isSharedCheck_370_ == 0)
{
lean_object* v_unused_371_; lean_object* v_unused_372_; lean_object* v_unused_373_; lean_object* v_unused_374_; lean_object* v_unused_375_; 
v_unused_371_ = lean_ctor_get(v_impl_289_, 4);
lean_dec(v_unused_371_);
v_unused_372_ = lean_ctor_get(v_impl_289_, 3);
lean_dec(v_unused_372_);
v_unused_373_ = lean_ctor_get(v_impl_289_, 2);
lean_dec(v_unused_373_);
v_unused_374_ = lean_ctor_get(v_impl_289_, 1);
lean_dec(v_unused_374_);
v_unused_375_ = lean_ctor_get(v_impl_289_, 0);
lean_dec(v_unused_375_);
v___x_306_ = v_impl_289_;
v_isShared_307_ = v_isSharedCheck_370_;
goto v_resetjp_305_;
}
else
{
lean_dec(v_impl_289_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_370_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v_size_308_; lean_object* v_size_309_; lean_object* v_k_310_; lean_object* v_v_311_; lean_object* v_l_312_; lean_object* v_r_313_; lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v_size_308_ = lean_ctor_get(v_l_295_, 0);
v_size_309_ = lean_ctor_get(v_r_296_, 0);
v_k_310_ = lean_ctor_get(v_r_296_, 1);
v_v_311_ = lean_ctor_get(v_r_296_, 2);
v_l_312_ = lean_ctor_get(v_r_296_, 3);
v_r_313_ = lean_ctor_get(v_r_296_, 4);
v___x_314_ = lean_unsigned_to_nat(2u);
v___x_315_ = lean_nat_mul(v___x_314_, v_size_308_);
v___x_316_ = lean_nat_dec_lt(v_size_309_, v___x_315_);
lean_dec(v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_345_; 
lean_inc(v_r_313_);
lean_inc(v_l_312_);
lean_inc(v_v_311_);
lean_inc(v_k_310_);
v_isSharedCheck_345_ = !lean_is_exclusive(v_r_296_);
if (v_isSharedCheck_345_ == 0)
{
lean_object* v_unused_346_; lean_object* v_unused_347_; lean_object* v_unused_348_; lean_object* v_unused_349_; lean_object* v_unused_350_; 
v_unused_346_ = lean_ctor_get(v_r_296_, 4);
lean_dec(v_unused_346_);
v_unused_347_ = lean_ctor_get(v_r_296_, 3);
lean_dec(v_unused_347_);
v_unused_348_ = lean_ctor_get(v_r_296_, 2);
lean_dec(v_unused_348_);
v_unused_349_ = lean_ctor_get(v_r_296_, 1);
lean_dec(v_unused_349_);
v_unused_350_ = lean_ctor_get(v_r_296_, 0);
lean_dec(v_unused_350_);
v___x_318_ = v_r_296_;
v_isShared_319_ = v_isSharedCheck_345_;
goto v_resetjp_317_;
}
else
{
lean_dec(v_r_296_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_345_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___y_323_; lean_object* v___y_324_; lean_object* v___y_325_; lean_object* v___x_333_; lean_object* v___y_335_; 
v___x_320_ = lean_nat_add(v___x_290_, v_size_292_);
lean_dec(v_size_292_);
v___x_321_ = lean_nat_add(v___x_320_, v_size_291_);
lean_dec(v___x_320_);
v___x_333_ = lean_nat_add(v___x_290_, v_size_308_);
if (!lean_is_scalar(v_l_312_))
{
lean_object* v_size_343_; 
v_size_343_ = lean_ctor_get(v_l_312_, 0);
lean_inc(v_size_343_);
v___y_335_ = v_size_343_;
goto v___jp_334_;
}
else
{
lean_object* v___x_344_; 
v___x_344_ = lean_unsigned_to_nat(0u);
v___y_335_ = v___x_344_;
goto v___jp_334_;
}
v___jp_322_:
{
lean_object* v___x_326_; lean_object* v___x_328_; 
v___x_326_ = lean_nat_add(v___y_323_, v___y_325_);
lean_dec(v___y_325_);
lean_dec(v___y_323_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 4, v_r_145_);
lean_ctor_set(v___x_318_, 3, v_r_313_);
lean_ctor_set(v___x_318_, 2, v_v_143_);
lean_ctor_set(v___x_318_, 1, v_k_142_);
lean_ctor_set(v___x_318_, 0, v___x_326_);
v___x_328_ = v___x_318_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v___x_326_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_332_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_332_, 3, v_r_313_);
lean_ctor_set(v_reuseFailAlloc_332_, 4, v_r_145_);
v___x_328_ = v_reuseFailAlloc_332_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
lean_object* v___x_330_; 
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 4, v___x_328_);
lean_ctor_set(v___x_306_, 3, v___y_324_);
lean_ctor_set(v___x_306_, 2, v_v_311_);
lean_ctor_set(v___x_306_, 1, v_k_310_);
lean_ctor_set(v___x_306_, 0, v___x_321_);
v___x_330_ = v___x_306_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v___x_321_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v_k_310_);
lean_ctor_set(v_reuseFailAlloc_331_, 2, v_v_311_);
lean_ctor_set(v_reuseFailAlloc_331_, 3, v___y_324_);
lean_ctor_set(v_reuseFailAlloc_331_, 4, v___x_328_);
v___x_330_ = v_reuseFailAlloc_331_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
return v___x_330_;
}
}
}
v___jp_334_:
{
lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_336_ = lean_nat_add(v___x_333_, v___y_335_);
lean_dec(v___y_335_);
lean_dec(v___x_333_);
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 4, v_l_312_);
lean_ctor_set(v___x_147_, 3, v_l_295_);
lean_ctor_set(v___x_147_, 2, v_v_294_);
lean_ctor_set(v___x_147_, 1, v_k_293_);
lean_ctor_set(v___x_147_, 0, v___x_336_);
v___x_338_ = v___x_147_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_336_);
lean_ctor_set(v_reuseFailAlloc_342_, 1, v_k_293_);
lean_ctor_set(v_reuseFailAlloc_342_, 2, v_v_294_);
lean_ctor_set(v_reuseFailAlloc_342_, 3, v_l_295_);
lean_ctor_set(v_reuseFailAlloc_342_, 4, v_l_312_);
v___x_338_ = v_reuseFailAlloc_342_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v___x_339_; 
v___x_339_ = lean_nat_add(v___x_290_, v_size_291_);
if (!lean_is_scalar(v_r_313_))
{
lean_object* v_size_340_; 
v_size_340_ = lean_ctor_get(v_r_313_, 0);
lean_inc(v_size_340_);
v___y_323_ = v___x_339_;
v___y_324_ = v___x_338_;
v___y_325_ = v_size_340_;
goto v___jp_322_;
}
else
{
lean_object* v___x_341_; 
v___x_341_ = lean_unsigned_to_nat(0u);
v___y_323_ = v___x_339_;
v___y_324_ = v___x_338_;
v___y_325_ = v___x_341_;
goto v___jp_322_;
}
}
}
}
}
else
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_356_; 
lean_del_object(v___x_147_);
v___x_351_ = lean_nat_add(v___x_290_, v_size_292_);
lean_dec(v_size_292_);
v___x_352_ = lean_nat_add(v___x_351_, v_size_291_);
lean_dec(v___x_351_);
v___x_353_ = lean_nat_add(v___x_290_, v_size_291_);
v___x_354_ = lean_nat_add(v___x_353_, v_size_309_);
lean_dec(v___x_353_);
lean_inc_ref(v_r_145_);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 4, v_r_145_);
lean_ctor_set(v___x_306_, 3, v_r_296_);
lean_ctor_set(v___x_306_, 2, v_v_143_);
lean_ctor_set(v___x_306_, 1, v_k_142_);
lean_ctor_set(v___x_306_, 0, v___x_354_);
v___x_356_ = v___x_306_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v___x_354_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_369_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_369_, 3, v_r_296_);
lean_ctor_set(v_reuseFailAlloc_369_, 4, v_r_145_);
v___x_356_ = v_reuseFailAlloc_369_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
lean_object* v___x_358_; uint8_t v_isShared_359_; uint8_t v_isSharedCheck_363_; 
v_isSharedCheck_363_ = !lean_is_exclusive(v_r_145_);
if (v_isSharedCheck_363_ == 0)
{
lean_object* v_unused_364_; lean_object* v_unused_365_; lean_object* v_unused_366_; lean_object* v_unused_367_; lean_object* v_unused_368_; 
v_unused_364_ = lean_ctor_get(v_r_145_, 4);
lean_dec(v_unused_364_);
v_unused_365_ = lean_ctor_get(v_r_145_, 3);
lean_dec(v_unused_365_);
v_unused_366_ = lean_ctor_get(v_r_145_, 2);
lean_dec(v_unused_366_);
v_unused_367_ = lean_ctor_get(v_r_145_, 1);
lean_dec(v_unused_367_);
v_unused_368_ = lean_ctor_get(v_r_145_, 0);
lean_dec(v_unused_368_);
v___x_358_ = v_r_145_;
v_isShared_359_ = v_isSharedCheck_363_;
goto v_resetjp_357_;
}
else
{
lean_dec(v_r_145_);
v___x_358_ = lean_box(0);
v_isShared_359_ = v_isSharedCheck_363_;
goto v_resetjp_357_;
}
v_resetjp_357_:
{
lean_object* v___x_361_; 
if (v_isShared_359_ == 0)
{
lean_ctor_set(v___x_358_, 4, v___x_356_);
lean_ctor_set(v___x_358_, 3, v_l_295_);
lean_ctor_set(v___x_358_, 2, v_v_294_);
lean_ctor_set(v___x_358_, 1, v_k_293_);
lean_ctor_set(v___x_358_, 0, v___x_352_);
v___x_361_ = v___x_358_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_352_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_k_293_);
lean_ctor_set(v_reuseFailAlloc_362_, 2, v_v_294_);
lean_ctor_set(v_reuseFailAlloc_362_, 3, v_l_295_);
lean_ctor_set(v_reuseFailAlloc_362_, 4, v___x_356_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_376_; 
v_l_376_ = lean_ctor_get(v_impl_289_, 3);
if (!lean_is_scalar(v_l_376_))
{
lean_object* v_r_377_; lean_object* v_k_378_; lean_object* v_v_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_390_; 
lean_inc_ref(v_l_376_);
v_r_377_ = lean_ctor_get(v_impl_289_, 4);
v_k_378_ = lean_ctor_get(v_impl_289_, 1);
v_v_379_ = lean_ctor_get(v_impl_289_, 2);
v_isSharedCheck_390_ = !lean_is_exclusive(v_impl_289_);
if (v_isSharedCheck_390_ == 0)
{
lean_object* v_unused_391_; lean_object* v_unused_392_; 
v_unused_391_ = lean_ctor_get(v_impl_289_, 3);
lean_dec(v_unused_391_);
v_unused_392_ = lean_ctor_get(v_impl_289_, 0);
lean_dec(v_unused_392_);
v___x_381_ = v_impl_289_;
v_isShared_382_ = v_isSharedCheck_390_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_r_377_);
lean_inc(v_v_379_);
lean_inc(v_k_378_);
lean_dec(v_impl_289_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_390_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_383_; lean_object* v___x_385_; 
v___x_383_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_377_);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 3, v_r_377_);
lean_ctor_set(v___x_381_, 2, v_v_143_);
lean_ctor_set(v___x_381_, 1, v_k_142_);
lean_ctor_set(v___x_381_, 0, v___x_290_);
v___x_385_ = v___x_381_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v___x_290_);
lean_ctor_set(v_reuseFailAlloc_389_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_389_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_389_, 3, v_r_377_);
lean_ctor_set(v_reuseFailAlloc_389_, 4, v_r_377_);
v___x_385_ = v_reuseFailAlloc_389_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
lean_object* v___x_387_; 
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 4, v___x_385_);
lean_ctor_set(v___x_147_, 3, v_l_376_);
lean_ctor_set(v___x_147_, 2, v_v_379_);
lean_ctor_set(v___x_147_, 1, v_k_378_);
lean_ctor_set(v___x_147_, 0, v___x_383_);
v___x_387_ = v___x_147_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_383_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_k_378_);
lean_ctor_set(v_reuseFailAlloc_388_, 2, v_v_379_);
lean_ctor_set(v_reuseFailAlloc_388_, 3, v_l_376_);
lean_ctor_set(v_reuseFailAlloc_388_, 4, v___x_385_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
}
else
{
lean_object* v_r_393_; 
v_r_393_ = lean_ctor_get(v_impl_289_, 4);
lean_inc(v_r_393_);
if (!lean_is_scalar(v_r_393_))
{
lean_object* v_k_394_; lean_object* v_v_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_418_; 
lean_inc(v_l_376_);
v_k_394_ = lean_ctor_get(v_impl_289_, 1);
v_v_395_ = lean_ctor_get(v_impl_289_, 2);
v_isSharedCheck_418_ = !lean_is_exclusive(v_impl_289_);
if (v_isSharedCheck_418_ == 0)
{
lean_object* v_unused_419_; lean_object* v_unused_420_; lean_object* v_unused_421_; 
v_unused_419_ = lean_ctor_get(v_impl_289_, 4);
lean_dec(v_unused_419_);
v_unused_420_ = lean_ctor_get(v_impl_289_, 3);
lean_dec(v_unused_420_);
v_unused_421_ = lean_ctor_get(v_impl_289_, 0);
lean_dec(v_unused_421_);
v___x_397_ = v_impl_289_;
v_isShared_398_ = v_isSharedCheck_418_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_v_395_);
lean_inc(v_k_394_);
lean_dec(v_impl_289_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_418_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v_k_399_; lean_object* v_v_400_; lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_414_; 
v_k_399_ = lean_ctor_get(v_r_393_, 1);
v_v_400_ = lean_ctor_get(v_r_393_, 2);
v_isSharedCheck_414_ = !lean_is_exclusive(v_r_393_);
if (v_isSharedCheck_414_ == 0)
{
lean_object* v_unused_415_; lean_object* v_unused_416_; lean_object* v_unused_417_; 
v_unused_415_ = lean_ctor_get(v_r_393_, 4);
lean_dec(v_unused_415_);
v_unused_416_ = lean_ctor_get(v_r_393_, 3);
lean_dec(v_unused_416_);
v_unused_417_ = lean_ctor_get(v_r_393_, 0);
lean_dec(v_unused_417_);
v___x_402_ = v_r_393_;
v_isShared_403_ = v_isSharedCheck_414_;
goto v_resetjp_401_;
}
else
{
lean_inc(v_v_400_);
lean_inc(v_k_399_);
lean_dec(v_r_393_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_414_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
lean_object* v___x_404_; lean_object* v___x_406_; 
v___x_404_ = lean_unsigned_to_nat(3u);
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 4, v_l_376_);
lean_ctor_set(v___x_402_, 3, v_l_376_);
lean_ctor_set(v___x_402_, 2, v_v_395_);
lean_ctor_set(v___x_402_, 1, v_k_394_);
lean_ctor_set(v___x_402_, 0, v___x_290_);
v___x_406_ = v___x_402_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v___x_290_);
lean_ctor_set(v_reuseFailAlloc_413_, 1, v_k_394_);
lean_ctor_set(v_reuseFailAlloc_413_, 2, v_v_395_);
lean_ctor_set(v_reuseFailAlloc_413_, 3, v_l_376_);
lean_ctor_set(v_reuseFailAlloc_413_, 4, v_l_376_);
v___x_406_ = v_reuseFailAlloc_413_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
lean_object* v___x_408_; 
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 4, v_l_376_);
lean_ctor_set(v___x_397_, 2, v_v_143_);
lean_ctor_set(v___x_397_, 1, v_k_142_);
lean_ctor_set(v___x_397_, 0, v___x_290_);
v___x_408_ = v___x_397_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v___x_290_);
lean_ctor_set(v_reuseFailAlloc_412_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_412_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_412_, 3, v_l_376_);
lean_ctor_set(v_reuseFailAlloc_412_, 4, v_l_376_);
v___x_408_ = v_reuseFailAlloc_412_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
lean_object* v___x_410_; 
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 4, v___x_408_);
lean_ctor_set(v___x_147_, 3, v___x_406_);
lean_ctor_set(v___x_147_, 2, v_v_400_);
lean_ctor_set(v___x_147_, 1, v_k_399_);
lean_ctor_set(v___x_147_, 0, v___x_404_);
v___x_410_ = v___x_147_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v___x_404_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v_k_399_);
lean_ctor_set(v_reuseFailAlloc_411_, 2, v_v_400_);
lean_ctor_set(v_reuseFailAlloc_411_, 3, v___x_406_);
lean_ctor_set(v_reuseFailAlloc_411_, 4, v___x_408_);
v___x_410_ = v_reuseFailAlloc_411_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
return v___x_410_;
}
}
}
}
}
}
else
{
lean_object* v___x_422_; lean_object* v___x_424_; 
v___x_422_ = lean_unsigned_to_nat(2u);
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 4, v_r_393_);
lean_ctor_set(v___x_147_, 3, v_impl_289_);
lean_ctor_set(v___x_147_, 0, v___x_422_);
v___x_424_ = v___x_147_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v___x_422_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_k_142_);
lean_ctor_set(v_reuseFailAlloc_425_, 2, v_v_143_);
lean_ctor_set(v_reuseFailAlloc_425_, 3, v_impl_289_);
lean_ctor_set(v_reuseFailAlloc_425_, 4, v_r_393_);
v___x_424_ = v_reuseFailAlloc_425_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
return v___x_424_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = lean_unsigned_to_nat(1u);
v___x_428_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_428_, 0, v___x_427_);
lean_ctor_set(v___x_428_, 1, v_k_138_);
lean_ctor_set(v___x_428_, 2, v_v_139_);
lean_ctor_set(v___x_428_, 3, v_t_140_);
lean_ctor_set(v___x_428_, 4, v_t_140_);
return v___x_428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markVar(lean_object* v_x_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_foundJPs_438_; lean_object* v___y_439_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___y_446_; lean_object* v___x_453_; lean_object* v_foundVars_454_; uint8_t v___x_455_; 
v___x_453_ = lean_st_ref_get(v_a_433_);
v_foundVars_454_ = lean_ctor_get(v___x_453_, 0);
lean_inc(v_foundVars_454_);
lean_dec(v___x_453_);
v___x_455_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_x_431_, v_foundVars_454_);
lean_dec(v_foundVars_454_);
if (v___x_455_ == 0)
{
v___y_446_ = v_a_433_;
goto v___jp_445_;
}
else
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_456_ = ((lean_object*)(l_Lean_IR_Checker_markVar___closed__0));
v___x_457_ = l_Nat_reprFast(v_x_431_);
lean_dec(v_x_431_);
v___x_458_ = lean_string_append(v___x_456_, v___x_457_);
lean_dec_ref(v___x_457_);
v___x_459_ = ((lean_object*)(l_Lean_IR_Checker_markVar___closed__1));
v___x_460_ = lean_string_append(v___x_458_, v___x_459_);
v___x_461_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_460_, v_a_432_, v_a_433_, v_a_434_, v_a_435_);
return v___x_461_;
}
v___jp_437_:
{
lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_442_, 0, v___y_441_);
lean_ctor_set(v___x_442_, 1, v_foundJPs_438_);
v___x_443_ = lean_st_ref_put(v___y_439_, v___x_442_);
v___x_444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_444_, 0, v___y_440_);
return v___x_444_;
}
v___jp_445_:
{
lean_object* v___x_447_; lean_object* v_foundVars_448_; lean_object* v_foundJPs_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_447_ = lean_st_ref_take(v___y_446_);
v_foundVars_448_ = lean_ctor_get(v___x_447_, 0);
lean_inc(v_foundVars_448_);
v_foundJPs_449_ = lean_ctor_get(v___x_447_, 1);
lean_inc(v_foundJPs_449_);
lean_dec(v___x_447_);
v___x_450_ = lean_box(0);
v___x_451_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_x_431_, v_foundVars_448_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; 
v___x_452_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(v_x_431_, v___x_450_, v_foundVars_448_);
v_foundJPs_438_ = v_foundJPs_449_;
v___y_439_ = v___y_446_;
v___y_440_ = v___x_450_;
v___y_441_ = v___x_452_;
goto v___jp_437_;
}
else
{
lean_dec(v_x_431_);
v_foundJPs_438_ = v_foundJPs_449_;
v___y_439_ = v___y_446_;
v___y_440_ = v___x_450_;
v___y_441_ = v_foundVars_448_;
goto v___jp_437_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markVar___boxed(lean_object* v_x_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l_Lean_IR_Checker_markVar(v_x_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_);
lean_dec(v_a_466_);
lean_dec_ref(v_a_465_);
lean_dec(v_a_464_);
lean_dec_ref(v_a_463_);
return v_res_468_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0(lean_object* v_00_u03b2_469_, lean_object* v_k_470_, lean_object* v_t_471_){
_start:
{
uint8_t v___x_472_; 
v___x_472_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_k_470_, v_t_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___boxed(lean_object* v_00_u03b2_473_, lean_object* v_k_474_, lean_object* v_t_475_){
_start:
{
uint8_t v_res_476_; lean_object* v_r_477_; 
v_res_476_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0(v_00_u03b2_473_, v_k_474_, v_t_475_);
lean_dec(v_t_475_);
lean_dec(v_k_474_);
v_r_477_ = lean_box(v_res_476_);
return v_r_477_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1(lean_object* v_00_u03b2_478_, lean_object* v_k_479_, lean_object* v_v_480_, lean_object* v_t_481_, lean_object* v_hl_482_){
_start:
{
lean_object* v___x_483_; 
v___x_483_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(v_k_479_, v_v_480_, v_t_481_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markJP(lean_object* v_j_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_){
_start:
{
lean_object* v___y_492_; lean_object* v___y_493_; lean_object* v___y_494_; lean_object* v___y_495_; lean_object* v___y_500_; lean_object* v___x_507_; lean_object* v_foundJPs_508_; uint8_t v___x_509_; 
v___x_507_ = lean_st_ref_get(v_a_487_);
v_foundJPs_508_ = lean_ctor_get(v___x_507_, 1);
lean_inc(v_foundJPs_508_);
lean_dec(v___x_507_);
v___x_509_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_j_485_, v_foundJPs_508_);
lean_dec(v_foundJPs_508_);
if (v___x_509_ == 0)
{
v___y_500_ = v_a_487_;
goto v___jp_499_;
}
else
{
lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_510_ = ((lean_object*)(l_Lean_IR_Checker_markJP___closed__0));
v___x_511_ = l_Nat_reprFast(v_j_485_);
lean_dec(v_j_485_);
v___x_512_ = lean_string_append(v___x_510_, v___x_511_);
lean_dec_ref(v___x_511_);
v___x_513_ = ((lean_object*)(l_Lean_IR_Checker_markVar___closed__1));
v___x_514_ = lean_string_append(v___x_512_, v___x_513_);
v___x_515_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_514_, v_a_486_, v_a_487_, v_a_488_, v_a_489_);
return v___x_515_;
}
v___jp_491_:
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_496_, 0, v___y_492_);
lean_ctor_set(v___x_496_, 1, v___y_495_);
v___x_497_ = lean_st_ref_put(v___y_494_, v___x_496_);
v___x_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_498_, 0, v___y_493_);
return v___x_498_;
}
v___jp_499_:
{
lean_object* v___x_501_; lean_object* v_foundVars_502_; lean_object* v_foundJPs_503_; lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_501_ = lean_st_ref_take(v___y_500_);
v_foundVars_502_ = lean_ctor_get(v___x_501_, 0);
lean_inc(v_foundVars_502_);
v_foundJPs_503_ = lean_ctor_get(v___x_501_, 1);
lean_inc(v_foundJPs_503_);
lean_dec(v___x_501_);
v___x_504_ = lean_box(0);
v___x_505_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_Checker_markVar_spec__0___redArg(v_j_485_, v_foundJPs_503_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; 
v___x_506_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_Checker_markVar_spec__1___redArg(v_j_485_, v___x_504_, v_foundJPs_503_);
v___y_492_ = v_foundVars_502_;
v___y_493_ = v___x_504_;
v___y_494_ = v___y_500_;
v___y_495_ = v___x_506_;
goto v___jp_491_;
}
else
{
lean_dec(v_j_485_);
v___y_492_ = v_foundVars_502_;
v___y_493_ = v___x_504_;
v___y_494_ = v___y_500_;
v___y_495_ = v_foundJPs_503_;
goto v___jp_491_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_markJP___boxed(lean_object* v_j_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_Lean_IR_Checker_markJP(v_j_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_523_, lean_object* v_vals_524_, lean_object* v_k_525_, lean_object* v_miss_526_, size_t v_i_527_){
_start:
{
size_t v___x_528_; uint8_t v___x_529_; 
v___x_528_ = lean_array_size(v_keys_523_);
v___x_529_ = lean_usize_dec_lt(v_i_527_, v___x_528_);
if (v___x_529_ == 0)
{
lean_inc(v_miss_526_);
return v_miss_526_;
}
else
{
lean_object* v_key_530_; uint8_t v___x_531_; 
v_key_530_ = lean_array_uget_borrowed(v_keys_523_, v_i_527_);
v___x_531_ = lean_name_eq(v_k_525_, v_key_530_);
if (v___x_531_ == 0)
{
size_t v___x_532_; size_t v___x_533_; 
v___x_532_ = ((size_t)1ULL);
v___x_533_ = lean_usize_add(v_i_527_, v___x_532_);
v_i_527_ = v___x_533_;
goto _start;
}
else
{
lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_535_ = lean_array_uget_borrowed(v_vals_524_, v_i_527_);
lean_inc(v___x_535_);
v___x_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_536_, 0, v___x_535_);
return v___x_536_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_537_, lean_object* v_vals_538_, lean_object* v_k_539_, lean_object* v_miss_540_, lean_object* v_i_541_){
_start:
{
size_t v_i_boxed_542_; lean_object* v_res_543_; 
v_i_boxed_542_ = lean_unbox_usize(v_i_541_);
lean_dec(v_i_541_);
v_res_543_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg(v_keys_537_, v_vals_538_, v_k_539_, v_miss_540_, v_i_boxed_542_);
lean_dec(v_miss_540_);
lean_dec(v_k_539_);
lean_dec_ref(v_vals_538_);
lean_dec_ref(v_keys_537_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg(lean_object* v_x_544_, size_t v_x_545_, lean_object* v_x_546_){
_start:
{
if (lean_ptr_tag(v_x_544_) == 0)
{
lean_object* v_es_547_; lean_object* v___x_548_; size_t v___x_549_; size_t v___x_550_; lean_object* v_j_551_; lean_object* v___x_552_; 
v_es_547_ = lean_ctor_get(v_x_544_, 0);
v___x_548_ = lean_box(2);
v___x_549_ = ((size_t)31ULL);
v___x_550_ = lean_usize_land(v_x_545_, v___x_549_);
v_j_551_ = lean_usize_to_nat(v___x_550_);
v___x_552_ = lean_array_get_borrowed(v___x_548_, v_es_547_, v_j_551_);
lean_dec(v_j_551_);
switch(lean_obj_tag(v___x_552_))
{
case 0:
{
lean_object* v_key_553_; lean_object* v_val_554_; uint8_t v___x_555_; 
v_key_553_ = lean_ctor_get(v___x_552_, 0);
v_val_554_ = lean_ctor_get(v___x_552_, 1);
v___x_555_ = lean_name_eq(v_x_546_, v_key_553_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; 
v___x_556_ = lean_box(0);
return v___x_556_;
}
else
{
lean_object* v___x_557_; 
lean_inc(v_val_554_);
v___x_557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_557_, 0, v_val_554_);
return v___x_557_;
}
}
case 1:
{
lean_object* v_node_558_; size_t v___x_559_; size_t v___x_560_; 
v_node_558_ = lean_ctor_get(v___x_552_, 0);
v___x_559_ = ((size_t)5ULL);
v___x_560_ = lean_usize_shift_right(v_x_545_, v___x_559_);
v_x_544_ = v_node_558_;
v_x_545_ = v___x_560_;
goto _start;
}
case 2:
{
lean_object* v___x_562_; 
v___x_562_ = lean_box(0);
return v___x_562_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_563_; lean_object* v_vs_564_; lean_object* v___x_565_; size_t v_i_566_; lean_object* v___x_567_; 
v_ks_563_ = lean_ctor_get(v_x_544_, 0);
v_vs_564_ = lean_ctor_get(v_x_544_, 1);
v___x_565_ = lean_box(0);
v_i_566_ = ((size_t)0ULL);
v___x_567_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg(v_ks_563_, v_vs_564_, v_x_546_, v___x_565_, v_i_566_);
return v___x_567_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg___boxed(lean_object* v_x_568_, lean_object* v_x_569_, lean_object* v_x_570_){
_start:
{
size_t v_x_943__boxed_571_; lean_object* v_res_572_; 
v_x_943__boxed_571_ = lean_unbox_usize(v_x_569_);
lean_dec(v_x_569_);
v_res_572_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg(v_x_568_, v_x_943__boxed_571_, v_x_570_);
lean_dec(v_x_570_);
lean_dec_ref(v_x_568_);
return v_res_572_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg(lean_object* v_x_573_, lean_object* v_x_574_){
_start:
{
uint64_t v___y_576_; 
if (lean_obj_tag(v_x_574_) == 0)
{
uint64_t v___x_579_; 
v___x_579_ = 1723ULL;
v___y_576_ = v___x_579_;
goto v___jp_575_;
}
else
{
uint64_t v_hash_580_; 
v_hash_580_ = lean_ctor_get_uint64(v_x_574_, sizeof(void*)*2);
v___y_576_ = v_hash_580_;
goto v___jp_575_;
}
v___jp_575_:
{
size_t v___x_577_; lean_object* v___x_578_; 
v___x_577_ = lean_uint64_to_usize(v___y_576_);
v___x_578_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg(v_x_573_, v___x_577_, v_x_574_);
return v___x_578_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg___boxed(lean_object* v_x_581_, lean_object* v_x_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg(v_x_581_, v_x_582_);
lean_dec(v_x_582_);
lean_dec_ref(v_x_581_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getDecl(lean_object* v_c_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_){
_start:
{
lean_object* v___x_592_; lean_object* v_decls_593_; lean_object* v___x_594_; 
v___x_592_ = lean_st_ref_get(v_a_590_);
v_decls_593_ = lean_ctor_get(v_a_587_, 2);
v___x_594_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg(v_decls_593_, v_c_586_);
if (!lean_is_scalar(v___x_594_))
{
lean_object* v_val_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_619_; 
lean_dec(v___x_592_);
lean_dec(v_c_586_);
v_val_612_ = lean_ctor_get(v___x_594_, 0);
v_isSharedCheck_619_ = !lean_is_exclusive(v___x_594_);
if (v_isSharedCheck_619_ == 0)
{
v___x_614_ = v___x_594_;
v_isShared_615_ = v_isSharedCheck_619_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_val_612_);
lean_dec(v___x_594_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_619_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v___x_617_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set_tag(v___x_614_, 0);
v___x_617_ = v___x_614_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_val_612_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
}
else
{
lean_object* v_env_595_; lean_object* v___x_596_; 
v_env_595_ = lean_ctor_get(v___x_592_, 0);
lean_inc_ref(v_env_595_);
lean_dec(v___x_592_);
v___x_596_ = l_Lean_IR_findEnvDecl(v_env_595_, v_c_586_);
lean_dec_ref(v_env_595_);
if (!lean_is_scalar(v___x_596_))
{
lean_object* v_val_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_611_; 
lean_dec(v_c_586_);
v_val_604_ = lean_ctor_get(v___x_596_, 0);
v_isSharedCheck_611_ = !lean_is_exclusive(v___x_596_);
if (v_isSharedCheck_611_ == 0)
{
v___x_606_ = v___x_596_;
v_isShared_607_ = v_isSharedCheck_611_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_val_604_);
lean_dec(v___x_596_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_611_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_609_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set_tag(v___x_606_, 0);
v___x_609_ = v___x_606_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_val_604_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
else
{
lean_object* v___x_597_; uint8_t v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_597_ = ((lean_object*)(l_Lean_IR_Checker_getDecl___closed__0));
v___x_598_ = 1;
v___x_599_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_586_, v___x_598_);
v___x_600_ = lean_string_append(v___x_597_, v___x_599_);
lean_dec_ref(v___x_599_);
v___x_601_ = ((lean_object*)(l_Lean_IR_Checker_getDecl___closed__1));
v___x_602_ = lean_string_append(v___x_600_, v___x_601_);
v___x_603_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_602_, v_a_587_, v_a_588_, v_a_589_, v_a_590_);
return v___x_603_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getDecl___boxed(lean_object* v_c_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_){
_start:
{
lean_object* v_res_626_; 
v_res_626_ = l_Lean_IR_Checker_getDecl(v_c_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_);
lean_dec(v_a_624_);
lean_dec_ref(v_a_623_);
lean_dec(v_a_622_);
lean_dec_ref(v_a_621_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0(lean_object* v_00_u03b2_627_, lean_object* v_x_628_, lean_object* v_x_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___redArg(v_x_628_, v_x_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0___boxed(lean_object* v_00_u03b2_631_, lean_object* v_x_632_, lean_object* v_x_633_){
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0(v_00_u03b2_631_, v_x_632_, v_x_633_);
lean_dec(v_x_633_);
lean_dec_ref(v_x_632_);
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0(lean_object* v_00_u03b2_635_, lean_object* v_x_636_, size_t v_x_637_, lean_object* v_x_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___redArg(v_x_636_, v_x_637_, v_x_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_640_, lean_object* v_x_641_, lean_object* v_x_642_, lean_object* v_x_643_){
_start:
{
size_t v_x_1075__boxed_644_; lean_object* v_res_645_; 
v_x_1075__boxed_644_ = lean_unbox_usize(v_x_642_);
lean_dec(v_x_642_);
v_res_645_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0(v_00_u03b2_640_, v_x_641_, v_x_1075__boxed_644_, v_x_643_);
lean_dec(v_x_643_);
lean_dec_ref(v_x_641_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_646_, lean_object* v_keys_647_, lean_object* v_vals_648_, lean_object* v_heq_649_, lean_object* v_k_650_, lean_object* v_miss_651_, size_t v_i_652_){
_start:
{
lean_object* v___x_653_; 
v___x_653_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___redArg(v_keys_647_, v_vals_648_, v_k_650_, v_miss_651_, v_i_652_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_654_, lean_object* v_keys_655_, lean_object* v_vals_656_, lean_object* v_heq_657_, lean_object* v_k_658_, lean_object* v_miss_659_, lean_object* v_i_660_){
_start:
{
size_t v_i_boxed_661_; lean_object* v_res_662_; 
v_i_boxed_661_ = lean_unbox_usize(v_i_660_);
lean_dec(v_i_660_);
v_res_662_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_Checker_getDecl_spec__0_spec__0_spec__1(v_00_u03b2_654_, v_keys_655_, v_vals_656_, v_heq_657_, v_k_658_, v_miss_659_, v_i_boxed_661_);
lean_dec(v_miss_659_);
lean_dec(v_k_658_);
lean_dec_ref(v_vals_656_);
lean_dec_ref(v_keys_655_);
return v_res_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVar(lean_object* v_x_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_){
_start:
{
lean_object* v_localCtx_675_; uint8_t v___x_676_; 
v_localCtx_675_ = lean_ctor_get(v_a_667_, 0);
v___x_676_ = l_Lean_IR_LocalContext_isLocalVar(v_localCtx_675_, v_x_666_);
if (v___x_676_ == 0)
{
uint8_t v___x_677_; 
v___x_677_ = l_Lean_IR_LocalContext_isParam(v_localCtx_675_, v_x_666_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_678_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__0));
v___x_679_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__1));
v___x_680_ = l_Nat_reprFast(v_x_666_);
v___x_681_ = lean_string_append(v___x_679_, v___x_680_);
lean_dec_ref(v___x_680_);
v___x_682_ = lean_string_append(v___x_678_, v___x_681_);
lean_dec_ref(v___x_681_);
v___x_683_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v___x_684_ = lean_string_append(v___x_682_, v___x_683_);
v___x_685_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_684_, v_a_667_, v_a_668_, v_a_669_, v_a_670_);
return v___x_685_;
}
else
{
goto v___jp_672_;
}
}
else
{
goto v___jp_672_;
}
v___jp_672_:
{
lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_673_ = lean_box(0);
v___x_674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_674_, 0, v___x_673_);
return v___x_674_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVar___boxed(lean_object* v_x_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_){
_start:
{
lean_object* v_res_692_; 
v_res_692_ = l_Lean_IR_Checker_checkVar(v_x_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_);
lean_dec(v_a_690_);
lean_dec_ref(v_a_689_);
lean_dec(v_a_688_);
lean_dec_ref(v_a_687_);
lean_dec(v_x_686_);
return v_res_692_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkJP(lean_object* v_j_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_){
_start:
{
lean_object* v_localCtx_701_; uint8_t v___x_702_; 
v_localCtx_701_ = lean_ctor_get(v_a_696_, 0);
v___x_702_ = l_Lean_IR_LocalContext_isJP(v_localCtx_701_, v_j_695_);
if (v___x_702_ == 0)
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_703_ = ((lean_object*)(l_Lean_IR_Checker_checkJP___closed__0));
v___x_704_ = ((lean_object*)(l_Lean_IR_Checker_checkJP___closed__1));
v___x_705_ = l_Nat_reprFast(v_j_695_);
v___x_706_ = lean_string_append(v___x_704_, v___x_705_);
lean_dec_ref(v___x_705_);
v___x_707_ = lean_string_append(v___x_703_, v___x_706_);
lean_dec_ref(v___x_706_);
v___x_708_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v___x_709_ = lean_string_append(v___x_707_, v___x_708_);
v___x_710_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_709_, v_a_696_, v_a_697_, v_a_698_, v_a_699_);
return v___x_710_;
}
else
{
lean_object* v___x_711_; lean_object* v___x_712_; 
v___x_711_ = lean_box(0);
v___x_712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkJP___boxed(lean_object* v_j_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l_Lean_IR_Checker_checkJP(v_j_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_);
lean_dec(v_a_717_);
lean_dec_ref(v_a_716_);
lean_dec(v_a_715_);
lean_dec_ref(v_a_714_);
lean_dec(v_j_713_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArg(lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_){
_start:
{
if (!lean_is_scalar(v_a_720_))
{
lean_object* v_id_726_; lean_object* v___x_727_; 
v_id_726_ = lean_ctor_get(v_a_720_, 0);
v___x_727_ = l_Lean_IR_Checker_checkVar(v_id_726_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
return v___x_727_;
}
else
{
lean_object* v___x_728_; lean_object* v___x_729_; 
v___x_728_ = lean_box(0);
v___x_729_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_729_, 0, v___x_728_);
return v___x_729_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArg___boxed(lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l_Lean_IR_Checker_checkArg(v_a_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
lean_dec(v_a_734_);
lean_dec_ref(v_a_733_);
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
lean_dec(v_a_730_);
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0(lean_object* v_as_737_, size_t v_i_738_, size_t v_stop_739_, lean_object* v_b_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_){
_start:
{
uint8_t v___x_746_; 
v___x_746_ = lean_usize_dec_eq(v_i_738_, v_stop_739_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = lean_array_uget_borrowed(v_as_737_, v_i_738_);
v___x_748_ = l_Lean_IR_Checker_checkArg(v___x_747_, v___y_741_, v___y_742_, v___y_743_, v___y_744_);
if (lean_ptr_tag(v___x_748_) == 0)
{
lean_object* v_a_749_; size_t v___x_750_; size_t v___x_751_; 
v_a_749_ = lean_ctor_get(v___x_748_, 0);
lean_inc(v_a_749_);
lean_dec_ref_known(v___x_748_, 1);
v___x_750_ = ((size_t)1ULL);
v___x_751_ = lean_usize_add(v_i_738_, v___x_750_);
v_i_738_ = v___x_751_;
v_b_740_ = v_a_749_;
goto _start;
}
else
{
return v___x_748_;
}
}
else
{
lean_object* v___x_753_; 
v___x_753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_753_, 0, v_b_740_);
return v___x_753_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0___boxed(lean_object* v_as_754_, lean_object* v_i_755_, lean_object* v_stop_756_, lean_object* v_b_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_){
_start:
{
size_t v_i_boxed_763_; size_t v_stop_boxed_764_; lean_object* v_res_765_; 
v_i_boxed_763_ = lean_unbox_usize(v_i_755_);
lean_dec(v_i_755_);
v_stop_boxed_764_ = lean_unbox_usize(v_stop_756_);
lean_dec(v_stop_756_);
v_res_765_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0(v_as_754_, v_i_boxed_763_, v_stop_boxed_764_, v_b_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_);
lean_dec(v___y_761_);
lean_dec_ref(v___y_760_);
lean_dec(v___y_759_);
lean_dec_ref(v___y_758_);
lean_dec_ref(v_as_754_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArgs(lean_object* v_as_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_){
_start:
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; uint8_t v___x_775_; 
v___x_772_ = lean_unsigned_to_nat(0u);
v___x_773_ = lean_array_get_size(v_as_766_);
v___x_774_ = lean_box(0);
v___x_775_ = lean_nat_dec_lt(v___x_772_, v___x_773_);
if (v___x_775_ == 0)
{
lean_object* v___x_776_; 
v___x_776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_776_, 0, v___x_774_);
return v___x_776_;
}
else
{
size_t v___x_777_; size_t v___x_778_; lean_object* v___x_779_; 
v___x_777_ = ((size_t)0ULL);
v___x_778_ = lean_usize_of_nat(v___x_773_);
v___x_779_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkArgs_spec__0(v_as_766_, v___x_777_, v___x_778_, v___x_774_, v_a_767_, v_a_768_, v_a_769_, v_a_770_);
return v___x_779_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkArgs___boxed(lean_object* v_as_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_){
_start:
{
lean_object* v_res_786_; 
v_res_786_ = l_Lean_IR_Checker_checkArgs(v_as_780_, v_a_781_, v_a_782_, v_a_783_, v_a_784_);
lean_dec(v_a_784_);
lean_dec_ref(v_a_783_);
lean_dec(v_a_782_);
lean_dec_ref(v_a_781_);
lean_dec_ref(v_as_780_);
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkEqTypes(lean_object* v_ty_u2081_788_, lean_object* v_ty_u2082_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_){
_start:
{
uint8_t v___x_795_; 
v___x_795_ = l_Lean_IR_instBEqIRType_beq(v_ty_u2081_788_, v_ty_u2082_789_);
if (v___x_795_ == 0)
{
lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_796_ = ((lean_object*)(l_Lean_IR_Checker_checkEqTypes___closed__0));
v___x_797_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_796_, v_a_790_, v_a_791_, v_a_792_, v_a_793_);
return v___x_797_;
}
else
{
lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_798_ = lean_box(0);
v___x_799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_799_, 0, v___x_798_);
return v___x_799_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkEqTypes___boxed(lean_object* v_ty_u2081_800_, lean_object* v_ty_u2082_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_){
_start:
{
lean_object* v_res_807_; 
v_res_807_ = l_Lean_IR_Checker_checkEqTypes(v_ty_u2081_800_, v_ty_u2082_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_);
lean_dec(v_a_805_);
lean_dec_ref(v_a_804_);
lean_dec(v_a_803_);
lean_dec_ref(v_a_802_);
lean_dec(v_ty_u2082_801_);
lean_dec(v_ty_u2081_800_);
return v_res_807_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkType(lean_object* v_ty_810_, lean_object* v_p_811_, lean_object* v_suffix_x3f_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_){
_start:
{
lean_object* v___x_818_; uint8_t v___x_819_; 
lean_inc(v_ty_810_);
v___x_818_ = lean_apply_1(v_p_811_, v_ty_810_);
v___x_819_ = lean_unbox(v___x_818_);
if (v___x_819_ == 0)
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v_msg_827_; 
v___x_820_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_821_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_ty_810_);
v___x_822_ = l_Std_Format_defWidth;
v___x_823_ = lean_unsigned_to_nat(0u);
v___x_824_ = l_Std_Format_pretty(v___x_821_, v___x_822_, v___x_823_, v___x_823_);
v___x_825_ = lean_string_append(v___x_820_, v___x_824_);
lean_dec_ref(v___x_824_);
v___x_826_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_827_ = lean_string_append(v___x_825_, v___x_826_);
if (lean_obj_tag(v_suffix_x3f_812_) == 1)
{
lean_object* v_val_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v_msg_831_; lean_object* v___x_832_; 
v_val_828_ = lean_ctor_get(v_suffix_x3f_812_, 0);
v___x_829_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_830_ = lean_string_append(v_msg_827_, v___x_829_);
v_msg_831_ = lean_string_append(v___x_830_, v_val_828_);
v___x_832_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_831_, v_a_813_, v_a_814_, v_a_815_, v_a_816_);
return v___x_832_;
}
else
{
lean_object* v___x_833_; 
v___x_833_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_827_, v_a_813_, v_a_814_, v_a_815_, v_a_816_);
return v___x_833_;
}
}
else
{
lean_object* v___x_834_; lean_object* v___x_835_; 
lean_dec(v_ty_810_);
v___x_834_ = lean_box(0);
v___x_835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_835_, 0, v___x_834_);
return v___x_835_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkType___boxed(lean_object* v_ty_836_, lean_object* v_p_837_, lean_object* v_suffix_x3f_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_){
_start:
{
lean_object* v_res_844_; 
v_res_844_ = l_Lean_IR_Checker_checkType(v_ty_836_, v_p_837_, v_suffix_x3f_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_);
lean_dec(v_a_842_);
lean_dec_ref(v_a_841_);
lean_dec(v_a_840_);
lean_dec_ref(v_a_839_);
lean_dec(v_suffix_x3f_838_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjType(lean_object* v_ty_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_){
_start:
{
uint8_t v___x_852_; 
v___x_852_ = l_Lean_IR_IRType_isObj(v_ty_846_);
if (v___x_852_ == 0)
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v_msg_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v_msg_864_; lean_object* v___x_865_; 
v___x_853_ = ((lean_object*)(l_Lean_IR_Checker_checkObjType___closed__0));
v___x_854_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_855_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_ty_846_);
v___x_856_ = l_Std_Format_defWidth;
v___x_857_ = lean_unsigned_to_nat(0u);
v___x_858_ = l_Std_Format_pretty(v___x_855_, v___x_856_, v___x_857_, v___x_857_);
v___x_859_ = lean_string_append(v___x_854_, v___x_858_);
lean_dec_ref(v___x_858_);
v___x_860_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_861_ = lean_string_append(v___x_859_, v___x_860_);
v___x_862_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_863_ = lean_string_append(v_msg_861_, v___x_862_);
v_msg_864_ = lean_string_append(v___x_863_, v___x_853_);
v___x_865_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_864_, v_a_847_, v_a_848_, v_a_849_, v_a_850_);
return v___x_865_;
}
else
{
lean_object* v___x_866_; lean_object* v___x_867_; 
lean_dec(v_ty_846_);
v___x_866_ = lean_box(0);
v___x_867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_867_, 0, v___x_866_);
return v___x_867_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjType___boxed(lean_object* v_ty_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l_Lean_IR_Checker_checkObjType(v_ty_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_);
lean_dec(v_a_872_);
lean_dec_ref(v_a_871_);
lean_dec(v_a_870_);
lean_dec_ref(v_a_869_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarType(lean_object* v_ty_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_){
_start:
{
uint8_t v___x_882_; 
v___x_882_ = l_Lean_IR_IRType_isScalar(v_ty_876_);
if (v___x_882_ == 0)
{
lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v_msg_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v_msg_894_; lean_object* v___x_895_; 
v___x_883_ = ((lean_object*)(l_Lean_IR_Checker_checkScalarType___closed__0));
v___x_884_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_885_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_ty_876_);
v___x_886_ = l_Std_Format_defWidth;
v___x_887_ = lean_unsigned_to_nat(0u);
v___x_888_ = l_Std_Format_pretty(v___x_885_, v___x_886_, v___x_887_, v___x_887_);
v___x_889_ = lean_string_append(v___x_884_, v___x_888_);
lean_dec_ref(v___x_888_);
v___x_890_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_891_ = lean_string_append(v___x_889_, v___x_890_);
v___x_892_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_893_ = lean_string_append(v_msg_891_, v___x_892_);
v_msg_894_ = lean_string_append(v___x_893_, v___x_883_);
v___x_895_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_894_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
return v___x_895_;
}
else
{
lean_object* v___x_896_; lean_object* v___x_897_; 
lean_dec(v_ty_876_);
v___x_896_ = lean_box(0);
v___x_897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
return v___x_897_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarType___boxed(lean_object* v_ty_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_){
_start:
{
lean_object* v_res_904_; 
v_res_904_ = l_Lean_IR_Checker_checkScalarType(v_ty_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
lean_dec(v_a_902_);
lean_dec_ref(v_a_901_);
lean_dec(v_a_900_);
lean_dec_ref(v_a_899_);
return v_res_904_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getType(lean_object* v_x_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_){
_start:
{
lean_object* v_localCtx_911_; lean_object* v___x_912_; 
v_localCtx_911_ = lean_ctor_get(v_a_906_, 0);
v___x_912_ = l_Lean_IR_LocalContext_getType(v_localCtx_911_, v_x_905_);
if (!lean_is_scalar(v___x_912_))
{
lean_object* v_val_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_928_; 
v_val_921_ = lean_ctor_get(v___x_912_, 0);
v_isSharedCheck_928_ = !lean_is_exclusive(v___x_912_);
if (v_isSharedCheck_928_ == 0)
{
v___x_923_ = v___x_912_;
v_isShared_924_ = v_isSharedCheck_928_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_val_921_);
lean_dec(v___x_912_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_928_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v___x_926_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set_tag(v___x_923_, 0);
v___x_926_ = v___x_923_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v_val_921_);
v___x_926_ = v_reuseFailAlloc_927_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
return v___x_926_;
}
}
}
else
{
lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; 
v___x_913_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__0));
v___x_914_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__1));
v___x_915_ = l_Nat_reprFast(v_x_905_);
v___x_916_ = lean_string_append(v___x_914_, v___x_915_);
lean_dec_ref(v___x_915_);
v___x_917_ = lean_string_append(v___x_913_, v___x_916_);
lean_dec_ref(v___x_916_);
v___x_918_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v___x_919_ = lean_string_append(v___x_917_, v___x_918_);
v___x_920_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_919_, v_a_906_, v_a_907_, v_a_908_, v_a_909_);
return v___x_920_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_getType___boxed(lean_object* v_x_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_){
_start:
{
lean_object* v_res_935_; 
v_res_935_ = l_Lean_IR_Checker_getType(v_x_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_);
lean_dec(v_a_933_);
lean_dec_ref(v_a_932_);
lean_dec(v_a_931_);
lean_dec_ref(v_a_930_);
lean_dec(v_x_929_);
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVarType(lean_object* v_x_936_, lean_object* v_p_937_, lean_object* v_suffix_x3f_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_){
_start:
{
lean_object* v___x_944_; 
v___x_944_ = l_Lean_IR_Checker_getType(v_x_936_, v_a_939_, v_a_940_, v_a_941_, v_a_942_);
if (lean_ptr_tag(v___x_944_) == 0)
{
lean_object* v_a_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_969_; 
v_a_945_ = lean_ctor_get(v___x_944_, 0);
v_isSharedCheck_969_ = !lean_is_exclusive(v___x_944_);
if (v_isSharedCheck_969_ == 0)
{
v___x_947_ = v___x_944_;
v_isShared_948_ = v_isSharedCheck_969_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_a_945_);
lean_dec(v___x_944_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_969_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___x_949_; uint8_t v___x_950_; 
lean_inc(v_a_945_);
v___x_949_ = lean_apply_1(v_p_937_, v_a_945_);
v___x_950_ = lean_unbox(v___x_949_);
if (v___x_950_ == 0)
{
lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v_msg_958_; 
lean_del_object(v___x_947_);
v___x_951_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_952_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_a_945_);
v___x_953_ = l_Std_Format_defWidth;
v___x_954_ = lean_unsigned_to_nat(0u);
v___x_955_ = l_Std_Format_pretty(v___x_952_, v___x_953_, v___x_954_, v___x_954_);
v___x_956_ = lean_string_append(v___x_951_, v___x_955_);
lean_dec_ref(v___x_955_);
v___x_957_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_958_ = lean_string_append(v___x_956_, v___x_957_);
if (lean_obj_tag(v_suffix_x3f_938_) == 1)
{
lean_object* v_val_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v_msg_962_; lean_object* v___x_963_; 
v_val_959_ = lean_ctor_get(v_suffix_x3f_938_, 0);
v___x_960_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_961_ = lean_string_append(v_msg_958_, v___x_960_);
v_msg_962_ = lean_string_append(v___x_961_, v_val_959_);
v___x_963_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_962_, v_a_939_, v_a_940_, v_a_941_, v_a_942_);
return v___x_963_;
}
else
{
lean_object* v___x_964_; 
v___x_964_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_958_, v_a_939_, v_a_940_, v_a_941_, v_a_942_);
return v___x_964_;
}
}
else
{
lean_object* v___x_965_; lean_object* v___x_967_; 
lean_dec(v_a_945_);
v___x_965_ = lean_box(0);
if (v_isShared_948_ == 0)
{
lean_ctor_set(v___x_947_, 0, v___x_965_);
v___x_967_ = v___x_947_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v___x_965_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
return v___x_967_;
}
}
}
}
else
{
lean_object* v_a_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_977_; 
lean_dec_ref(v_p_937_);
v_a_970_ = lean_ctor_get(v___x_944_, 0);
v_isSharedCheck_977_ = !lean_is_exclusive(v___x_944_);
if (v_isSharedCheck_977_ == 0)
{
v___x_972_ = v___x_944_;
v_isShared_973_ = v_isSharedCheck_977_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_a_970_);
lean_dec(v___x_944_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_977_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v___x_975_; 
if (v_isShared_973_ == 0)
{
v___x_975_ = v___x_972_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v_a_970_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkVarType___boxed(lean_object* v_x_978_, lean_object* v_p_979_, lean_object* v_suffix_x3f_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_){
_start:
{
lean_object* v_res_986_; 
v_res_986_ = l_Lean_IR_Checker_checkVarType(v_x_978_, v_p_979_, v_suffix_x3f_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_);
lean_dec(v_a_984_);
lean_dec_ref(v_a_983_);
lean_dec(v_a_982_);
lean_dec_ref(v_a_981_);
lean_dec(v_suffix_x3f_980_);
lean_dec(v_x_978_);
return v_res_986_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjVar(lean_object* v_x_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_){
_start:
{
lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_993_ = ((lean_object*)(l_Lean_IR_Checker_checkObjType___closed__0));
v___x_994_ = l_Lean_IR_Checker_getType(v_x_987_, v_a_988_, v_a_989_, v_a_990_, v_a_991_);
if (lean_ptr_tag(v___x_994_) == 0)
{
lean_object* v_a_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1016_; 
v_a_995_ = lean_ctor_get(v___x_994_, 0);
v_isSharedCheck_1016_ = !lean_is_exclusive(v___x_994_);
if (v_isSharedCheck_1016_ == 0)
{
v___x_997_ = v___x_994_;
v_isShared_998_ = v_isSharedCheck_1016_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_a_995_);
lean_dec(v___x_994_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1016_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
uint8_t v___x_999_; 
v___x_999_ = l_Lean_IR_IRType_isObj(v_a_995_);
if (v___x_999_ == 0)
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v_msg_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v_msg_1010_; lean_object* v___x_1011_; 
lean_del_object(v___x_997_);
v___x_1000_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_1001_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_a_995_);
v___x_1002_ = l_Std_Format_defWidth;
v___x_1003_ = lean_unsigned_to_nat(0u);
v___x_1004_ = l_Std_Format_pretty(v___x_1001_, v___x_1002_, v___x_1003_, v___x_1003_);
v___x_1005_ = lean_string_append(v___x_1000_, v___x_1004_);
lean_dec_ref(v___x_1004_);
v___x_1006_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_1007_ = lean_string_append(v___x_1005_, v___x_1006_);
v___x_1008_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_1009_ = lean_string_append(v_msg_1007_, v___x_1008_);
v_msg_1010_ = lean_string_append(v___x_1009_, v___x_993_);
v___x_1011_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_1010_, v_a_988_, v_a_989_, v_a_990_, v_a_991_);
return v___x_1011_;
}
else
{
lean_object* v___x_1012_; lean_object* v___x_1014_; 
lean_dec(v_a_995_);
v___x_1012_ = lean_box(0);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 0, v___x_1012_);
v___x_1014_ = v___x_997_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v___x_1012_);
v___x_1014_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
return v___x_1014_;
}
}
}
}
else
{
lean_object* v_a_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1024_; 
v_a_1017_ = lean_ctor_get(v___x_994_, 0);
v_isSharedCheck_1024_ = !lean_is_exclusive(v___x_994_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_1019_ = v___x_994_;
v_isShared_1020_ = v_isSharedCheck_1024_;
goto v_resetjp_1018_;
}
else
{
lean_inc(v_a_1017_);
lean_dec(v___x_994_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1024_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
lean_object* v___x_1022_; 
if (v_isShared_1020_ == 0)
{
v___x_1022_ = v___x_1019_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v_a_1017_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
return v___x_1022_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkObjVar___boxed(lean_object* v_x_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_Lean_IR_Checker_checkObjVar(v_x_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_);
lean_dec(v_a_1029_);
lean_dec_ref(v_a_1028_);
lean_dec(v_a_1027_);
lean_dec_ref(v_a_1026_);
lean_dec(v_x_1025_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarVar(lean_object* v_x_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_){
_start:
{
lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1038_ = ((lean_object*)(l_Lean_IR_Checker_checkScalarType___closed__0));
v___x_1039_ = l_Lean_IR_Checker_getType(v_x_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_);
if (lean_ptr_tag(v___x_1039_) == 0)
{
lean_object* v_a_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1061_; 
v_a_1040_ = lean_ctor_get(v___x_1039_, 0);
v_isSharedCheck_1061_ = !lean_is_exclusive(v___x_1039_);
if (v_isSharedCheck_1061_ == 0)
{
v___x_1042_ = v___x_1039_;
v_isShared_1043_ = v_isSharedCheck_1061_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_a_1040_);
lean_dec(v___x_1039_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1061_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
uint8_t v___x_1044_; 
v___x_1044_ = l_Lean_IR_IRType_isScalar(v_a_1040_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v_msg_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v_msg_1055_; lean_object* v___x_1056_; 
lean_del_object(v___x_1042_);
v___x_1045_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_1046_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_a_1040_);
v___x_1047_ = l_Std_Format_defWidth;
v___x_1048_ = lean_unsigned_to_nat(0u);
v___x_1049_ = l_Std_Format_pretty(v___x_1046_, v___x_1047_, v___x_1048_, v___x_1048_);
v___x_1050_ = lean_string_append(v___x_1045_, v___x_1049_);
lean_dec_ref(v___x_1049_);
v___x_1051_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_1052_ = lean_string_append(v___x_1050_, v___x_1051_);
v___x_1053_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__1));
v___x_1054_ = lean_string_append(v_msg_1052_, v___x_1053_);
v_msg_1055_ = lean_string_append(v___x_1054_, v___x_1038_);
v___x_1056_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_1055_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_);
return v___x_1056_;
}
else
{
lean_object* v___x_1057_; lean_object* v___x_1059_; 
lean_dec(v_a_1040_);
v___x_1057_ = lean_box(0);
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 0, v___x_1057_);
v___x_1059_ = v___x_1042_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v___x_1057_);
v___x_1059_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
return v___x_1059_;
}
}
}
}
else
{
lean_object* v_a_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1069_; 
v_a_1062_ = lean_ctor_get(v___x_1039_, 0);
v_isSharedCheck_1069_ = !lean_is_exclusive(v___x_1039_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1064_ = v___x_1039_;
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_a_1062_);
lean_dec(v___x_1039_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1069_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1067_; 
if (v_isShared_1065_ == 0)
{
v___x_1067_ = v___x_1064_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_a_1062_);
v___x_1067_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
return v___x_1067_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkScalarVar___boxed(lean_object* v_x_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_){
_start:
{
lean_object* v_res_1076_; 
v_res_1076_ = l_Lean_IR_Checker_checkScalarVar(v_x_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_);
lean_dec(v_a_1074_);
lean_dec_ref(v_a_1073_);
lean_dec(v_a_1072_);
lean_dec_ref(v_a_1071_);
lean_dec(v_x_1070_);
return v_res_1076_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFullApp(lean_object* v_c_1081_, lean_object* v_ys_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_){
_start:
{
lean_object* v___x_1088_; 
lean_inc(v_c_1081_);
v___x_1088_ = l_Lean_IR_Checker_getDecl(v_c_1081_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_);
if (lean_ptr_tag(v___x_1088_) == 0)
{
lean_object* v_a_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; uint8_t v___x_1093_; 
v_a_1089_ = lean_ctor_get(v___x_1088_, 0);
lean_inc(v_a_1089_);
lean_dec_ref_known(v___x_1088_, 1);
v___x_1090_ = lean_array_get_size(v_ys_1082_);
v___x_1091_ = l_Lean_IR_Decl_params(v_a_1089_);
lean_dec(v_a_1089_);
v___x_1092_ = lean_array_get_size(v___x_1091_);
lean_dec_ref(v___x_1091_);
v___x_1093_ = lean_nat_dec_eq(v___x_1090_, v___x_1092_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; uint8_t v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; 
v___x_1094_ = ((lean_object*)(l_Lean_IR_Checker_checkFullApp___closed__0));
v___x_1095_ = 1;
v___x_1096_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_1081_, v___x_1095_);
v___x_1097_ = lean_string_append(v___x_1094_, v___x_1096_);
lean_dec_ref(v___x_1096_);
v___x_1098_ = ((lean_object*)(l_Lean_IR_Checker_checkFullApp___closed__1));
v___x_1099_ = lean_string_append(v___x_1097_, v___x_1098_);
v___x_1100_ = l_Nat_reprFast(v___x_1090_);
v___x_1101_ = lean_string_append(v___x_1099_, v___x_1100_);
lean_dec_ref(v___x_1100_);
v___x_1102_ = ((lean_object*)(l_Lean_IR_Checker_checkFullApp___closed__2));
v___x_1103_ = lean_string_append(v___x_1101_, v___x_1102_);
v___x_1104_ = l_Nat_reprFast(v___x_1092_);
v___x_1105_ = lean_string_append(v___x_1103_, v___x_1104_);
lean_dec_ref(v___x_1104_);
v___x_1106_ = ((lean_object*)(l_Lean_IR_Checker_checkFullApp___closed__3));
v___x_1107_ = lean_string_append(v___x_1105_, v___x_1106_);
v___x_1108_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1107_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_);
return v___x_1108_;
}
else
{
lean_object* v___x_1109_; 
lean_dec(v_c_1081_);
v___x_1109_ = l_Lean_IR_Checker_checkArgs(v_ys_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_);
return v___x_1109_;
}
}
else
{
lean_object* v_a_1110_; lean_object* v___x_1112_; uint8_t v_isShared_1113_; uint8_t v_isSharedCheck_1117_; 
lean_dec(v_c_1081_);
v_a_1110_ = lean_ctor_get(v___x_1088_, 0);
v_isSharedCheck_1117_ = !lean_is_exclusive(v___x_1088_);
if (v_isSharedCheck_1117_ == 0)
{
v___x_1112_ = v___x_1088_;
v_isShared_1113_ = v_isSharedCheck_1117_;
goto v_resetjp_1111_;
}
else
{
lean_inc(v_a_1110_);
lean_dec(v___x_1088_);
v___x_1112_ = lean_box(0);
v_isShared_1113_ = v_isSharedCheck_1117_;
goto v_resetjp_1111_;
}
v_resetjp_1111_:
{
lean_object* v___x_1115_; 
if (v_isShared_1113_ == 0)
{
v___x_1115_ = v___x_1112_;
goto v_reusejp_1114_;
}
else
{
lean_object* v_reuseFailAlloc_1116_; 
v_reuseFailAlloc_1116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1116_, 0, v_a_1110_);
v___x_1115_ = v_reuseFailAlloc_1116_;
goto v_reusejp_1114_;
}
v_reusejp_1114_:
{
return v___x_1115_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFullApp___boxed(lean_object* v_c_1118_, lean_object* v_ys_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_){
_start:
{
lean_object* v_res_1125_; 
v_res_1125_ = l_Lean_IR_Checker_checkFullApp(v_c_1118_, v_ys_1119_, v_a_1120_, v_a_1121_, v_a_1122_, v_a_1123_);
lean_dec(v_a_1123_);
lean_dec_ref(v_a_1122_);
lean_dec(v_a_1121_);
lean_dec_ref(v_a_1120_);
lean_dec_ref(v_ys_1119_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkPartialApp(lean_object* v_c_1129_, lean_object* v_ys_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v___x_1136_; 
lean_inc(v_c_1129_);
v___x_1136_ = l_Lean_IR_Checker_getDecl(v_c_1129_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_);
if (lean_ptr_tag(v___x_1136_) == 0)
{
lean_object* v_a_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; uint8_t v___x_1141_; 
v_a_1137_ = lean_ctor_get(v___x_1136_, 0);
lean_inc(v_a_1137_);
lean_dec_ref_known(v___x_1136_, 1);
v___x_1138_ = lean_array_get_size(v_ys_1130_);
v___x_1139_ = l_Lean_IR_Decl_params(v_a_1137_);
lean_dec(v_a_1137_);
v___x_1140_ = lean_array_get_size(v___x_1139_);
lean_dec_ref(v___x_1139_);
v___x_1141_ = lean_nat_dec_lt(v___x_1138_, v___x_1140_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; uint8_t v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1142_ = ((lean_object*)(l_Lean_IR_Checker_checkPartialApp___closed__0));
v___x_1143_ = 1;
v___x_1144_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_1129_, v___x_1143_);
v___x_1145_ = lean_string_append(v___x_1142_, v___x_1144_);
lean_dec_ref(v___x_1144_);
v___x_1146_ = ((lean_object*)(l_Lean_IR_Checker_checkPartialApp___closed__1));
v___x_1147_ = lean_string_append(v___x_1145_, v___x_1146_);
v___x_1148_ = l_Nat_reprFast(v___x_1138_);
v___x_1149_ = lean_string_append(v___x_1147_, v___x_1148_);
lean_dec_ref(v___x_1148_);
v___x_1150_ = ((lean_object*)(l_Lean_IR_Checker_checkPartialApp___closed__2));
v___x_1151_ = lean_string_append(v___x_1149_, v___x_1150_);
v___x_1152_ = l_Nat_reprFast(v___x_1140_);
v___x_1153_ = lean_string_append(v___x_1151_, v___x_1152_);
lean_dec_ref(v___x_1152_);
v___x_1154_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1153_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_);
return v___x_1154_;
}
else
{
lean_object* v___x_1155_; 
lean_dec(v_c_1129_);
v___x_1155_ = l_Lean_IR_Checker_checkArgs(v_ys_1130_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_);
return v___x_1155_;
}
}
else
{
lean_object* v_a_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1163_; 
lean_dec(v_c_1129_);
v_a_1156_ = lean_ctor_get(v___x_1136_, 0);
v_isSharedCheck_1163_ = !lean_is_exclusive(v___x_1136_);
if (v_isSharedCheck_1163_ == 0)
{
v___x_1158_ = v___x_1136_;
v_isShared_1159_ = v_isSharedCheck_1163_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_a_1156_);
lean_dec(v___x_1136_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1163_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
lean_object* v___x_1161_; 
if (v_isShared_1159_ == 0)
{
v___x_1161_ = v___x_1158_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v_a_1156_);
v___x_1161_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
return v___x_1161_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkPartialApp___boxed(lean_object* v_c_1164_, lean_object* v_ys_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_){
_start:
{
lean_object* v_res_1171_; 
v_res_1171_ = l_Lean_IR_Checker_checkPartialApp(v_c_1164_, v_ys_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_);
lean_dec(v_a_1169_);
lean_dec_ref(v_a_1168_);
lean_dec(v_a_1167_);
lean_dec_ref(v_a_1166_);
lean_dec_ref(v_ys_1165_);
return v_res_1171_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkExpr(lean_object* v_ty_1179_, lean_object* v_e_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_){
_start:
{
switch(lean_ptr_tag(v_e_1180_))
{
case 0:
{
lean_object* v_i_1186_; lean_object* v_ys_1187_; lean_object* v___y_1189_; lean_object* v___y_1190_; lean_object* v___y_1191_; lean_object* v___y_1192_; lean_object* v_name_1198_; lean_object* v_cidx_1199_; lean_object* v_size_1200_; lean_object* v_usize_1201_; lean_object* v_ssize_1202_; lean_object* v___y_1204_; lean_object* v___y_1205_; lean_object* v___y_1206_; lean_object* v___y_1207_; lean_object* v___y_1220_; lean_object* v___y_1221_; lean_object* v___y_1222_; lean_object* v___y_1223_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v_i_1186_ = lean_ctor_get(v_e_1180_, 0);
lean_inc_ref(v_i_1186_);
v_ys_1187_ = lean_ctor_get(v_e_1180_, 1);
lean_inc_ref(v_ys_1187_);
lean_dec_ref_known(v_e_1180_, 2);
v_name_1198_ = lean_ctor_get(v_i_1186_, 0);
v_cidx_1199_ = lean_ctor_get(v_i_1186_, 1);
v_size_1200_ = lean_ctor_get(v_i_1186_, 2);
v_usize_1201_ = lean_ctor_get(v_i_1186_, 3);
v_ssize_1202_ = lean_ctor_get(v_i_1186_, 4);
v___x_1232_ = l_Lean_maxCtorTag;
v___x_1233_ = lean_nat_dec_lt(v___x_1232_, v_cidx_1199_);
if (v___x_1233_ == 0)
{
v___y_1220_ = v_a_1181_;
v___y_1221_ = v_a_1182_;
v___y_1222_ = v_a_1183_;
v___y_1223_ = v_a_1184_;
goto v___jp_1219_;
}
else
{
uint8_t v___x_1234_; 
v___x_1234_ = l_Lean_IR_CtorInfo_isRef(v_i_1186_);
if (v___x_1234_ == 0)
{
v___y_1220_ = v_a_1181_;
v___y_1221_ = v_a_1182_;
v___y_1222_ = v_a_1183_;
v___y_1223_ = v_a_1184_;
goto v___jp_1219_;
}
else
{
lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; 
lean_inc(v_name_1198_);
lean_dec_ref(v_ys_1187_);
lean_dec_ref(v_i_1186_);
lean_dec(v_ty_1179_);
v___x_1235_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__3));
v___x_1236_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1198_, v___x_1234_);
v___x_1237_ = lean_string_append(v___x_1235_, v___x_1236_);
lean_dec_ref(v___x_1236_);
v___x_1238_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__4));
v___x_1239_ = lean_string_append(v___x_1237_, v___x_1238_);
v___x_1240_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1239_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1240_;
}
}
v___jp_1188_:
{
uint8_t v___x_1193_; 
v___x_1193_ = l_Lean_IR_CtorInfo_isRef(v_i_1186_);
lean_dec_ref(v_i_1186_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1194_; lean_object* v___x_1195_; 
lean_dec_ref(v_ys_1187_);
lean_dec(v_ty_1179_);
v___x_1194_ = lean_box(0);
v___x_1195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1194_);
return v___x_1195_;
}
else
{
lean_object* v___x_1196_; 
v___x_1196_ = l_Lean_IR_Checker_checkObjType(v_ty_1179_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
if (lean_ptr_tag(v___x_1196_) == 0)
{
lean_object* v___x_1197_; 
lean_dec_ref_known(v___x_1196_, 1);
v___x_1197_ = l_Lean_IR_Checker_checkArgs(v_ys_1187_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
lean_dec_ref(v_ys_1187_);
return v___x_1197_;
}
else
{
lean_dec_ref(v_ys_1187_);
return v___x_1196_;
}
}
}
v___jp_1203_:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; uint8_t v___x_1212_; 
v___x_1208_ = l_Lean_maxCtorScalarsSize;
v___x_1209_ = l_Lean_usizeSize;
v___x_1210_ = lean_nat_mul(v_usize_1201_, v___x_1209_);
v___x_1211_ = lean_nat_add(v_ssize_1202_, v___x_1210_);
lean_dec(v___x_1210_);
v___x_1212_ = lean_nat_dec_lt(v___x_1208_, v___x_1211_);
lean_dec(v___x_1211_);
if (v___x_1212_ == 0)
{
v___y_1189_ = v___y_1204_;
v___y_1190_ = v___y_1205_;
v___y_1191_ = v___y_1206_;
v___y_1192_ = v___y_1207_;
goto v___jp_1188_;
}
else
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
lean_inc(v_name_1198_);
lean_dec_ref(v_ys_1187_);
lean_dec_ref(v_i_1186_);
lean_dec(v_ty_1179_);
v___x_1213_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__0));
v___x_1214_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1198_, v___x_1212_);
v___x_1215_ = lean_string_append(v___x_1213_, v___x_1214_);
lean_dec_ref(v___x_1214_);
v___x_1216_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__1));
v___x_1217_ = lean_string_append(v___x_1215_, v___x_1216_);
v___x_1218_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1217_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_);
return v___x_1218_;
}
}
v___jp_1219_:
{
lean_object* v___x_1224_; uint8_t v___x_1225_; 
v___x_1224_ = l_Lean_maxCtorNumObjs;
v___x_1225_ = lean_nat_dec_lt(v___x_1224_, v_size_1200_);
if (v___x_1225_ == 0)
{
v___y_1204_ = v___y_1220_;
v___y_1205_ = v___y_1221_;
v___y_1206_ = v___y_1222_;
v___y_1207_ = v___y_1223_;
goto v___jp_1203_;
}
else
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
lean_inc(v_name_1198_);
lean_dec_ref(v_ys_1187_);
lean_dec_ref(v_i_1186_);
lean_dec(v_ty_1179_);
v___x_1226_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__0));
v___x_1227_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1198_, v___x_1225_);
v___x_1228_ = lean_string_append(v___x_1226_, v___x_1227_);
lean_dec_ref(v___x_1227_);
v___x_1229_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__2));
v___x_1230_ = lean_string_append(v___x_1228_, v___x_1229_);
v___x_1231_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1230_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
return v___x_1231_;
}
}
}
case 1:
{
lean_object* v_x_1241_; lean_object* v___x_1242_; 
v_x_1241_ = lean_ctor_get(v_e_1180_, 1);
lean_inc(v_x_1241_);
lean_dec_ref_known(v_e_1180_, 2);
v___x_1242_ = l_Lean_IR_Checker_checkObjVar(v_x_1241_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec(v_x_1241_);
if (lean_ptr_tag(v___x_1242_) == 0)
{
lean_object* v___x_1243_; 
lean_dec_ref_known(v___x_1242_, 1);
v___x_1243_ = l_Lean_IR_Checker_checkObjType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1243_;
}
else
{
lean_dec(v_ty_1179_);
return v___x_1242_;
}
}
case 2:
{
lean_object* v_x_1244_; lean_object* v_ys_1245_; lean_object* v___x_1246_; 
v_x_1244_ = lean_ctor_get(v_e_1180_, 0);
lean_inc(v_x_1244_);
v_ys_1245_ = lean_ctor_get(v_e_1180_, 2);
lean_inc_ref(v_ys_1245_);
lean_dec_ref_known(v_e_1180_, 3);
v___x_1246_ = l_Lean_IR_Checker_checkObjVar(v_x_1244_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec(v_x_1244_);
if (lean_ptr_tag(v___x_1246_) == 0)
{
lean_object* v___x_1247_; 
lean_dec_ref_known(v___x_1246_, 1);
v___x_1247_ = l_Lean_IR_Checker_checkArgs(v_ys_1245_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec_ref(v_ys_1245_);
if (lean_ptr_tag(v___x_1247_) == 0)
{
lean_object* v___x_1248_; 
lean_dec_ref_known(v___x_1247_, 1);
v___x_1248_ = l_Lean_IR_Checker_checkObjType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1248_;
}
else
{
lean_dec(v_ty_1179_);
return v___x_1247_;
}
}
else
{
lean_dec_ref(v_ys_1245_);
lean_dec(v_ty_1179_);
return v___x_1246_;
}
}
case 3:
{
lean_object* v_i_1249_; lean_object* v_x_1250_; lean_object* v___x_1251_; 
v_i_1249_ = lean_ctor_get(v_e_1180_, 0);
lean_inc(v_i_1249_);
v_x_1250_ = lean_ctor_get(v_e_1180_, 1);
lean_inc(v_x_1250_);
lean_dec_ref_known(v_e_1180_, 2);
v___x_1251_ = l_Lean_IR_Checker_getType(v_x_1250_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec(v_x_1250_);
if (lean_ptr_tag(v___x_1251_) == 0)
{
lean_object* v_a_1252_; lean_object* v___x_1254_; uint8_t v_isShared_1255_; uint8_t v_isSharedCheck_1297_; 
v_a_1252_ = lean_ctor_get(v___x_1251_, 0);
v_isSharedCheck_1297_ = !lean_is_exclusive(v___x_1251_);
if (v_isSharedCheck_1297_ == 0)
{
v___x_1254_ = v___x_1251_;
v_isShared_1255_ = v_isSharedCheck_1297_;
goto v_resetjp_1253_;
}
else
{
lean_inc(v_a_1252_);
lean_dec(v___x_1251_);
v___x_1254_ = lean_box(0);
v_isShared_1255_ = v_isSharedCheck_1297_;
goto v_resetjp_1253_;
}
v_resetjp_1253_:
{
switch(lean_obj_tag(v_a_1252_))
{
case 7:
{
lean_object* v___x_1256_; 
lean_del_object(v___x_1254_);
lean_dec(v_i_1249_);
v___x_1256_ = l_Lean_IR_Checker_checkObjType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1256_;
}
case 8:
{
lean_object* v___x_1257_; 
lean_del_object(v___x_1254_);
lean_dec(v_i_1249_);
v___x_1257_ = l_Lean_IR_Checker_checkObjType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1257_;
}
case 10:
{
lean_object* v_types_1258_; lean_object* v___x_1259_; uint8_t v___x_1260_; 
v_types_1258_ = lean_ctor_get(v_a_1252_, 1);
lean_inc_ref(v_types_1258_);
lean_dec_ref_known(v_a_1252_, 2);
v___x_1259_ = lean_array_get_size(v_types_1258_);
v___x_1260_ = lean_nat_dec_lt(v_i_1249_, v___x_1259_);
if (v___x_1260_ == 0)
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
lean_dec_ref(v_types_1258_);
lean_del_object(v___x_1254_);
lean_dec(v_i_1249_);
lean_dec(v_ty_1179_);
v___x_1261_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__5));
v___x_1262_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1261_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1262_;
}
else
{
lean_object* v___x_1263_; uint8_t v___x_1264_; 
v___x_1263_ = lean_array_fget(v_types_1258_, v_i_1249_);
lean_dec(v_i_1249_);
lean_dec_ref(v_types_1258_);
v___x_1264_ = l_Lean_IR_instBEqIRType_beq(v___x_1263_, v_ty_1179_);
lean_dec(v_ty_1179_);
lean_dec(v___x_1263_);
if (v___x_1264_ == 0)
{
lean_object* v___x_1265_; lean_object* v___x_1266_; 
lean_del_object(v___x_1254_);
v___x_1265_ = ((lean_object*)(l_Lean_IR_Checker_checkEqTypes___closed__0));
v___x_1266_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1265_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1266_;
}
else
{
lean_object* v___x_1267_; lean_object* v___x_1269_; 
v___x_1267_ = lean_box(0);
if (v_isShared_1255_ == 0)
{
lean_ctor_set(v___x_1254_, 0, v___x_1267_);
v___x_1269_ = v___x_1254_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1270_; 
v_reuseFailAlloc_1270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1270_, 0, v___x_1267_);
v___x_1269_ = v_reuseFailAlloc_1270_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
return v___x_1269_;
}
}
}
}
case 11:
{
lean_object* v_types_1271_; lean_object* v___x_1272_; uint8_t v___x_1273_; 
v_types_1271_ = lean_ctor_get(v_a_1252_, 1);
lean_inc_ref(v_types_1271_);
lean_dec_ref_known(v_a_1252_, 2);
v___x_1272_ = lean_array_get_size(v_types_1271_);
v___x_1273_ = lean_nat_dec_lt(v_i_1249_, v___x_1272_);
if (v___x_1273_ == 0)
{
lean_object* v___x_1274_; lean_object* v___x_1275_; 
lean_dec_ref(v_types_1271_);
lean_del_object(v___x_1254_);
lean_dec(v_i_1249_);
lean_dec(v_ty_1179_);
v___x_1274_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__5));
v___x_1275_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1274_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1275_;
}
else
{
lean_object* v___x_1276_; uint8_t v___x_1277_; 
v___x_1276_ = lean_array_fget(v_types_1271_, v_i_1249_);
lean_dec(v_i_1249_);
lean_dec_ref(v_types_1271_);
v___x_1277_ = l_Lean_IR_instBEqIRType_beq(v___x_1276_, v_ty_1179_);
lean_dec(v_ty_1179_);
lean_dec(v___x_1276_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1278_; lean_object* v___x_1279_; 
lean_del_object(v___x_1254_);
v___x_1278_ = ((lean_object*)(l_Lean_IR_Checker_checkEqTypes___closed__0));
v___x_1279_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1278_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1279_;
}
else
{
lean_object* v___x_1280_; lean_object* v___x_1282_; 
v___x_1280_ = lean_box(0);
if (v_isShared_1255_ == 0)
{
lean_ctor_set(v___x_1254_, 0, v___x_1280_);
v___x_1282_ = v___x_1254_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v___x_1280_);
v___x_1282_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
return v___x_1282_;
}
}
}
}
case 12:
{
lean_object* v___x_1284_; lean_object* v___x_1286_; 
lean_dec(v_i_1249_);
lean_dec(v_ty_1179_);
v___x_1284_ = lean_box(0);
if (v_isShared_1255_ == 0)
{
lean_ctor_set(v___x_1254_, 0, v___x_1284_);
v___x_1286_ = v___x_1254_;
goto v_reusejp_1285_;
}
else
{
lean_object* v_reuseFailAlloc_1287_; 
v_reuseFailAlloc_1287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1287_, 0, v___x_1284_);
v___x_1286_ = v_reuseFailAlloc_1287_;
goto v_reusejp_1285_;
}
v_reusejp_1285_:
{
return v___x_1286_;
}
}
default: 
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; 
lean_del_object(v___x_1254_);
lean_dec(v_i_1249_);
lean_dec(v_ty_1179_);
v___x_1288_ = ((lean_object*)(l_Lean_IR_Checker_checkExpr___closed__6));
v___x_1289_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_a_1252_);
v___x_1290_ = l_Std_Format_defWidth;
v___x_1291_ = lean_unsigned_to_nat(0u);
v___x_1292_ = l_Std_Format_pretty(v___x_1289_, v___x_1290_, v___x_1291_, v___x_1291_);
v___x_1293_ = lean_string_append(v___x_1288_, v___x_1292_);
lean_dec_ref(v___x_1292_);
v___x_1294_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v___x_1295_ = lean_string_append(v___x_1293_, v___x_1294_);
v___x_1296_ = l_Lean_IR_Checker_throwCheckerError___redArg(v___x_1295_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1296_;
}
}
}
}
else
{
lean_object* v_a_1298_; lean_object* v___x_1300_; uint8_t v_isShared_1301_; uint8_t v_isSharedCheck_1305_; 
lean_dec(v_i_1249_);
lean_dec(v_ty_1179_);
v_a_1298_ = lean_ctor_get(v___x_1251_, 0);
v_isSharedCheck_1305_ = !lean_is_exclusive(v___x_1251_);
if (v_isSharedCheck_1305_ == 0)
{
v___x_1300_ = v___x_1251_;
v_isShared_1301_ = v_isSharedCheck_1305_;
goto v_resetjp_1299_;
}
else
{
lean_inc(v_a_1298_);
lean_dec(v___x_1251_);
v___x_1300_ = lean_box(0);
v_isShared_1301_ = v_isSharedCheck_1305_;
goto v_resetjp_1299_;
}
v_resetjp_1299_:
{
lean_object* v___x_1303_; 
if (v_isShared_1301_ == 0)
{
v___x_1303_ = v___x_1300_;
goto v_reusejp_1302_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v_a_1298_);
v___x_1303_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1302_;
}
v_reusejp_1302_:
{
return v___x_1303_;
}
}
}
}
case 4:
{
lean_object* v_x_1306_; lean_object* v___x_1307_; 
v_x_1306_ = lean_ctor_get(v_e_1180_, 1);
lean_inc(v_x_1306_);
lean_dec_ref_known(v_e_1180_, 2);
v___x_1307_ = l_Lean_IR_Checker_checkObjVar(v_x_1306_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec(v_x_1306_);
if (lean_ptr_tag(v___x_1307_) == 0)
{
lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1326_; 
v_isSharedCheck_1326_ = !lean_is_exclusive(v___x_1307_);
if (v_isSharedCheck_1326_ == 0)
{
lean_object* v_unused_1327_; 
v_unused_1327_ = lean_ctor_get(v___x_1307_, 0);
lean_dec(v_unused_1327_);
v___x_1309_ = v___x_1307_;
v_isShared_1310_ = v_isSharedCheck_1326_;
goto v_resetjp_1308_;
}
else
{
lean_dec(v___x_1307_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1326_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1311_; uint8_t v___x_1312_; 
v___x_1311_ = lean_box(5);
v___x_1312_ = l_Lean_IR_instBEqIRType_beq(v_ty_1179_, v___x_1311_);
if (v___x_1312_ == 0)
{
lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v_msg_1320_; lean_object* v___x_1321_; 
lean_del_object(v___x_1309_);
v___x_1313_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_1314_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_ty_1179_);
v___x_1315_ = l_Std_Format_defWidth;
v___x_1316_ = lean_unsigned_to_nat(0u);
v___x_1317_ = l_Std_Format_pretty(v___x_1314_, v___x_1315_, v___x_1316_, v___x_1316_);
v___x_1318_ = lean_string_append(v___x_1313_, v___x_1317_);
lean_dec_ref(v___x_1317_);
v___x_1319_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_1320_ = lean_string_append(v___x_1318_, v___x_1319_);
v___x_1321_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_1320_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1321_;
}
else
{
lean_object* v___x_1322_; lean_object* v___x_1324_; 
lean_dec(v_ty_1179_);
v___x_1322_ = lean_box(0);
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 0, v___x_1322_);
v___x_1324_ = v___x_1309_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v___x_1322_);
v___x_1324_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
return v___x_1324_;
}
}
}
}
else
{
lean_dec(v_ty_1179_);
return v___x_1307_;
}
}
case 5:
{
lean_object* v_x_1328_; lean_object* v___x_1329_; 
v_x_1328_ = lean_ctor_get(v_e_1180_, 2);
lean_inc(v_x_1328_);
lean_dec_ref_known(v_e_1180_, 3);
v___x_1329_ = l_Lean_IR_Checker_checkObjVar(v_x_1328_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec(v_x_1328_);
if (lean_ptr_tag(v___x_1329_) == 0)
{
lean_object* v___x_1330_; 
lean_dec_ref_known(v___x_1329_, 1);
v___x_1330_ = l_Lean_IR_Checker_checkScalarType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1330_;
}
else
{
lean_dec(v_ty_1179_);
return v___x_1329_;
}
}
case 6:
{
lean_object* v_c_1331_; lean_object* v_ys_1332_; lean_object* v___x_1333_; 
lean_dec(v_ty_1179_);
v_c_1331_ = lean_ctor_get(v_e_1180_, 0);
lean_inc(v_c_1331_);
v_ys_1332_ = lean_ctor_get(v_e_1180_, 1);
lean_inc_ref(v_ys_1332_);
lean_dec_ref_known(v_e_1180_, 3);
v___x_1333_ = l_Lean_IR_Checker_checkFullApp(v_c_1331_, v_ys_1332_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec_ref(v_ys_1332_);
return v___x_1333_;
}
case 7:
{
lean_object* v_c_1334_; lean_object* v_ys_1335_; lean_object* v___x_1336_; 
v_c_1334_ = lean_ctor_get(v_e_1180_, 0);
lean_inc(v_c_1334_);
v_ys_1335_ = lean_ctor_get(v_e_1180_, 1);
lean_inc_ref(v_ys_1335_);
lean_dec_ref_known(v_e_1180_, 3);
v___x_1336_ = l_Lean_IR_Checker_checkPartialApp(v_c_1334_, v_ys_1335_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec_ref(v_ys_1335_);
if (lean_ptr_tag(v___x_1336_) == 0)
{
lean_object* v___x_1337_; 
lean_dec_ref_known(v___x_1336_, 1);
v___x_1337_ = l_Lean_IR_Checker_checkObjType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1337_;
}
else
{
lean_dec(v_ty_1179_);
return v___x_1336_;
}
}
case 8:
{
lean_object* v_x_1338_; lean_object* v_ys_1339_; lean_object* v___x_1340_; 
v_x_1338_ = lean_ctor_get(v_e_1180_, 0);
lean_inc(v_x_1338_);
v_ys_1339_ = lean_ctor_get(v_e_1180_, 1);
lean_inc_ref(v_ys_1339_);
lean_dec_ref_known(v_e_1180_, 2);
v___x_1340_ = l_Lean_IR_Checker_checkObjVar(v_x_1338_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec(v_x_1338_);
if (lean_ptr_tag(v___x_1340_) == 0)
{
lean_object* v___x_1341_; 
lean_dec_ref_known(v___x_1340_, 1);
v___x_1341_ = l_Lean_IR_Checker_checkArgs(v_ys_1339_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec_ref(v_ys_1339_);
if (lean_ptr_tag(v___x_1341_) == 0)
{
lean_object* v___x_1342_; 
lean_dec_ref_known(v___x_1341_, 1);
v___x_1342_ = l_Lean_IR_Checker_checkObjType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1342_;
}
else
{
lean_dec(v_ty_1179_);
return v___x_1341_;
}
}
else
{
lean_dec_ref(v_ys_1339_);
lean_dec(v_ty_1179_);
return v___x_1340_;
}
}
case 9:
{
lean_object* v_ty_1343_; lean_object* v_x_1344_; lean_object* v___x_1345_; 
v_ty_1343_ = lean_ctor_get(v_e_1180_, 0);
lean_inc(v_ty_1343_);
v_x_1344_ = lean_ctor_get(v_e_1180_, 1);
lean_inc(v_x_1344_);
lean_dec_ref_known(v_e_1180_, 2);
v___x_1345_ = l_Lean_IR_Checker_checkObjType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
if (lean_ptr_tag(v___x_1345_) == 0)
{
lean_object* v___x_1346_; 
lean_dec_ref_known(v___x_1345_, 1);
v___x_1346_ = l_Lean_IR_Checker_checkScalarVar(v_x_1344_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
if (lean_ptr_tag(v___x_1346_) == 0)
{
lean_object* v___x_1347_; 
lean_dec_ref_known(v___x_1346_, 1);
v___x_1347_ = l_Lean_IR_Checker_getType(v_x_1344_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec(v_x_1344_);
if (lean_ptr_tag(v___x_1347_) == 0)
{
lean_object* v_a_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1366_; 
v_a_1348_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1366_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1366_ == 0)
{
v___x_1350_ = v___x_1347_;
v_isShared_1351_ = v_isSharedCheck_1366_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_a_1348_);
lean_dec(v___x_1347_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1366_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
uint8_t v___x_1352_; 
v___x_1352_ = l_Lean_IR_instBEqIRType_beq(v_a_1348_, v_ty_1343_);
lean_dec(v_ty_1343_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v_msg_1360_; lean_object* v___x_1361_; 
lean_del_object(v___x_1350_);
v___x_1353_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_1354_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_a_1348_);
v___x_1355_ = l_Std_Format_defWidth;
v___x_1356_ = lean_unsigned_to_nat(0u);
v___x_1357_ = l_Std_Format_pretty(v___x_1354_, v___x_1355_, v___x_1356_, v___x_1356_);
v___x_1358_ = lean_string_append(v___x_1353_, v___x_1357_);
lean_dec_ref(v___x_1357_);
v___x_1359_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_1360_ = lean_string_append(v___x_1358_, v___x_1359_);
v___x_1361_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_1360_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1361_;
}
else
{
lean_object* v___x_1362_; lean_object* v___x_1364_; 
lean_dec(v_a_1348_);
v___x_1362_ = lean_box(0);
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 0, v___x_1362_);
v___x_1364_ = v___x_1350_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v___x_1362_);
v___x_1364_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
return v___x_1364_;
}
}
}
}
else
{
lean_object* v_a_1367_; lean_object* v___x_1369_; uint8_t v_isShared_1370_; uint8_t v_isSharedCheck_1374_; 
lean_dec(v_ty_1343_);
v_a_1367_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1374_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1369_ = v___x_1347_;
v_isShared_1370_ = v_isSharedCheck_1374_;
goto v_resetjp_1368_;
}
else
{
lean_inc(v_a_1367_);
lean_dec(v___x_1347_);
v___x_1369_ = lean_box(0);
v_isShared_1370_ = v_isSharedCheck_1374_;
goto v_resetjp_1368_;
}
v_resetjp_1368_:
{
lean_object* v___x_1372_; 
if (v_isShared_1370_ == 0)
{
v___x_1372_ = v___x_1369_;
goto v_reusejp_1371_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_a_1367_);
v___x_1372_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1371_;
}
v_reusejp_1371_:
{
return v___x_1372_;
}
}
}
}
else
{
lean_dec(v_x_1344_);
lean_dec(v_ty_1343_);
return v___x_1346_;
}
}
else
{
lean_dec(v_x_1344_);
lean_dec(v_ty_1343_);
return v___x_1345_;
}
}
case 10:
{
lean_object* v_x_1375_; lean_object* v___x_1376_; 
v_x_1375_ = lean_ctor_get(v_e_1180_, 0);
lean_inc(v_x_1375_);
lean_dec_ref_known(v_e_1180_, 1);
v___x_1376_ = l_Lean_IR_Checker_checkScalarType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
if (lean_ptr_tag(v___x_1376_) == 0)
{
lean_object* v___x_1377_; 
lean_dec_ref_known(v___x_1376_, 1);
v___x_1377_ = l_Lean_IR_Checker_checkObjVar(v_x_1375_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec(v_x_1375_);
return v___x_1377_;
}
else
{
lean_dec(v_x_1375_);
return v___x_1376_;
}
}
case 11:
{
lean_object* v_v_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1388_; 
v_v_1378_ = lean_ctor_get(v_e_1180_, 0);
v_isSharedCheck_1388_ = !lean_is_exclusive(v_e_1180_);
if (v_isSharedCheck_1388_ == 0)
{
v___x_1380_ = v_e_1180_;
v_isShared_1381_ = v_isSharedCheck_1388_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_v_1378_);
lean_dec(v_e_1180_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1388_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
switch(lean_ptr_tag(v_v_1378_))
{
case 1:
{
lean_object* v___x_1382_; 
lean_dec_ref_known(v_v_1378_, 1);
lean_del_object(v___x_1380_);
v___x_1382_ = l_Lean_IR_Checker_checkObjType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1382_;
}
case 2:
{
lean_object* v___x_1383_; 
lean_dec_ref_known(v_v_1378_, 1);
lean_del_object(v___x_1380_);
v___x_1383_ = l_Lean_IR_Checker_checkObjType(v_ty_1179_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1383_;
}
default: 
{
lean_object* v___x_1384_; lean_object* v___x_1386_; 
lean_dec_ref(v_v_1378_);
lean_dec(v_ty_1179_);
v___x_1384_ = lean_box(0);
if (v_isShared_1381_ == 0)
{
lean_ctor_set_tag(v___x_1380_, 0);
lean_ctor_set(v___x_1380_, 0, v___x_1384_);
v___x_1386_ = v___x_1380_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v___x_1384_);
v___x_1386_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
return v___x_1386_;
}
}
}
}
}
case 12:
{
lean_object* v_x_1389_; lean_object* v___x_1390_; 
v_x_1389_ = lean_ctor_get(v_e_1180_, 0);
lean_inc(v_x_1389_);
lean_dec_ref_known(v_e_1180_, 1);
v___x_1390_ = l_Lean_IR_Checker_checkObjVar(v_x_1389_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
lean_dec(v_x_1389_);
if (lean_ptr_tag(v___x_1390_) == 0)
{
lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1409_; 
v_isSharedCheck_1409_ = !lean_is_exclusive(v___x_1390_);
if (v_isSharedCheck_1409_ == 0)
{
lean_object* v_unused_1410_; 
v_unused_1410_ = lean_ctor_get(v___x_1390_, 0);
lean_dec(v_unused_1410_);
v___x_1392_ = v___x_1390_;
v_isShared_1393_ = v_isSharedCheck_1409_;
goto v_resetjp_1391_;
}
else
{
lean_dec(v___x_1390_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1409_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v___x_1394_; uint8_t v___x_1395_; 
v___x_1394_ = lean_box(1);
v___x_1395_ = l_Lean_IR_instBEqIRType_beq(v_ty_1179_, v___x_1394_);
if (v___x_1395_ == 0)
{
lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v_msg_1403_; lean_object* v___x_1404_; 
lean_del_object(v___x_1392_);
v___x_1396_ = ((lean_object*)(l_Lean_IR_Checker_checkType___closed__0));
v___x_1397_ = l___private_Lean_Compiler_IR_Format_0__Lean_IR_formatIRType(v_ty_1179_);
v___x_1398_ = l_Std_Format_defWidth;
v___x_1399_ = lean_unsigned_to_nat(0u);
v___x_1400_ = l_Std_Format_pretty(v___x_1397_, v___x_1398_, v___x_1399_, v___x_1399_);
v___x_1401_ = lean_string_append(v___x_1396_, v___x_1400_);
lean_dec_ref(v___x_1400_);
v___x_1402_ = ((lean_object*)(l_Lean_IR_Checker_checkVar___closed__2));
v_msg_1403_ = lean_string_append(v___x_1401_, v___x_1402_);
v___x_1404_ = l_Lean_IR_Checker_throwCheckerError___redArg(v_msg_1403_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_);
return v___x_1404_;
}
else
{
lean_object* v___x_1405_; lean_object* v___x_1407_; 
lean_dec(v_ty_1179_);
v___x_1405_ = lean_box(0);
if (v_isShared_1393_ == 0)
{
lean_ctor_set(v___x_1392_, 0, v___x_1405_);
v___x_1407_ = v___x_1392_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v___x_1405_);
v___x_1407_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
return v___x_1407_;
}
}
}
}
else
{
lean_dec(v_ty_1179_);
return v___x_1390_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkExpr___boxed(lean_object* v_ty_1411_, lean_object* v_e_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_){
_start:
{
lean_object* v_res_1418_; 
v_res_1418_ = l_Lean_IR_Checker_checkExpr(v_ty_1411_, v_e_1412_, v_a_1413_, v_a_1414_, v_a_1415_, v_a_1416_);
lean_dec(v_a_1416_);
lean_dec_ref(v_a_1415_);
lean_dec(v_a_1414_);
lean_dec_ref(v_a_1413_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams___lam__0(lean_object* v_ctx_1419_, lean_object* v_p_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
lean_object* v_x_1426_; lean_object* v___x_1427_; 
v_x_1426_ = lean_ctor_get(v_p_1420_, 0);
lean_inc(v_x_1426_);
v___x_1427_ = l_Lean_IR_Checker_markVar(v_x_1426_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_);
if (lean_ptr_tag(v___x_1427_) == 0)
{
lean_object* v___x_1429_; uint8_t v_isShared_1430_; uint8_t v_isSharedCheck_1435_; 
v_isSharedCheck_1435_ = !lean_is_exclusive(v___x_1427_);
if (v_isSharedCheck_1435_ == 0)
{
lean_object* v_unused_1436_; 
v_unused_1436_ = lean_ctor_get(v___x_1427_, 0);
lean_dec(v_unused_1436_);
v___x_1429_ = v___x_1427_;
v_isShared_1430_ = v_isSharedCheck_1435_;
goto v_resetjp_1428_;
}
else
{
lean_dec(v___x_1427_);
v___x_1429_ = lean_box(0);
v_isShared_1430_ = v_isSharedCheck_1435_;
goto v_resetjp_1428_;
}
v_resetjp_1428_:
{
lean_object* v___x_1431_; lean_object* v___x_1433_; 
v___x_1431_ = l_Lean_IR_LocalContext_addParam(v_ctx_1419_, v_p_1420_);
if (v_isShared_1430_ == 0)
{
lean_ctor_set(v___x_1429_, 0, v___x_1431_);
v___x_1433_ = v___x_1429_;
goto v_reusejp_1432_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1431_);
v___x_1433_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1432_;
}
v_reusejp_1432_:
{
return v___x_1433_;
}
}
}
else
{
lean_object* v_a_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1444_; 
lean_dec_ref(v_p_1420_);
lean_dec_ref(v_ctx_1419_);
v_a_1437_ = lean_ctor_get(v___x_1427_, 0);
v_isSharedCheck_1444_ = !lean_is_exclusive(v___x_1427_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1439_ = v___x_1427_;
v_isShared_1440_ = v_isSharedCheck_1444_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_a_1437_);
lean_dec(v___x_1427_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1444_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v___x_1442_; 
if (v_isShared_1440_ == 0)
{
v___x_1442_ = v___x_1439_;
goto v_reusejp_1441_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v_a_1437_);
v___x_1442_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1441_;
}
v_reusejp_1441_:
{
return v___x_1442_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams___lam__0___boxed(lean_object* v_ctx_1445_, lean_object* v_p_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l_Lean_IR_Checker_withParams___lam__0(v_ctx_1445_, v_p_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_);
lean_dec(v___y_1450_);
lean_dec_ref(v___y_1449_);
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
return v_res_1452_;
}
}
static lean_object* _init_l_Lean_IR_Checker_withParams___closed__0(void){
_start:
{
lean_object* v___x_1453_; 
v___x_1453_ = l_instMonadEIO___redArg();
return v___x_1453_;
}
}
static lean_object* _init_l_Lean_IR_Checker_withParams___closed__1(void){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1454_ = lean_obj_once(&l_Lean_IR_Checker_withParams___closed__0, &l_Lean_IR_Checker_withParams___closed__0_once, _init_l_Lean_IR_Checker_withParams___closed__0);
v___x_1455_ = l_StateRefT_x27_instMonad___redArg(v___x_1454_);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams(lean_object* v_ps_1459_, lean_object* v_k_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_){
_start:
{
lean_object* v___x_1466_; lean_object* v_toApplicative_1467_; lean_object* v_toFunctor_1468_; lean_object* v_toSeq_1469_; lean_object* v_toSeqLeft_1470_; lean_object* v_toSeqRight_1471_; lean_object* v___f_1472_; lean_object* v___f_1473_; lean_object* v___f_1474_; lean_object* v___f_1475_; lean_object* v___x_1476_; lean_object* v___f_1477_; lean_object* v___f_1478_; lean_object* v___f_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v_localCtx_1484_; lean_object* v_currentDecl_1485_; lean_object* v_decls_1486_; lean_object* v_a_1488_; lean_object* v___x_1491_; lean_object* v___x_1492_; uint8_t v___x_1493_; 
v___x_1466_ = lean_obj_once(&l_Lean_IR_Checker_withParams___closed__1, &l_Lean_IR_Checker_withParams___closed__1_once, _init_l_Lean_IR_Checker_withParams___closed__1);
v_toApplicative_1467_ = lean_ctor_get(v___x_1466_, 0);
v_toFunctor_1468_ = lean_ctor_get(v_toApplicative_1467_, 0);
v_toSeq_1469_ = lean_ctor_get(v_toApplicative_1467_, 2);
v_toSeqLeft_1470_ = lean_ctor_get(v_toApplicative_1467_, 3);
v_toSeqRight_1471_ = lean_ctor_get(v_toApplicative_1467_, 4);
v___f_1472_ = ((lean_object*)(l_Lean_IR_Checker_withParams___closed__2));
v___f_1473_ = ((lean_object*)(l_Lean_IR_Checker_withParams___closed__3));
lean_inc_ref_n(v_toFunctor_1468_, 2);
v___f_1474_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1474_, 0, v_toFunctor_1468_);
v___f_1475_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1475_, 0, v_toFunctor_1468_);
v___x_1476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1476_, 0, v___f_1474_);
lean_ctor_set(v___x_1476_, 1, v___f_1475_);
lean_inc(v_toSeqRight_1471_);
v___f_1477_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1477_, 0, v_toSeqRight_1471_);
lean_inc(v_toSeqLeft_1470_);
v___f_1478_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1478_, 0, v_toSeqLeft_1470_);
lean_inc(v_toSeq_1469_);
v___f_1479_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1479_, 0, v_toSeq_1469_);
v___x_1480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1476_);
lean_ctor_set(v___x_1480_, 1, v___f_1472_);
lean_ctor_set(v___x_1480_, 2, v___f_1479_);
lean_ctor_set(v___x_1480_, 3, v___f_1478_);
lean_ctor_set(v___x_1480_, 4, v___f_1477_);
v___x_1481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1480_);
lean_ctor_set(v___x_1481_, 1, v___f_1473_);
v___x_1482_ = l_StateRefT_x27_instMonad___redArg(v___x_1481_);
v___x_1483_ = l_ReaderT_instMonad___redArg(v___x_1482_);
v_localCtx_1484_ = lean_ctor_get(v_a_1461_, 0);
v_currentDecl_1485_ = lean_ctor_get(v_a_1461_, 1);
v_decls_1486_ = lean_ctor_get(v_a_1461_, 2);
v___x_1491_ = lean_unsigned_to_nat(0u);
v___x_1492_ = lean_array_get_size(v_ps_1459_);
v___x_1493_ = lean_nat_dec_lt(v___x_1491_, v___x_1492_);
if (v___x_1493_ == 0)
{
lean_dec_ref(v___x_1483_);
lean_dec_ref(v_ps_1459_);
lean_inc_ref(v_localCtx_1484_);
v_a_1488_ = v_localCtx_1484_;
goto v___jp_1487_;
}
else
{
lean_object* v___f_1494_; size_t v___x_1495_; size_t v___x_1496_; lean_object* v___x_756__overap_1497_; lean_object* v___x_1498_; 
v___f_1494_ = ((lean_object*)(l_Lean_IR_Checker_withParams___closed__4));
v___x_1495_ = ((size_t)0ULL);
v___x_1496_ = lean_usize_of_nat(v___x_1492_);
lean_inc_ref(v_localCtx_1484_);
v___x_756__overap_1497_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1483_, v___f_1494_, v_ps_1459_, v___x_1495_, v___x_1496_, v_localCtx_1484_);
lean_inc(v_a_1464_);
lean_inc_ref(v_a_1463_);
lean_inc(v_a_1462_);
lean_inc_ref(v_a_1461_);
v___x_1498_ = lean_apply_5(v___x_756__overap_1497_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, lean_box(0));
if (lean_ptr_tag(v___x_1498_) == 0)
{
lean_object* v_a_1499_; 
v_a_1499_ = lean_ctor_get(v___x_1498_, 0);
lean_inc(v_a_1499_);
lean_dec_ref_known(v___x_1498_, 1);
v_a_1488_ = v_a_1499_;
goto v___jp_1487_;
}
else
{
lean_object* v_a_1500_; lean_object* v___x_1502_; uint8_t v_isShared_1503_; uint8_t v_isSharedCheck_1507_; 
lean_dec_ref(v_k_1460_);
v_a_1500_ = lean_ctor_get(v___x_1498_, 0);
v_isSharedCheck_1507_ = !lean_is_exclusive(v___x_1498_);
if (v_isSharedCheck_1507_ == 0)
{
v___x_1502_ = v___x_1498_;
v_isShared_1503_ = v_isSharedCheck_1507_;
goto v_resetjp_1501_;
}
else
{
lean_inc(v_a_1500_);
lean_dec(v___x_1498_);
v___x_1502_ = lean_box(0);
v_isShared_1503_ = v_isSharedCheck_1507_;
goto v_resetjp_1501_;
}
v_resetjp_1501_:
{
lean_object* v___x_1505_; 
if (v_isShared_1503_ == 0)
{
v___x_1505_ = v___x_1502_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v_a_1500_);
v___x_1505_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
return v___x_1505_;
}
}
}
}
v___jp_1487_:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; 
lean_inc_ref(v_decls_1486_);
lean_inc_ref(v_currentDecl_1485_);
v___x_1489_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1489_, 0, v_a_1488_);
lean_ctor_set(v___x_1489_, 1, v_currentDecl_1485_);
lean_ctor_set(v___x_1489_, 2, v_decls_1486_);
lean_inc(v_a_1464_);
lean_inc_ref(v_a_1463_);
lean_inc(v_a_1462_);
v___x_1490_ = lean_apply_5(v_k_1460_, v___x_1489_, v_a_1462_, v_a_1463_, v_a_1464_, lean_box(0));
return v___x_1490_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_withParams___boxed(lean_object* v_ps_1508_, lean_object* v_k_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l_Lean_IR_Checker_withParams(v_ps_1508_, v_k_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_);
lean_dec(v_a_1513_);
lean_dec_ref(v_a_1512_);
lean_dec(v_a_1511_);
lean_dec_ref(v_a_1510_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(lean_object* v_as_1516_, size_t v_i_1517_, size_t v_stop_1518_, lean_object* v_b_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_){
_start:
{
uint8_t v___x_1525_; 
v___x_1525_ = lean_usize_dec_eq(v_i_1517_, v_stop_1518_);
if (v___x_1525_ == 0)
{
lean_object* v___x_1526_; lean_object* v_x_1527_; lean_object* v___x_1528_; 
v___x_1526_ = lean_array_uget_borrowed(v_as_1516_, v_i_1517_);
v_x_1527_ = lean_ctor_get(v___x_1526_, 0);
lean_inc(v_x_1527_);
v___x_1528_ = l_Lean_IR_Checker_markVar(v_x_1527_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
if (lean_ptr_tag(v___x_1528_) == 0)
{
lean_object* v___x_1529_; size_t v___x_1530_; size_t v___x_1531_; 
lean_dec_ref_known(v___x_1528_, 1);
lean_inc(v___x_1526_);
v___x_1529_ = l_Lean_IR_LocalContext_addParam(v_b_1519_, v___x_1526_);
v___x_1530_ = ((size_t)1ULL);
v___x_1531_ = lean_usize_add(v_i_1517_, v___x_1530_);
v_i_1517_ = v___x_1531_;
v_b_1519_ = v___x_1529_;
goto _start;
}
else
{
lean_object* v_a_1533_; lean_object* v___x_1535_; uint8_t v_isShared_1536_; uint8_t v_isSharedCheck_1540_; 
lean_dec_ref(v_b_1519_);
v_a_1533_ = lean_ctor_get(v___x_1528_, 0);
v_isSharedCheck_1540_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1540_ == 0)
{
v___x_1535_ = v___x_1528_;
v_isShared_1536_ = v_isSharedCheck_1540_;
goto v_resetjp_1534_;
}
else
{
lean_inc(v_a_1533_);
lean_dec(v___x_1528_);
v___x_1535_ = lean_box(0);
v_isShared_1536_ = v_isSharedCheck_1540_;
goto v_resetjp_1534_;
}
v_resetjp_1534_:
{
lean_object* v___x_1538_; 
if (v_isShared_1536_ == 0)
{
v___x_1538_ = v___x_1535_;
goto v_reusejp_1537_;
}
else
{
lean_object* v_reuseFailAlloc_1539_; 
v_reuseFailAlloc_1539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1539_, 0, v_a_1533_);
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
else
{
lean_object* v___x_1541_; 
v___x_1541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1541_, 0, v_b_1519_);
return v___x_1541_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0___boxed(lean_object* v_as_1542_, lean_object* v_i_1543_, lean_object* v_stop_1544_, lean_object* v_b_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_){
_start:
{
size_t v_i_boxed_1551_; size_t v_stop_boxed_1552_; lean_object* v_res_1553_; 
v_i_boxed_1551_ = lean_unbox_usize(v_i_1543_);
lean_dec(v_i_1543_);
v_stop_boxed_1552_ = lean_unbox_usize(v_stop_1544_);
lean_dec(v_stop_1544_);
v_res_1553_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(v_as_1542_, v_i_boxed_1551_, v_stop_boxed_1552_, v_b_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
lean_dec(v___y_1549_);
lean_dec_ref(v___y_1548_);
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
lean_dec_ref(v_as_1542_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFnBody(lean_object* v_fnBody_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_){
_start:
{
lean_object* v_x_1561_; lean_object* v_b_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1566_; 
switch(lean_obj_tag(v_fnBody_1554_))
{
case 0:
{
lean_object* v_x_1569_; lean_object* v_ty_1570_; lean_object* v_e_1571_; lean_object* v_b_1572_; lean_object* v___x_1573_; 
v_x_1569_ = lean_ctor_get(v_fnBody_1554_, 0);
lean_inc(v_x_1569_);
v_ty_1570_ = lean_ctor_get(v_fnBody_1554_, 1);
lean_inc_n(v_ty_1570_, 2);
v_e_1571_ = lean_ctor_get(v_fnBody_1554_, 2);
lean_inc_ref_n(v_e_1571_, 2);
v_b_1572_ = lean_ctor_get(v_fnBody_1554_, 3);
lean_inc(v_b_1572_);
lean_dec_ref_known(v_fnBody_1554_, 4);
v___x_1573_ = l_Lean_IR_Checker_checkExpr(v_ty_1570_, v_e_1571_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
if (lean_ptr_tag(v___x_1573_) == 0)
{
lean_object* v___x_1574_; 
lean_dec_ref_known(v___x_1573_, 1);
lean_inc(v_x_1569_);
v___x_1574_ = l_Lean_IR_Checker_markVar(v_x_1569_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
if (lean_ptr_tag(v___x_1574_) == 0)
{
lean_object* v_localCtx_1575_; lean_object* v_currentDecl_1576_; lean_object* v_decls_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; 
lean_dec_ref_known(v___x_1574_, 1);
v_localCtx_1575_ = lean_ctor_get(v_a_1555_, 0);
lean_inc_ref(v_localCtx_1575_);
v_currentDecl_1576_ = lean_ctor_get(v_a_1555_, 1);
lean_inc_ref(v_currentDecl_1576_);
v_decls_1577_ = lean_ctor_get(v_a_1555_, 2);
lean_inc_ref(v_decls_1577_);
lean_dec_ref(v_a_1555_);
v___x_1578_ = l_Lean_IR_LocalContext_addLocal(v_localCtx_1575_, v_x_1569_, v_ty_1570_, v_e_1571_);
v___x_1579_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1578_);
lean_ctor_set(v___x_1579_, 1, v_currentDecl_1576_);
lean_ctor_set(v___x_1579_, 2, v_decls_1577_);
v_fnBody_1554_ = v_b_1572_;
v_a_1555_ = v___x_1579_;
goto _start;
}
else
{
lean_dec(v_b_1572_);
lean_dec_ref(v_e_1571_);
lean_dec(v_ty_1570_);
lean_dec(v_x_1569_);
lean_dec_ref(v_a_1555_);
return v___x_1574_;
}
}
else
{
lean_dec(v_b_1572_);
lean_dec_ref(v_e_1571_);
lean_dec(v_ty_1570_);
lean_dec(v_x_1569_);
lean_dec_ref(v_a_1555_);
return v___x_1573_;
}
}
case 1:
{
lean_object* v_j_1581_; lean_object* v_xs_1582_; lean_object* v_v_1583_; lean_object* v_b_1584_; lean_object* v_a_1586_; lean_object* v___x_1595_; 
v_j_1581_ = lean_ctor_get(v_fnBody_1554_, 0);
lean_inc_n(v_j_1581_, 2);
v_xs_1582_ = lean_ctor_get(v_fnBody_1554_, 1);
lean_inc_ref(v_xs_1582_);
v_v_1583_ = lean_ctor_get(v_fnBody_1554_, 2);
lean_inc(v_v_1583_);
v_b_1584_ = lean_ctor_get(v_fnBody_1554_, 3);
lean_inc(v_b_1584_);
lean_dec_ref_known(v_fnBody_1554_, 4);
v___x_1595_ = l_Lean_IR_Checker_markJP(v_j_1581_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
if (lean_ptr_tag(v___x_1595_) == 0)
{
lean_object* v_localCtx_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; uint8_t v___x_1599_; 
lean_dec_ref_known(v___x_1595_, 1);
v_localCtx_1596_ = lean_ctor_get(v_a_1555_, 0);
v___x_1597_ = lean_unsigned_to_nat(0u);
v___x_1598_ = lean_array_get_size(v_xs_1582_);
v___x_1599_ = lean_nat_dec_lt(v___x_1597_, v___x_1598_);
if (v___x_1599_ == 0)
{
lean_inc_ref(v_localCtx_1596_);
v_a_1586_ = v_localCtx_1596_;
goto v___jp_1585_;
}
else
{
size_t v___x_1600_; size_t v___x_1601_; lean_object* v___x_1602_; 
v___x_1600_ = ((size_t)0ULL);
v___x_1601_ = lean_usize_of_nat(v___x_1598_);
lean_inc_ref(v_localCtx_1596_);
v___x_1602_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(v_xs_1582_, v___x_1600_, v___x_1601_, v_localCtx_1596_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
if (lean_ptr_tag(v___x_1602_) == 0)
{
lean_object* v_a_1603_; 
v_a_1603_ = lean_ctor_get(v___x_1602_, 0);
lean_inc(v_a_1603_);
lean_dec_ref_known(v___x_1602_, 1);
v_a_1586_ = v_a_1603_;
goto v___jp_1585_;
}
else
{
lean_object* v_a_1604_; lean_object* v___x_1606_; uint8_t v_isShared_1607_; uint8_t v_isSharedCheck_1611_; 
lean_dec(v_b_1584_);
lean_dec(v_v_1583_);
lean_dec_ref(v_xs_1582_);
lean_dec(v_j_1581_);
lean_dec_ref(v_a_1555_);
v_a_1604_ = lean_ctor_get(v___x_1602_, 0);
v_isSharedCheck_1611_ = !lean_is_exclusive(v___x_1602_);
if (v_isSharedCheck_1611_ == 0)
{
v___x_1606_ = v___x_1602_;
v_isShared_1607_ = v_isSharedCheck_1611_;
goto v_resetjp_1605_;
}
else
{
lean_inc(v_a_1604_);
lean_dec(v___x_1602_);
v___x_1606_ = lean_box(0);
v_isShared_1607_ = v_isSharedCheck_1611_;
goto v_resetjp_1605_;
}
v_resetjp_1605_:
{
lean_object* v___x_1609_; 
if (v_isShared_1607_ == 0)
{
v___x_1609_ = v___x_1606_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v_a_1604_);
v___x_1609_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
return v___x_1609_;
}
}
}
}
}
else
{
lean_dec(v_b_1584_);
lean_dec(v_v_1583_);
lean_dec_ref(v_xs_1582_);
lean_dec(v_j_1581_);
lean_dec_ref(v_a_1555_);
return v___x_1595_;
}
v___jp_1585_:
{
lean_object* v_localCtx_1587_; lean_object* v_currentDecl_1588_; lean_object* v_decls_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; 
v_localCtx_1587_ = lean_ctor_get(v_a_1555_, 0);
lean_inc_ref(v_localCtx_1587_);
v_currentDecl_1588_ = lean_ctor_get(v_a_1555_, 1);
lean_inc_ref_n(v_currentDecl_1588_, 2);
v_decls_1589_ = lean_ctor_get(v_a_1555_, 2);
lean_inc_ref_n(v_decls_1589_, 2);
lean_dec_ref(v_a_1555_);
v___x_1590_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1590_, 0, v_a_1586_);
lean_ctor_set(v___x_1590_, 1, v_currentDecl_1588_);
lean_ctor_set(v___x_1590_, 2, v_decls_1589_);
lean_inc(v_v_1583_);
v___x_1591_ = l_Lean_IR_Checker_checkFnBody(v_v_1583_, v___x_1590_, v_a_1556_, v_a_1557_, v_a_1558_);
if (lean_ptr_tag(v___x_1591_) == 0)
{
lean_object* v___x_1592_; lean_object* v___x_1593_; 
lean_dec_ref_known(v___x_1591_, 1);
v___x_1592_ = l_Lean_IR_LocalContext_addJP(v_localCtx_1587_, v_j_1581_, v_xs_1582_, v_v_1583_);
v___x_1593_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1592_);
lean_ctor_set(v___x_1593_, 1, v_currentDecl_1588_);
lean_ctor_set(v___x_1593_, 2, v_decls_1589_);
v_fnBody_1554_ = v_b_1584_;
v_a_1555_ = v___x_1593_;
goto _start;
}
else
{
lean_dec_ref(v_decls_1589_);
lean_dec_ref(v_currentDecl_1588_);
lean_dec_ref(v_localCtx_1587_);
lean_dec(v_b_1584_);
lean_dec(v_v_1583_);
lean_dec_ref(v_xs_1582_);
lean_dec(v_j_1581_);
return v___x_1591_;
}
}
}
case 2:
{
lean_object* v_x_1612_; lean_object* v_y_1613_; lean_object* v_b_1614_; lean_object* v___x_1615_; 
v_x_1612_ = lean_ctor_get(v_fnBody_1554_, 0);
lean_inc(v_x_1612_);
v_y_1613_ = lean_ctor_get(v_fnBody_1554_, 2);
lean_inc(v_y_1613_);
v_b_1614_ = lean_ctor_get(v_fnBody_1554_, 3);
lean_inc(v_b_1614_);
lean_dec_ref_known(v_fnBody_1554_, 4);
v___x_1615_ = l_Lean_IR_Checker_checkVar(v_x_1612_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec(v_x_1612_);
if (lean_ptr_tag(v___x_1615_) == 0)
{
lean_object* v___x_1616_; 
lean_dec_ref_known(v___x_1615_, 1);
v___x_1616_ = l_Lean_IR_Checker_checkArg(v_y_1613_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec(v_y_1613_);
if (lean_ptr_tag(v___x_1616_) == 0)
{
lean_dec_ref_known(v___x_1616_, 1);
v_fnBody_1554_ = v_b_1614_;
goto _start;
}
else
{
lean_dec(v_b_1614_);
lean_dec_ref(v_a_1555_);
return v___x_1616_;
}
}
else
{
lean_dec(v_b_1614_);
lean_dec(v_y_1613_);
lean_dec_ref(v_a_1555_);
return v___x_1615_;
}
}
case 3:
{
lean_object* v_x_1618_; lean_object* v_b_1619_; lean_object* v___x_1620_; 
v_x_1618_ = lean_ctor_get(v_fnBody_1554_, 0);
lean_inc(v_x_1618_);
v_b_1619_ = lean_ctor_get(v_fnBody_1554_, 2);
lean_inc(v_b_1619_);
lean_dec_ref_known(v_fnBody_1554_, 3);
v___x_1620_ = l_Lean_IR_Checker_checkVar(v_x_1618_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec(v_x_1618_);
if (lean_ptr_tag(v___x_1620_) == 0)
{
lean_dec_ref_known(v___x_1620_, 1);
v_fnBody_1554_ = v_b_1619_;
goto _start;
}
else
{
lean_dec(v_b_1619_);
lean_dec_ref(v_a_1555_);
return v___x_1620_;
}
}
case 4:
{
lean_object* v_x_1622_; lean_object* v_y_1623_; lean_object* v_b_1624_; lean_object* v___x_1625_; 
v_x_1622_ = lean_ctor_get(v_fnBody_1554_, 0);
lean_inc(v_x_1622_);
v_y_1623_ = lean_ctor_get(v_fnBody_1554_, 2);
lean_inc(v_y_1623_);
v_b_1624_ = lean_ctor_get(v_fnBody_1554_, 3);
lean_inc(v_b_1624_);
lean_dec_ref_known(v_fnBody_1554_, 4);
v___x_1625_ = l_Lean_IR_Checker_checkVar(v_x_1622_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec(v_x_1622_);
if (lean_ptr_tag(v___x_1625_) == 0)
{
lean_object* v___x_1626_; 
lean_dec_ref_known(v___x_1625_, 1);
v___x_1626_ = l_Lean_IR_Checker_checkVar(v_y_1623_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec(v_y_1623_);
if (lean_ptr_tag(v___x_1626_) == 0)
{
lean_dec_ref_known(v___x_1626_, 1);
v_fnBody_1554_ = v_b_1624_;
goto _start;
}
else
{
lean_dec(v_b_1624_);
lean_dec_ref(v_a_1555_);
return v___x_1626_;
}
}
else
{
lean_dec(v_b_1624_);
lean_dec(v_y_1623_);
lean_dec_ref(v_a_1555_);
return v___x_1625_;
}
}
case 5:
{
lean_object* v_x_1628_; lean_object* v_y_1629_; lean_object* v_b_1630_; lean_object* v___x_1631_; 
v_x_1628_ = lean_ctor_get(v_fnBody_1554_, 0);
lean_inc(v_x_1628_);
v_y_1629_ = lean_ctor_get(v_fnBody_1554_, 3);
lean_inc(v_y_1629_);
v_b_1630_ = lean_ctor_get(v_fnBody_1554_, 5);
lean_inc(v_b_1630_);
lean_dec_ref_known(v_fnBody_1554_, 6);
v___x_1631_ = l_Lean_IR_Checker_checkVar(v_x_1628_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec(v_x_1628_);
if (lean_ptr_tag(v___x_1631_) == 0)
{
lean_object* v___x_1632_; 
lean_dec_ref_known(v___x_1631_, 1);
v___x_1632_ = l_Lean_IR_Checker_checkVar(v_y_1629_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec(v_y_1629_);
if (lean_ptr_tag(v___x_1632_) == 0)
{
lean_dec_ref_known(v___x_1632_, 1);
v_fnBody_1554_ = v_b_1630_;
goto _start;
}
else
{
lean_dec(v_b_1630_);
lean_dec_ref(v_a_1555_);
return v___x_1632_;
}
}
else
{
lean_dec(v_b_1630_);
lean_dec(v_y_1629_);
lean_dec_ref(v_a_1555_);
return v___x_1631_;
}
}
case 8:
{
lean_object* v_x_1634_; lean_object* v_b_1635_; lean_object* v___x_1636_; 
v_x_1634_ = lean_ctor_get(v_fnBody_1554_, 0);
lean_inc(v_x_1634_);
v_b_1635_ = lean_ctor_get(v_fnBody_1554_, 1);
lean_inc(v_b_1635_);
lean_dec_ref_known(v_fnBody_1554_, 2);
v___x_1636_ = l_Lean_IR_Checker_checkVar(v_x_1634_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec(v_x_1634_);
if (lean_ptr_tag(v___x_1636_) == 0)
{
lean_dec_ref_known(v___x_1636_, 1);
v_fnBody_1554_ = v_b_1635_;
goto _start;
}
else
{
lean_dec(v_b_1635_);
lean_dec_ref(v_a_1555_);
return v___x_1636_;
}
}
case 9:
{
lean_object* v_x_1638_; lean_object* v_cs_1639_; lean_object* v___x_1640_; 
v_x_1638_ = lean_ctor_get(v_fnBody_1554_, 1);
lean_inc(v_x_1638_);
v_cs_1639_ = lean_ctor_get(v_fnBody_1554_, 3);
lean_inc_ref(v_cs_1639_);
lean_dec_ref_known(v_fnBody_1554_, 4);
v___x_1640_ = l_Lean_IR_Checker_checkVar(v_x_1638_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec(v_x_1638_);
if (lean_ptr_tag(v___x_1640_) == 0)
{
lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1654_; 
v_isSharedCheck_1654_ = !lean_is_exclusive(v___x_1640_);
if (v_isSharedCheck_1654_ == 0)
{
lean_object* v_unused_1655_; 
v_unused_1655_ = lean_ctor_get(v___x_1640_, 0);
lean_dec(v_unused_1655_);
v___x_1642_ = v___x_1640_;
v_isShared_1643_ = v_isSharedCheck_1654_;
goto v_resetjp_1641_;
}
else
{
lean_dec(v___x_1640_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1654_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; uint8_t v___x_1647_; 
v___x_1644_ = lean_unsigned_to_nat(0u);
v___x_1645_ = lean_array_get_size(v_cs_1639_);
v___x_1646_ = lean_box(0);
v___x_1647_ = lean_nat_dec_lt(v___x_1644_, v___x_1645_);
if (v___x_1647_ == 0)
{
lean_object* v___x_1649_; 
lean_dec_ref(v_cs_1639_);
lean_dec_ref(v_a_1555_);
if (v_isShared_1643_ == 0)
{
lean_ctor_set(v___x_1642_, 0, v___x_1646_);
v___x_1649_ = v___x_1642_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v___x_1646_);
v___x_1649_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
return v___x_1649_;
}
}
else
{
size_t v___x_1651_; size_t v___x_1652_; lean_object* v___x_1653_; 
lean_del_object(v___x_1642_);
v___x_1651_ = ((size_t)0ULL);
v___x_1652_ = lean_usize_of_nat(v___x_1645_);
v___x_1653_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1(v_cs_1639_, v___x_1651_, v___x_1652_, v___x_1646_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec_ref(v_a_1555_);
lean_dec_ref(v_cs_1639_);
return v___x_1653_;
}
}
}
else
{
lean_dec_ref(v_cs_1639_);
lean_dec_ref(v_a_1555_);
return v___x_1640_;
}
}
case 10:
{
lean_object* v_x_1656_; lean_object* v___x_1657_; 
v_x_1656_ = lean_ctor_get(v_fnBody_1554_, 0);
lean_inc(v_x_1656_);
lean_dec_ref_known(v_fnBody_1554_, 1);
v___x_1657_ = l_Lean_IR_Checker_checkArg(v_x_1656_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec_ref(v_a_1555_);
lean_dec(v_x_1656_);
return v___x_1657_;
}
case 11:
{
lean_object* v_j_1658_; lean_object* v_ys_1659_; lean_object* v___x_1660_; 
v_j_1658_ = lean_ctor_get(v_fnBody_1554_, 0);
lean_inc(v_j_1658_);
v_ys_1659_ = lean_ctor_get(v_fnBody_1554_, 1);
lean_inc_ref(v_ys_1659_);
lean_dec_ref_known(v_fnBody_1554_, 2);
v___x_1660_ = l_Lean_IR_Checker_checkJP(v_j_1658_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec(v_j_1658_);
if (lean_ptr_tag(v___x_1660_) == 0)
{
lean_object* v___x_1661_; 
lean_dec_ref_known(v___x_1660_, 1);
v___x_1661_ = l_Lean_IR_Checker_checkArgs(v_ys_1659_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
lean_dec_ref(v_a_1555_);
lean_dec_ref(v_ys_1659_);
return v___x_1661_;
}
else
{
lean_dec_ref(v_ys_1659_);
lean_dec_ref(v_a_1555_);
return v___x_1660_;
}
}
case 12:
{
lean_object* v___x_1662_; lean_object* v___x_1663_; 
lean_dec_ref(v_a_1555_);
v___x_1662_ = lean_box(0);
v___x_1663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1663_, 0, v___x_1662_);
return v___x_1663_;
}
default: 
{
lean_object* v_x_1664_; lean_object* v_b_1665_; 
v_x_1664_ = lean_ctor_get(v_fnBody_1554_, 0);
lean_inc(v_x_1664_);
v_b_1665_ = lean_ctor_get(v_fnBody_1554_, 2);
lean_inc(v_b_1665_);
lean_dec(v_fnBody_1554_);
v_x_1561_ = v_x_1664_;
v_b_1562_ = v_b_1665_;
v___y_1563_ = v_a_1555_;
v___y_1564_ = v_a_1556_;
v___y_1565_ = v_a_1557_;
v___y_1566_ = v_a_1558_;
goto v___jp_1560_;
}
}
v___jp_1560_:
{
lean_object* v___x_1567_; 
v___x_1567_ = l_Lean_IR_Checker_checkVar(v_x_1561_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_);
lean_dec(v_x_1561_);
if (lean_ptr_tag(v___x_1567_) == 0)
{
lean_dec_ref_known(v___x_1567_, 1);
v_fnBody_1554_ = v_b_1562_;
v_a_1555_ = v___y_1563_;
v_a_1556_ = v___y_1564_;
v_a_1557_ = v___y_1565_;
v_a_1558_ = v___y_1566_;
goto _start;
}
else
{
lean_dec_ref(v___y_1563_);
lean_dec(v_b_1562_);
return v___x_1567_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1(lean_object* v_as_1666_, size_t v_i_1667_, size_t v_stop_1668_, lean_object* v_b_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_){
_start:
{
uint8_t v___x_1675_; 
v___x_1675_ = lean_usize_dec_eq(v_i_1667_, v_stop_1668_);
if (v___x_1675_ == 0)
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
v___x_1676_ = lean_array_uget_borrowed(v_as_1666_, v_i_1667_);
v___x_1677_ = l_Lean_IR_Alt_body(v___x_1676_);
lean_inc_ref(v___y_1670_);
v___x_1678_ = l_Lean_IR_Checker_checkFnBody(v___x_1677_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_);
if (lean_ptr_tag(v___x_1678_) == 0)
{
lean_object* v_a_1679_; size_t v___x_1680_; size_t v___x_1681_; 
v_a_1679_ = lean_ctor_get(v___x_1678_, 0);
lean_inc(v_a_1679_);
lean_dec_ref_known(v___x_1678_, 1);
v___x_1680_ = ((size_t)1ULL);
v___x_1681_ = lean_usize_add(v_i_1667_, v___x_1680_);
v_i_1667_ = v___x_1681_;
v_b_1669_ = v_a_1679_;
goto _start;
}
else
{
return v___x_1678_;
}
}
else
{
lean_object* v___x_1683_; 
v___x_1683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1683_, 0, v_b_1669_);
return v___x_1683_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1___boxed(lean_object* v_as_1684_, lean_object* v_i_1685_, lean_object* v_stop_1686_, lean_object* v_b_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_){
_start:
{
size_t v_i_boxed_1693_; size_t v_stop_boxed_1694_; lean_object* v_res_1695_; 
v_i_boxed_1693_ = lean_unbox_usize(v_i_1685_);
lean_dec(v_i_1685_);
v_stop_boxed_1694_ = lean_unbox_usize(v_stop_1686_);
lean_dec(v_stop_1686_);
v_res_1695_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__1(v_as_1684_, v_i_boxed_1693_, v_stop_boxed_1694_, v_b_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1688_);
lean_dec_ref(v_as_1684_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkFnBody___boxed(lean_object* v_fnBody_1696_, lean_object* v_a_1697_, lean_object* v_a_1698_, lean_object* v_a_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_){
_start:
{
lean_object* v_res_1702_; 
v_res_1702_ = l_Lean_IR_Checker_checkFnBody(v_fnBody_1696_, v_a_1697_, v_a_1698_, v_a_1699_, v_a_1700_);
lean_dec(v_a_1700_);
lean_dec_ref(v_a_1699_);
lean_dec(v_a_1698_);
return v_res_1702_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkDecl(lean_object* v_x_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_){
_start:
{
if (lean_ptr_tag(v_x_1703_) == 0)
{
lean_object* v_xs_1709_; lean_object* v_body_1710_; lean_object* v_localCtx_1711_; lean_object* v_currentDecl_1712_; lean_object* v_decls_1713_; lean_object* v_a_1715_; lean_object* v___x_1718_; lean_object* v___x_1719_; uint8_t v___x_1720_; 
v_xs_1709_ = lean_ctor_get(v_x_1703_, 1);
lean_inc_ref(v_xs_1709_);
v_body_1710_ = lean_ctor_get(v_x_1703_, 3);
lean_inc(v_body_1710_);
lean_dec_ref_known(v_x_1703_, 5);
v_localCtx_1711_ = lean_ctor_get(v_a_1704_, 0);
v_currentDecl_1712_ = lean_ctor_get(v_a_1704_, 1);
v_decls_1713_ = lean_ctor_get(v_a_1704_, 2);
v___x_1718_ = lean_unsigned_to_nat(0u);
v___x_1719_ = lean_array_get_size(v_xs_1709_);
v___x_1720_ = lean_nat_dec_lt(v___x_1718_, v___x_1719_);
if (v___x_1720_ == 0)
{
lean_dec_ref(v_xs_1709_);
lean_inc_ref(v_localCtx_1711_);
v_a_1715_ = v_localCtx_1711_;
goto v___jp_1714_;
}
else
{
size_t v___x_1721_; size_t v___x_1722_; lean_object* v___x_1723_; 
v___x_1721_ = ((size_t)0ULL);
v___x_1722_ = lean_usize_of_nat(v___x_1719_);
lean_inc_ref(v_localCtx_1711_);
v___x_1723_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(v_xs_1709_, v___x_1721_, v___x_1722_, v_localCtx_1711_, v_a_1704_, v_a_1705_, v_a_1706_, v_a_1707_);
lean_dec_ref(v_xs_1709_);
if (lean_ptr_tag(v___x_1723_) == 0)
{
lean_object* v_a_1724_; 
v_a_1724_ = lean_ctor_get(v___x_1723_, 0);
lean_inc(v_a_1724_);
lean_dec_ref_known(v___x_1723_, 1);
v_a_1715_ = v_a_1724_;
goto v___jp_1714_;
}
else
{
lean_object* v_a_1725_; lean_object* v___x_1727_; uint8_t v_isShared_1728_; uint8_t v_isSharedCheck_1732_; 
lean_dec(v_body_1710_);
v_a_1725_ = lean_ctor_get(v___x_1723_, 0);
v_isSharedCheck_1732_ = !lean_is_exclusive(v___x_1723_);
if (v_isSharedCheck_1732_ == 0)
{
v___x_1727_ = v___x_1723_;
v_isShared_1728_ = v_isSharedCheck_1732_;
goto v_resetjp_1726_;
}
else
{
lean_inc(v_a_1725_);
lean_dec(v___x_1723_);
v___x_1727_ = lean_box(0);
v_isShared_1728_ = v_isSharedCheck_1732_;
goto v_resetjp_1726_;
}
v_resetjp_1726_:
{
lean_object* v___x_1730_; 
if (v_isShared_1728_ == 0)
{
v___x_1730_ = v___x_1727_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v_a_1725_);
v___x_1730_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
return v___x_1730_;
}
}
}
}
v___jp_1714_:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; 
lean_inc_ref(v_decls_1713_);
lean_inc_ref(v_currentDecl_1712_);
v___x_1716_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1716_, 0, v_a_1715_);
lean_ctor_set(v___x_1716_, 1, v_currentDecl_1712_);
lean_ctor_set(v___x_1716_, 2, v_decls_1713_);
v___x_1717_ = l_Lean_IR_Checker_checkFnBody(v_body_1710_, v___x_1716_, v_a_1705_, v_a_1706_, v_a_1707_);
return v___x_1717_;
}
}
else
{
lean_object* v_xs_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; uint8_t v___x_1737_; 
v_xs_1733_ = lean_ctor_get(v_x_1703_, 1);
lean_inc_ref(v_xs_1733_);
lean_dec_ref_known(v_x_1703_, 4);
v___x_1734_ = lean_box(0);
v___x_1735_ = lean_unsigned_to_nat(0u);
v___x_1736_ = lean_array_get_size(v_xs_1733_);
v___x_1737_ = lean_nat_dec_lt(v___x_1735_, v___x_1736_);
if (v___x_1737_ == 0)
{
lean_object* v___x_1738_; 
lean_dec_ref(v_xs_1733_);
v___x_1738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1738_, 0, v___x_1734_);
return v___x_1738_;
}
else
{
lean_object* v_localCtx_1739_; size_t v___x_1740_; size_t v___x_1741_; lean_object* v___x_1742_; 
v_localCtx_1739_ = lean_ctor_get(v_a_1704_, 0);
v___x_1740_ = ((size_t)0ULL);
v___x_1741_ = lean_usize_of_nat(v___x_1736_);
lean_inc_ref(v_localCtx_1739_);
v___x_1742_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_Checker_checkFnBody_spec__0(v_xs_1733_, v___x_1740_, v___x_1741_, v_localCtx_1739_, v_a_1704_, v_a_1705_, v_a_1706_, v_a_1707_);
lean_dec_ref(v_xs_1733_);
if (lean_ptr_tag(v___x_1742_) == 0)
{
lean_object* v___x_1744_; uint8_t v_isShared_1745_; uint8_t v_isSharedCheck_1749_; 
v_isSharedCheck_1749_ = !lean_is_exclusive(v___x_1742_);
if (v_isSharedCheck_1749_ == 0)
{
lean_object* v_unused_1750_; 
v_unused_1750_ = lean_ctor_get(v___x_1742_, 0);
lean_dec(v_unused_1750_);
v___x_1744_ = v___x_1742_;
v_isShared_1745_ = v_isSharedCheck_1749_;
goto v_resetjp_1743_;
}
else
{
lean_dec(v___x_1742_);
v___x_1744_ = lean_box(0);
v_isShared_1745_ = v_isSharedCheck_1749_;
goto v_resetjp_1743_;
}
v_resetjp_1743_:
{
lean_object* v___x_1747_; 
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 0, v___x_1734_);
v___x_1747_ = v___x_1744_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v___x_1734_);
v___x_1747_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
return v___x_1747_;
}
}
}
else
{
lean_object* v_a_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1758_; 
v_a_1751_ = lean_ctor_get(v___x_1742_, 0);
v_isSharedCheck_1758_ = !lean_is_exclusive(v___x_1742_);
if (v_isSharedCheck_1758_ == 0)
{
v___x_1753_ = v___x_1742_;
v_isShared_1754_ = v_isSharedCheck_1758_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_a_1751_);
lean_dec(v___x_1742_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1758_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___x_1756_; 
if (v_isShared_1754_ == 0)
{
v___x_1756_ = v___x_1753_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v_a_1751_);
v___x_1756_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
return v___x_1756_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Checker_checkDecl___boxed(lean_object* v_x_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_){
_start:
{
lean_object* v_res_1765_; 
v_res_1765_ = l_Lean_IR_Checker_checkDecl(v_x_1759_, v_a_1760_, v_a_1761_, v_a_1762_, v_a_1763_);
lean_dec(v_a_1763_);
lean_dec_ref(v_a_1762_);
lean_dec(v_a_1761_);
lean_dec_ref(v_a_1760_);
return v_res_1765_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_1766_, lean_object* v_x_1767_, lean_object* v_x_1768_, lean_object* v_x_1769_){
_start:
{
lean_object* v_ks_1770_; lean_object* v_vs_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1795_; 
v_ks_1770_ = lean_ctor_get(v_x_1766_, 0);
v_vs_1771_ = lean_ctor_get(v_x_1766_, 1);
v_isSharedCheck_1795_ = !lean_is_exclusive(v_x_1766_);
if (v_isSharedCheck_1795_ == 0)
{
v___x_1773_ = v_x_1766_;
v_isShared_1774_ = v_isSharedCheck_1795_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_vs_1771_);
lean_inc(v_ks_1770_);
lean_dec(v_x_1766_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1795_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1775_; uint8_t v___x_1776_; 
v___x_1775_ = lean_array_get_size(v_ks_1770_);
v___x_1776_ = lean_nat_dec_lt(v_x_1767_, v___x_1775_);
if (v___x_1776_ == 0)
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1780_; 
lean_dec(v_x_1767_);
v___x_1777_ = lean_array_push(v_ks_1770_, v_x_1768_);
v___x_1778_ = lean_array_push(v_vs_1771_, v_x_1769_);
if (v_isShared_1774_ == 0)
{
lean_ctor_set(v___x_1773_, 1, v___x_1778_);
lean_ctor_set(v___x_1773_, 0, v___x_1777_);
v___x_1780_ = v___x_1773_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v___x_1777_);
lean_ctor_set(v_reuseFailAlloc_1781_, 1, v___x_1778_);
v___x_1780_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
return v___x_1780_;
}
}
else
{
lean_object* v_k_x27_1782_; uint8_t v___x_1783_; 
v_k_x27_1782_ = lean_array_fget_borrowed(v_ks_1770_, v_x_1767_);
v___x_1783_ = lean_name_eq(v_x_1768_, v_k_x27_1782_);
if (v___x_1783_ == 0)
{
lean_object* v___x_1785_; 
if (v_isShared_1774_ == 0)
{
v___x_1785_ = v___x_1773_;
goto v_reusejp_1784_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v_ks_1770_);
lean_ctor_set(v_reuseFailAlloc_1789_, 1, v_vs_1771_);
v___x_1785_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1784_;
}
v_reusejp_1784_:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1786_ = lean_unsigned_to_nat(1u);
v___x_1787_ = lean_nat_add(v_x_1767_, v___x_1786_);
lean_dec(v_x_1767_);
v_x_1766_ = v___x_1785_;
v_x_1767_ = v___x_1787_;
goto _start;
}
}
else
{
lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1793_; 
v___x_1790_ = lean_array_fset(v_ks_1770_, v_x_1767_, v_x_1768_);
v___x_1791_ = lean_array_fset(v_vs_1771_, v_x_1767_, v_x_1769_);
lean_dec(v_x_1767_);
if (v_isShared_1774_ == 0)
{
lean_ctor_set(v___x_1773_, 1, v___x_1791_);
lean_ctor_set(v___x_1773_, 0, v___x_1790_);
v___x_1793_ = v___x_1773_;
goto v_reusejp_1792_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v___x_1790_);
lean_ctor_set(v_reuseFailAlloc_1794_, 1, v___x_1791_);
v___x_1793_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1792_;
}
v_reusejp_1792_:
{
return v___x_1793_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1___redArg(lean_object* v_n_1796_, lean_object* v_k_1797_, lean_object* v_v_1798_){
_start:
{
lean_object* v___x_1799_; lean_object* v___x_1800_; 
v___x_1799_ = lean_unsigned_to_nat(0u);
v___x_1800_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1_spec__3___redArg(v_n_1796_, v___x_1799_, v_k_1797_, v_v_1798_);
return v___x_1800_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1801_; 
v___x_1801_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(lean_object* v_x_1802_, size_t v_x_1803_, size_t v_x_1804_, lean_object* v_x_1805_, lean_object* v_x_1806_){
_start:
{
if (lean_ptr_tag(v_x_1802_) == 0)
{
lean_object* v_es_1807_; size_t v___x_1808_; size_t v___x_1809_; lean_object* v_j_1810_; lean_object* v___x_1811_; uint8_t v___x_1812_; 
v_es_1807_ = lean_ctor_get(v_x_1802_, 0);
v___x_1808_ = ((size_t)31ULL);
v___x_1809_ = lean_usize_land(v_x_1803_, v___x_1808_);
v_j_1810_ = lean_usize_to_nat(v___x_1809_);
v___x_1811_ = lean_array_get_size(v_es_1807_);
v___x_1812_ = lean_nat_dec_lt(v_j_1810_, v___x_1811_);
if (v___x_1812_ == 0)
{
lean_dec(v_j_1810_);
lean_dec(v_x_1806_);
lean_dec(v_x_1805_);
return v_x_1802_;
}
else
{
lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1852_; 
lean_inc_ref(v_es_1807_);
v_isSharedCheck_1852_ = !lean_is_exclusive(v_x_1802_);
if (v_isSharedCheck_1852_ == 0)
{
lean_object* v_unused_1853_; 
v_unused_1853_ = lean_ctor_get(v_x_1802_, 0);
lean_dec(v_unused_1853_);
v___x_1814_ = v_x_1802_;
v_isShared_1815_ = v_isSharedCheck_1852_;
goto v_resetjp_1813_;
}
else
{
lean_dec(v_x_1802_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1852_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v_xs_1816_; lean_object* v_v_1817_; lean_object* v___x_1818_; lean_object* v_xs_x27_1819_; lean_object* v___y_1821_; 
v_xs_1816_ = lean_ensure_exclusive_array(v_es_1807_);
v_v_1817_ = lean_array_fget_borrowed(v_xs_1816_, v_j_1810_);
v___x_1818_ = lean_box(0);
v_xs_x27_1819_ = lean_array_fset_exclusive_no_dec(v_xs_1816_, v_j_1810_, v___x_1818_);
switch(lean_obj_tag(v_v_1817_))
{
case 0:
{
lean_object* v_key_1826_; lean_object* v_val_1827_; lean_object* v___x_1829_; uint8_t v_isShared_1830_; uint8_t v_isSharedCheck_1837_; 
v_key_1826_ = lean_ctor_get(v_v_1817_, 0);
v_val_1827_ = lean_ctor_get(v_v_1817_, 1);
v_isSharedCheck_1837_ = !lean_is_exclusive(v_v_1817_);
if (v_isSharedCheck_1837_ == 0)
{
v___x_1829_ = v_v_1817_;
v_isShared_1830_ = v_isSharedCheck_1837_;
goto v_resetjp_1828_;
}
else
{
lean_inc(v_val_1827_);
lean_inc(v_key_1826_);
lean_dec(v_v_1817_);
v___x_1829_ = lean_box(0);
v_isShared_1830_ = v_isSharedCheck_1837_;
goto v_resetjp_1828_;
}
v_resetjp_1828_:
{
uint8_t v___x_1831_; 
v___x_1831_ = lean_name_eq(v_x_1805_, v_key_1826_);
if (v___x_1831_ == 0)
{
lean_object* v___x_1832_; lean_object* v___x_1833_; 
lean_del_object(v___x_1829_);
v___x_1832_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1826_, v_val_1827_, v_x_1805_, v_x_1806_);
v___x_1833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1833_, 0, v___x_1832_);
v___y_1821_ = v___x_1833_;
goto v___jp_1820_;
}
else
{
lean_object* v___x_1835_; 
lean_dec(v_val_1827_);
lean_dec(v_key_1826_);
if (v_isShared_1830_ == 0)
{
lean_ctor_set(v___x_1829_, 1, v_x_1806_);
lean_ctor_set(v___x_1829_, 0, v_x_1805_);
v___x_1835_ = v___x_1829_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v_x_1805_);
lean_ctor_set(v_reuseFailAlloc_1836_, 1, v_x_1806_);
v___x_1835_ = v_reuseFailAlloc_1836_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
v___y_1821_ = v___x_1835_;
goto v___jp_1820_;
}
}
}
}
case 1:
{
lean_object* v_node_1838_; lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1850_; 
v_node_1838_ = lean_ctor_get(v_v_1817_, 0);
v_isSharedCheck_1850_ = !lean_is_exclusive(v_v_1817_);
if (v_isSharedCheck_1850_ == 0)
{
v___x_1840_ = v_v_1817_;
v_isShared_1841_ = v_isSharedCheck_1850_;
goto v_resetjp_1839_;
}
else
{
lean_inc(v_node_1838_);
lean_dec(v_v_1817_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1850_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
size_t v___x_1842_; size_t v___x_1843_; size_t v___x_1844_; size_t v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1848_; 
v___x_1842_ = ((size_t)5ULL);
v___x_1843_ = lean_usize_shift_right(v_x_1803_, v___x_1842_);
v___x_1844_ = ((size_t)1ULL);
v___x_1845_ = lean_usize_add(v_x_1804_, v___x_1844_);
v___x_1846_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(v_node_1838_, v___x_1843_, v___x_1845_, v_x_1805_, v_x_1806_);
if (v_isShared_1841_ == 0)
{
lean_ctor_set(v___x_1840_, 0, v___x_1846_);
v___x_1848_ = v___x_1840_;
goto v_reusejp_1847_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v___x_1846_);
v___x_1848_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1847_;
}
v_reusejp_1847_:
{
v___y_1821_ = v___x_1848_;
goto v___jp_1820_;
}
}
}
case 2:
{
lean_object* v___x_1851_; 
v___x_1851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1851_, 0, v_x_1805_);
lean_ctor_set(v___x_1851_, 1, v_x_1806_);
v___y_1821_ = v___x_1851_;
goto v___jp_1820_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1820_:
{
lean_object* v___x_1822_; lean_object* v___x_1824_; 
v___x_1822_ = lean_array_fset(v_xs_x27_1819_, v_j_1810_, v___y_1821_);
lean_dec(v_j_1810_);
if (v_isShared_1815_ == 0)
{
lean_ctor_set(v___x_1814_, 0, v___x_1822_);
v___x_1824_ = v___x_1814_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v___x_1822_);
v___x_1824_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
return v___x_1824_;
}
}
}
}
}
else
{
lean_object* v_ks_1854_; lean_object* v_vs_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1873_; 
v_ks_1854_ = lean_ctor_get(v_x_1802_, 0);
v_vs_1855_ = lean_ctor_get(v_x_1802_, 1);
v_isSharedCheck_1873_ = !lean_is_exclusive(v_x_1802_);
if (v_isSharedCheck_1873_ == 0)
{
v___x_1857_ = v_x_1802_;
v_isShared_1858_ = v_isSharedCheck_1873_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_vs_1855_);
lean_inc(v_ks_1854_);
lean_dec(v_x_1802_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1873_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
lean_object* v___x_1860_; 
if (v_isShared_1858_ == 0)
{
v___x_1860_ = v___x_1857_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1872_; 
v_reuseFailAlloc_1872_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1872_, 0, v_ks_1854_);
lean_ctor_set(v_reuseFailAlloc_1872_, 1, v_vs_1855_);
v___x_1860_ = v_reuseFailAlloc_1872_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
lean_object* v_newNode_1861_; size_t v___x_1862_; uint8_t v___x_1863_; 
v_newNode_1861_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1___redArg(v___x_1860_, v_x_1805_, v_x_1806_);
v___x_1862_ = ((size_t)7ULL);
v___x_1863_ = lean_usize_dec_le(v___x_1862_, v_x_1804_);
if (v___x_1863_ == 0)
{
lean_object* v___x_1864_; lean_object* v___x_1865_; uint8_t v___x_1866_; 
v___x_1864_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1861_);
v___x_1865_ = lean_unsigned_to_nat(4u);
v___x_1866_ = lean_nat_dec_lt(v___x_1864_, v___x_1865_);
lean_dec(v___x_1864_);
if (v___x_1866_ == 0)
{
lean_object* v_ks_1867_; lean_object* v_vs_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; 
v_ks_1867_ = lean_ctor_get(v_newNode_1861_, 0);
lean_inc_ref(v_ks_1867_);
v_vs_1868_ = lean_ctor_get(v_newNode_1861_, 1);
lean_inc_ref(v_vs_1868_);
lean_dec_ref(v_newNode_1861_);
v___x_1869_ = lean_unsigned_to_nat(0u);
v___x_1870_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___closed__0);
v___x_1871_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg(v_x_1804_, v_ks_1867_, v_vs_1868_, v___x_1869_, v___x_1870_);
lean_dec_ref(v_vs_1868_);
lean_dec_ref(v_ks_1867_);
return v___x_1871_;
}
else
{
return v_newNode_1861_;
}
}
else
{
return v_newNode_1861_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg(size_t v_depth_1874_, lean_object* v_keys_1875_, lean_object* v_vals_1876_, lean_object* v_i_1877_, lean_object* v_entries_1878_){
_start:
{
lean_object* v___x_1879_; uint8_t v___x_1880_; 
v___x_1879_ = lean_array_get_size(v_keys_1875_);
v___x_1880_ = lean_nat_dec_lt(v_i_1877_, v___x_1879_);
if (v___x_1880_ == 0)
{
lean_dec(v_i_1877_);
return v_entries_1878_;
}
else
{
lean_object* v_k_1881_; lean_object* v_v_1882_; uint64_t v___y_1884_; 
v_k_1881_ = lean_array_fget_borrowed(v_keys_1875_, v_i_1877_);
v_v_1882_ = lean_array_fget_borrowed(v_vals_1876_, v_i_1877_);
if (lean_obj_tag(v_k_1881_) == 0)
{
uint64_t v___x_1895_; 
v___x_1895_ = 1723ULL;
v___y_1884_ = v___x_1895_;
goto v___jp_1883_;
}
else
{
uint64_t v_hash_1896_; 
v_hash_1896_ = lean_ctor_get_uint64(v_k_1881_, sizeof(void*)*2);
v___y_1884_ = v_hash_1896_;
goto v___jp_1883_;
}
v___jp_1883_:
{
size_t v_h_1885_; size_t v___x_1886_; lean_object* v___x_1887_; size_t v___x_1888_; size_t v___x_1889_; size_t v___x_1890_; size_t v_h_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; 
v_h_1885_ = lean_uint64_to_usize(v___y_1884_);
v___x_1886_ = ((size_t)5ULL);
v___x_1887_ = lean_unsigned_to_nat(1u);
v___x_1888_ = ((size_t)1ULL);
v___x_1889_ = lean_usize_sub(v_depth_1874_, v___x_1888_);
v___x_1890_ = lean_usize_mul(v___x_1886_, v___x_1889_);
v_h_1891_ = lean_usize_shift_right(v_h_1885_, v___x_1890_);
v___x_1892_ = lean_nat_add(v_i_1877_, v___x_1887_);
lean_dec(v_i_1877_);
lean_inc(v_v_1882_);
lean_inc(v_k_1881_);
v___x_1893_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(v_entries_1878_, v_h_1891_, v_depth_1874_, v_k_1881_, v_v_1882_);
v_i_1877_ = v___x_1892_;
v_entries_1878_ = v___x_1893_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_1897_, lean_object* v_keys_1898_, lean_object* v_vals_1899_, lean_object* v_i_1900_, lean_object* v_entries_1901_){
_start:
{
size_t v_depth_boxed_1902_; lean_object* v_res_1903_; 
v_depth_boxed_1902_ = lean_unbox_usize(v_depth_1897_);
lean_dec(v_depth_1897_);
v_res_1903_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg(v_depth_boxed_1902_, v_keys_1898_, v_vals_1899_, v_i_1900_, v_entries_1901_);
lean_dec_ref(v_vals_1899_);
lean_dec_ref(v_keys_1898_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg___boxed(lean_object* v_x_1904_, lean_object* v_x_1905_, lean_object* v_x_1906_, lean_object* v_x_1907_, lean_object* v_x_1908_){
_start:
{
size_t v_x_500__boxed_1909_; size_t v_x_501__boxed_1910_; lean_object* v_res_1911_; 
v_x_500__boxed_1909_ = lean_unbox_usize(v_x_1905_);
lean_dec(v_x_1905_);
v_x_501__boxed_1910_ = lean_unbox_usize(v_x_1906_);
lean_dec(v_x_1906_);
v_res_1911_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(v_x_1904_, v_x_500__boxed_1909_, v_x_501__boxed_1910_, v_x_1907_, v_x_1908_);
return v_res_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0___redArg(lean_object* v_x_1912_, lean_object* v_x_1913_, lean_object* v_x_1914_){
_start:
{
uint64_t v___y_1916_; 
if (lean_obj_tag(v_x_1913_) == 0)
{
uint64_t v___x_1920_; 
v___x_1920_ = 1723ULL;
v___y_1916_ = v___x_1920_;
goto v___jp_1915_;
}
else
{
uint64_t v_hash_1921_; 
v_hash_1921_ = lean_ctor_get_uint64(v_x_1913_, sizeof(void*)*2);
v___y_1916_ = v_hash_1921_;
goto v___jp_1915_;
}
v___jp_1915_:
{
size_t v___x_1917_; size_t v___x_1918_; lean_object* v___x_1919_; 
v___x_1917_ = lean_uint64_to_usize(v___y_1916_);
v___x_1918_ = ((size_t)1ULL);
v___x_1919_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(v_x_1912_, v___x_1917_, v___x_1918_, v_x_1913_, v_x_1914_);
return v___x_1919_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__1(lean_object* v_as_1922_, size_t v_i_1923_, size_t v_stop_1924_, lean_object* v_b_1925_){
_start:
{
uint8_t v___x_1926_; 
v___x_1926_ = lean_usize_dec_eq(v_i_1923_, v_stop_1924_);
if (v___x_1926_ == 0)
{
size_t v___x_1927_; size_t v___x_1928_; lean_object* v___x_1929_; lean_object* v_f_1930_; lean_object* v___x_1931_; 
v___x_1927_ = ((size_t)1ULL);
v___x_1928_ = lean_usize_sub(v_i_1923_, v___x_1927_);
v___x_1929_ = lean_array_uget_borrowed(v_as_1922_, v___x_1928_);
v_f_1930_ = lean_ctor_get(v___x_1929_, 0);
lean_inc(v___x_1929_);
lean_inc(v_f_1930_);
v___x_1931_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0___redArg(v_b_1925_, v_f_1930_, v___x_1929_);
v_i_1923_ = v___x_1928_;
v_b_1925_ = v___x_1931_;
goto _start;
}
else
{
return v_b_1925_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__1___boxed(lean_object* v_as_1933_, lean_object* v_i_1934_, lean_object* v_stop_1935_, lean_object* v_b_1936_){
_start:
{
size_t v_i_boxed_1937_; size_t v_stop_boxed_1938_; lean_object* v_res_1939_; 
v_i_boxed_1937_ = lean_unbox_usize(v_i_1934_);
lean_dec(v_i_1934_);
v_stop_boxed_1938_ = lean_unbox_usize(v_stop_1935_);
lean_dec(v_stop_1935_);
v_res_1939_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__1(v_as_1933_, v_i_boxed_1937_, v_stop_boxed_1938_, v_b_1936_);
lean_dec_ref(v_as_1933_);
return v_res_1939_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___closed__0(void){
_start:
{
lean_object* v___x_1940_; lean_object* v___x_1941_; 
v___x_1940_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_IR_Checker_throwCheckerError_spec__0_spec__0___closed__0);
v___x_1941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1941_, 0, v___x_1940_);
return v___x_1941_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap(lean_object* v_decls_1942_){
_start:
{
lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; uint8_t v___x_1946_; 
v___x_1943_ = lean_obj_once(&l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___closed__0, &l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___closed__0_once, _init_l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___closed__0);
v___x_1944_ = lean_array_get_size(v_decls_1942_);
v___x_1945_ = lean_unsigned_to_nat(0u);
v___x_1946_ = lean_nat_dec_lt(v___x_1945_, v___x_1944_);
if (v___x_1946_ == 0)
{
return v___x_1943_;
}
else
{
size_t v___x_1947_; size_t v___x_1948_; lean_object* v___x_1949_; 
v___x_1947_ = lean_usize_of_nat(v___x_1944_);
v___x_1948_ = ((size_t)0ULL);
v___x_1949_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__1(v_decls_1942_, v___x_1947_, v___x_1948_, v___x_1943_);
return v___x_1949_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap___boxed(lean_object* v_decls_1950_){
_start:
{
lean_object* v_res_1951_; 
v_res_1951_ = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap(v_decls_1950_);
lean_dec_ref(v_decls_1950_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0(lean_object* v_00_u03b2_1952_, lean_object* v_x_1953_, lean_object* v_x_1954_, lean_object* v_x_1955_){
_start:
{
lean_object* v___x_1956_; 
v___x_1956_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0___redArg(v_x_1953_, v_x_1954_, v_x_1955_);
return v___x_1956_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0(lean_object* v_00_u03b2_1957_, lean_object* v_x_1958_, size_t v_x_1959_, size_t v_x_1960_, lean_object* v_x_1961_, lean_object* v_x_1962_){
_start:
{
lean_object* v___x_1963_; 
v___x_1963_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___redArg(v_x_1958_, v_x_1959_, v_x_1960_, v_x_1961_, v_x_1962_);
return v___x_1963_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1964_, lean_object* v_x_1965_, lean_object* v_x_1966_, lean_object* v_x_1967_, lean_object* v_x_1968_, lean_object* v_x_1969_){
_start:
{
size_t v_x_727__boxed_1970_; size_t v_x_728__boxed_1971_; lean_object* v_res_1972_; 
v_x_727__boxed_1970_ = lean_unbox_usize(v_x_1966_);
lean_dec(v_x_1966_);
v_x_728__boxed_1971_ = lean_unbox_usize(v_x_1967_);
lean_dec(v_x_1967_);
v_res_1972_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0(v_00_u03b2_1964_, v_x_1965_, v_x_727__boxed_1970_, v_x_728__boxed_1971_, v_x_1968_, v_x_1969_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1973_, lean_object* v_n_1974_, lean_object* v_k_1975_, lean_object* v_v_1976_){
_start:
{
lean_object* v___x_1977_; 
v___x_1977_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1___redArg(v_n_1974_, v_k_1975_, v_v_1976_);
return v___x_1977_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1978_, size_t v_depth_1979_, lean_object* v_keys_1980_, lean_object* v_vals_1981_, lean_object* v_heq_1982_, lean_object* v_i_1983_, lean_object* v_entries_1984_){
_start:
{
lean_object* v___x_1985_; 
v___x_1985_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___redArg(v_depth_1979_, v_keys_1980_, v_vals_1981_, v_i_1983_, v_entries_1984_);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1986_, lean_object* v_depth_1987_, lean_object* v_keys_1988_, lean_object* v_vals_1989_, lean_object* v_heq_1990_, lean_object* v_i_1991_, lean_object* v_entries_1992_){
_start:
{
size_t v_depth_boxed_1993_; lean_object* v_res_1994_; 
v_depth_boxed_1993_ = lean_unbox_usize(v_depth_1987_);
lean_dec(v_depth_1987_);
v_res_1994_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__2(v_00_u03b2_1986_, v_depth_boxed_1993_, v_keys_1988_, v_vals_1989_, v_heq_1990_, v_i_1991_, v_entries_1992_);
lean_dec_ref(v_vals_1989_);
lean_dec_ref(v_keys_1988_);
return v_res_1994_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1995_, lean_object* v_x_1996_, lean_object* v_x_1997_, lean_object* v_x_1998_, lean_object* v_x_1999_){
_start:
{
lean_object* v___x_2000_; 
v___x_2000_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap_spec__0_spec__0_spec__1_spec__3___redArg(v_x_1996_, v_x_1997_, v_x_1998_, v_x_1999_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap(lean_object* v_decls_2005_, lean_object* v_decl_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2010_ = ((lean_object*)(l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___closed__0));
lean_inc_ref(v_decl_2006_);
v___x_2011_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2010_);
lean_ctor_set(v___x_2011_, 1, v_decl_2006_);
lean_ctor_set(v___x_2011_, 2, v_decls_2005_);
v___x_2012_ = ((lean_object*)(l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___closed__1));
v___x_2013_ = lean_st_mk_ref(v___x_2012_);
v___x_2014_ = l_Lean_IR_Checker_checkDecl(v_decl_2006_, v___x_2011_, v___x_2013_, v_a_2007_, v_a_2008_);
lean_dec_ref_known(v___x_2011_, 3);
if (lean_ptr_tag(v___x_2014_) == 0)
{
lean_object* v_a_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2023_; 
v_a_2015_ = lean_ctor_get(v___x_2014_, 0);
v_isSharedCheck_2023_ = !lean_is_exclusive(v___x_2014_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_2017_ = v___x_2014_;
v_isShared_2018_ = v_isSharedCheck_2023_;
goto v_resetjp_2016_;
}
else
{
lean_inc(v_a_2015_);
lean_dec(v___x_2014_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2023_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v___x_2019_; lean_object* v___x_2021_; 
v___x_2019_ = lean_st_ref_get(v___x_2013_);
lean_dec(v___x_2013_);
lean_dec(v___x_2019_);
if (v_isShared_2018_ == 0)
{
v___x_2021_ = v___x_2017_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2022_; 
v_reuseFailAlloc_2022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2022_, 0, v_a_2015_);
v___x_2021_ = v_reuseFailAlloc_2022_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
return v___x_2021_;
}
}
}
else
{
lean_dec(v___x_2013_);
return v___x_2014_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap___boxed(lean_object* v_decls_2024_, lean_object* v_decl_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_){
_start:
{
lean_object* v_res_2029_; 
v_res_2029_ = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap(v_decls_2024_, v_decl_2025_, v_a_2026_, v_a_2027_);
lean_dec(v_a_2027_);
lean_dec_ref(v_a_2026_);
return v_res_2029_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_checkDecl(lean_object* v_decls_2030_, lean_object* v_decl_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_){
_start:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; 
v___x_2035_ = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap(v_decls_2030_);
v___x_2036_ = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap(v___x_2035_, v_decl_2031_, v_a_2032_, v_a_2033_);
return v___x_2036_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_checkDecl___boxed(lean_object* v_decls_2037_, lean_object* v_decl_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_){
_start:
{
lean_object* v_res_2042_; 
v_res_2042_ = l_Lean_IR_checkDecl(v_decls_2037_, v_decl_2038_, v_a_2039_, v_a_2040_);
lean_dec(v_a_2040_);
lean_dec_ref(v_a_2039_);
lean_dec_ref(v_decls_2037_);
return v_res_2042_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0(lean_object* v_declMap_2043_, lean_object* v_as_2044_, size_t v_i_2045_, size_t v_stop_2046_, lean_object* v_b_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_){
_start:
{
uint8_t v___x_2051_; 
v___x_2051_ = lean_usize_dec_eq(v_i_2045_, v_stop_2046_);
if (v___x_2051_ == 0)
{
lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2052_ = lean_array_uget_borrowed(v_as_2044_, v_i_2045_);
lean_inc(v___x_2052_);
lean_inc_ref(v_declMap_2043_);
v___x_2053_ = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_checkDeclWithMap(v_declMap_2043_, v___x_2052_, v___y_2048_, v___y_2049_);
if (lean_ptr_tag(v___x_2053_) == 0)
{
lean_object* v_a_2054_; size_t v___x_2055_; size_t v___x_2056_; 
v_a_2054_ = lean_ctor_get(v___x_2053_, 0);
lean_inc(v_a_2054_);
lean_dec_ref_known(v___x_2053_, 1);
v___x_2055_ = ((size_t)1ULL);
v___x_2056_ = lean_usize_add(v_i_2045_, v___x_2055_);
v_i_2045_ = v___x_2056_;
v_b_2047_ = v_a_2054_;
goto _start;
}
else
{
lean_dec_ref(v_declMap_2043_);
return v___x_2053_;
}
}
else
{
lean_object* v___x_2058_; 
lean_dec_ref(v_declMap_2043_);
v___x_2058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2058_, 0, v_b_2047_);
return v___x_2058_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0___boxed(lean_object* v_declMap_2059_, lean_object* v_as_2060_, lean_object* v_i_2061_, lean_object* v_stop_2062_, lean_object* v_b_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_){
_start:
{
size_t v_i_boxed_2067_; size_t v_stop_boxed_2068_; lean_object* v_res_2069_; 
v_i_boxed_2067_ = lean_unbox_usize(v_i_2061_);
lean_dec(v_i_2061_);
v_stop_boxed_2068_ = lean_unbox_usize(v_stop_2062_);
lean_dec(v_stop_2062_);
v_res_2069_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0(v_declMap_2059_, v_as_2060_, v_i_boxed_2067_, v_stop_boxed_2068_, v_b_2063_, v___y_2064_, v___y_2065_);
lean_dec(v___y_2065_);
lean_dec_ref(v___y_2064_);
lean_dec_ref(v_as_2060_);
return v_res_2069_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_checkDecls(lean_object* v_decls_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_){
_start:
{
lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; uint8_t v___x_2077_; 
v___x_2074_ = lean_unsigned_to_nat(0u);
v___x_2075_ = lean_array_get_size(v_decls_2070_);
v___x_2076_ = lean_box(0);
v___x_2077_ = lean_nat_dec_lt(v___x_2074_, v___x_2075_);
if (v___x_2077_ == 0)
{
lean_object* v___x_2078_; 
v___x_2078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2076_);
return v___x_2078_;
}
else
{
lean_object* v_declMap_2079_; size_t v___x_2080_; size_t v___x_2081_; lean_object* v___x_2082_; 
v_declMap_2079_ = l___private_Lean_Compiler_IR_Checker_0__Lean_IR_mkDeclMap(v_decls_2070_);
v___x_2080_ = ((size_t)0ULL);
v___x_2081_ = lean_usize_of_nat(v___x_2075_);
v___x_2082_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_checkDecls_spec__0(v_declMap_2079_, v_decls_2070_, v___x_2080_, v___x_2081_, v___x_2076_, v_a_2071_, v_a_2072_);
return v___x_2082_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_checkDecls___boxed(lean_object* v_decls_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_){
_start:
{
lean_object* v_res_2087_; 
v_res_2087_ = l_Lean_IR_checkDecls(v_decls_2083_, v_a_2084_, v_a_2085_);
lean_dec(v_a_2085_);
lean_dec_ref(v_a_2084_);
lean_dec_ref(v_decls_2083_);
return v_res_2087_;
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
