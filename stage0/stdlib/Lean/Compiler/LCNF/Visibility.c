// Lean compiler output
// Module: Lean.Compiler.LCNF.Visibility
// Imports: public import Lean.Compiler.ImplementedByAttr import Lean.ExtraModUses import Lean.Compiler.Options import Lean.Compiler.LCNF.PhaseExt public import Lean.Compiler.LCNF.PassManager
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
uint8_t l_Lean_instBEqExtraModUse_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l___private_Lean_ExtraModUses_0__Lean_extraModUses;
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
uint64_t l_Lean_instHashableExtraModUse_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getLocalDeclAt_x3f___redArg(lean_object*, uint8_t, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Phase_toPurity(uint8_t);
lean_object* l_Lean_Compiler_LCNF_Decl_castPurity_x21(uint8_t, lean_object*, uint8_t);
uint8_t l_Lean_instBEqIRPhases_beq(uint8_t, uint8_t);
uint8_t l_Lean_isPrivateName(lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
uint8_t l_Lean_getIRPhases(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_compiler_relaxedMetaCheck;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Environment_isImportedConst(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Decl_isTemplateLike___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_baseExt;
lean_object* l_Lean_PersistentHashMap_instInhabited___redArg();
uint8_t lean_name_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
extern lean_object* l_Lean_Compiler_compiler_inLeanIR;
lean_object* l_Lean_Compiler_LCNF_setDeclPublic(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_setDeclTransparent(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqConstantKind_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_Compiler_LCNF_compiler_small;
uint8_t l_Lean_Compiler_LCNF_Code_sizeLe(uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isDeclTransparent(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isDeclPublic(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
extern lean_object* l_Lean_Compiler_compiler_checkMeta;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_collectLetValue___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_collectLetValue(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_collectLetValue___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__0;
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__1;
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2;
static const lean_string_object l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__3 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__3_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__4 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_markDeclPublicRec___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_markDeclPublicRec___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_markDeclPublicRec___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "inferVisibility"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__2_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(109, 148, 126, 193, 57, 193, 124, 170)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__2_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__3_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__4_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Marking "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7;
static const lean_string_object l_Lean_Compiler_LCNF_markDeclPublicRec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = " as transparent because it is opaque and its body looks relevant"};
static const lean_object* l_Lean_Compiler_LCNF_markDeclPublicRec___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_markDeclPublicRec___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_markDeclPublicRec___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_markDeclPublicRec___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_markDeclPublicRec(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = " as opaque because it is used by transparent "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__8 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__8_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__9;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_markDeclPublicRec___lam__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_markDeclPublicRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Invalid definition `"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__0_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__1;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "`, may not access declaration `"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__3;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "` marked as `meta`"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__4_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__5;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "` imported as `meta`; consider adding `import "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__7;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__8 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__8_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Invalid `meta` definition `"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__10 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__10_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__11;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "`, `"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__12 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__12_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "` is not accessible here; consider adding `public meta import "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__14 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__14_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__15;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "` not marked `meta`"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__16 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__16_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__17;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Invalid public `meta` definition `"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__18 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__18_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__19;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "` is not accessible here; consider adding `public import "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__20 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__20_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__21;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2(uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go___lam__0(uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go(uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_checkMeta(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkMeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__3;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__4 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__4_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__4_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__5 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__5_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__6 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__6_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__7;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__8 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__8_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__9;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__10;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__11;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__12 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__12_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__13;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__14 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__14_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__15;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__16_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__17 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__17_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__18 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__18_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__19_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__0;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__1;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "Cannot compile inline/specializing declaration `"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__3;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "` as it uses `"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__4_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__5;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "` of module `"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__7;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "` which must be imported publicly. This limitation may be lifted in the future."};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__8 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__8_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__9;
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_checkTemplateVisibility_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_checkTemplateVisibility_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_checkTemplateVisibility___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkTemplateVisibility___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_checkTemplateVisibility___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "checkTemplateVisibility"};
static const lean_object* l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__1_value),LEAN_SCALAR_PTR_LITERAL(13, 236, 106, 96, 57, 116, 191, 210)}};
static const lean_object* l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__2_value),((lean_object*)&l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_checkTemplateVisibility = (const lean_object*)&l_Lean_Compiler_LCNF_checkTemplateVisibility___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = " as opaque because it is a public def"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_inferVisibility___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inferVisibility___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Compiler_LCNF_inferVisibility___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(171, 35, 224, 65, 124, 253, 116, 42)}};
static const lean_object* l_Lean_Compiler_LCNF_inferVisibility___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_inferVisibility___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inferVisibility(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inferVisibility___boxed(lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Visibility"};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(43, 82, 52, 247, 236, 142, 37, 109)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(150, 51, 180, 137, 17, 237, 191, 3)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(63, 182, 156, 72, 139, 133, 172, 161)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(209, 131, 155, 180, 213, 83, 222, 140)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(212, 122, 119, 36, 117, 84, 171, 219)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(17, 95, 243, 72, 154, 154, 183, 203)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(252, 192, 172, 53, 210, 115, 169, 135)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(157, 216, 73, 76, 97, 190, 226, 218)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 118, 131, 155, 215, 242, 32, 126)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(102, 14, 228, 207, 30, 8, 113, 61)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(152, 63, 184, 183, 39, 110, 108, 217)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_collectLetValue___redArg(lean_object* v_e_1_, lean_object* v_s_2_){
_start:
{
switch(lean_obj_tag(v_e_1_))
{
case 3:
{
lean_object* v_declName_3_; lean_object* v___x_4_; 
v_declName_3_ = lean_ctor_get(v_e_1_, 0);
lean_inc(v_declName_3_);
lean_dec_ref_known(v_e_1_, 3);
v___x_4_ = l_Lean_NameSet_insert(v_s_2_, v_declName_3_);
return v___x_4_;
}
case 9:
{
lean_object* v_fn_5_; lean_object* v___x_6_; 
v_fn_5_ = lean_ctor_get(v_e_1_, 0);
lean_inc(v_fn_5_);
lean_dec_ref_known(v_e_1_, 2);
v___x_6_ = l_Lean_NameSet_insert(v_s_2_, v_fn_5_);
return v___x_6_;
}
case 10:
{
lean_object* v_fn_7_; lean_object* v___x_8_; 
v_fn_7_ = lean_ctor_get(v_e_1_, 0);
lean_inc(v_fn_7_);
lean_dec_ref_known(v_e_1_, 2);
v___x_8_ = l_Lean_NameSet_insert(v_s_2_, v_fn_7_);
return v___x_8_;
}
default: 
{
lean_dec(v_e_1_);
return v_s_2_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_collectLetValue(uint8_t v_pu_9_, lean_object* v_e_10_, lean_object* v_s_11_){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_collectLetValue___redArg(v_e_10_, v_s_11_);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_collectLetValue___boxed(lean_object* v_pu_13_, lean_object* v_e_14_, lean_object* v_s_15_){
_start:
{
uint8_t v_pu_boxed_16_; lean_object* v_res_17_; 
v_pu_boxed_16_ = lean_unbox(v_pu_13_);
v_res_17_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_collectLetValue(v_pu_boxed_16_, v_e_14_, v_s_15_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(uint8_t v_pu_18_, lean_object* v_code_19_, lean_object* v_s_20_){
_start:
{
switch(lean_ptr_tag(v_code_19_))
{
case 14:
{
lean_object* v_fn_21_; lean_object* v_k_22_; lean_object* v___x_23_; 
v_fn_21_ = lean_ctor_get(v_code_19_, 1);
lean_inc(v_fn_21_);
v_k_22_ = lean_ctor_get(v_code_19_, 3);
lean_inc_ref(v_k_22_);
lean_dec_ref_known(v_code_19_, 4);
v___x_23_ = l_Lean_NameSet_insert(v_s_20_, v_fn_21_);
v_code_19_ = v_k_22_;
v_s_20_ = v___x_23_;
goto _start;
}
case 0:
{
lean_object* v_decl_25_; lean_object* v_k_26_; lean_object* v_value_27_; lean_object* v___x_28_; 
v_decl_25_ = lean_ctor_get(v_code_19_, 0);
lean_inc_ref(v_decl_25_);
v_k_26_ = lean_ctor_get(v_code_19_, 1);
lean_inc_ref(v_k_26_);
lean_dec_ref_known(v_code_19_, 2);
v_value_27_ = lean_ctor_get(v_decl_25_, 3);
lean_inc(v_value_27_);
lean_dec_ref(v_decl_25_);
v___x_28_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_collectLetValue___redArg(v_value_27_, v_s_20_);
v_code_19_ = v_k_26_;
v_s_20_ = v___x_28_;
goto _start;
}
case 2:
{
lean_object* v_decl_30_; lean_object* v_k_31_; lean_object* v_value_32_; lean_object* v___x_33_; 
v_decl_30_ = lean_ctor_get(v_code_19_, 0);
lean_inc_ref(v_decl_30_);
v_k_31_ = lean_ctor_get(v_code_19_, 1);
lean_inc_ref(v_k_31_);
lean_dec_ref_known(v_code_19_, 2);
v_value_32_ = lean_ctor_get(v_decl_30_, 4);
lean_inc_ref(v_value_32_);
lean_dec_ref(v_decl_30_);
v___x_33_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(v_pu_18_, v_k_31_, v_s_20_);
v_code_19_ = v_value_32_;
v_s_20_ = v___x_33_;
goto _start;
}
case 1:
{
lean_object* v_decl_35_; lean_object* v_k_36_; lean_object* v_value_37_; lean_object* v___x_38_; 
v_decl_35_ = lean_ctor_get(v_code_19_, 0);
lean_inc_ref(v_decl_35_);
v_k_36_ = lean_ctor_get(v_code_19_, 1);
lean_inc_ref(v_k_36_);
lean_dec_ref_known(v_code_19_, 2);
v_value_37_ = lean_ctor_get(v_decl_35_, 4);
lean_inc_ref(v_value_37_);
lean_dec_ref(v_decl_35_);
v___x_38_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(v_pu_18_, v_k_36_, v_s_20_);
v_code_19_ = v_value_37_;
v_s_20_ = v___x_38_;
goto _start;
}
case 4:
{
lean_object* v_cases_40_; lean_object* v_alts_41_; lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v___x_44_; 
v_cases_40_ = lean_ctor_get(v_code_19_, 0);
lean_inc_ref(v_cases_40_);
lean_dec_ref_known(v_code_19_, 1);
v_alts_41_ = lean_ctor_get(v_cases_40_, 3);
lean_inc_ref(v_alts_41_);
lean_dec_ref(v_cases_40_);
v___x_42_ = lean_unsigned_to_nat(0u);
v___x_43_ = lean_array_get_size(v_alts_41_);
v___x_44_ = lean_nat_dec_lt(v___x_42_, v___x_43_);
if (v___x_44_ == 0)
{
lean_dec_ref(v_alts_41_);
return v_s_20_;
}
else
{
size_t v___x_45_; size_t v___x_46_; lean_object* v___x_47_; 
v___x_45_ = ((size_t)0ULL);
v___x_46_ = lean_usize_of_nat(v___x_43_);
v___x_47_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_spec__0(v_pu_18_, v_alts_41_, v___x_45_, v___x_46_, v_s_20_);
lean_dec_ref(v_alts_41_);
return v___x_47_;
}
}
default: 
{
lean_dec_ref(v_code_19_);
return v_s_20_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_spec__0(uint8_t v_pu_48_, lean_object* v_as_49_, size_t v_i_50_, size_t v_stop_51_, lean_object* v_b_52_){
_start:
{
lean_object* v___y_54_; uint8_t v___x_58_; 
v___x_58_ = lean_usize_dec_eq(v_i_50_, v_stop_51_);
if (v___x_58_ == 0)
{
lean_object* v___x_59_; 
v___x_59_ = lean_array_uget_borrowed(v_as_49_, v_i_50_);
switch(lean_obj_tag(v___x_59_))
{
case 0:
{
lean_object* v_code_60_; lean_object* v___x_61_; 
v_code_60_ = lean_ctor_get(v___x_59_, 2);
lean_inc_ref(v_code_60_);
v___x_61_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(v_pu_48_, v_code_60_, v_b_52_);
v___y_54_ = v___x_61_;
goto v___jp_53_;
}
case 1:
{
lean_object* v_code_62_; lean_object* v___x_63_; 
v_code_62_ = lean_ctor_get(v___x_59_, 1);
lean_inc_ref(v_code_62_);
v___x_63_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(v_pu_48_, v_code_62_, v_b_52_);
v___y_54_ = v___x_63_;
goto v___jp_53_;
}
case 2:
{
lean_object* v_code_64_; lean_object* v___x_65_; 
v_code_64_ = lean_ctor_get(v___x_59_, 0);
lean_inc_ref(v_code_64_);
v___x_65_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(v_pu_48_, v_code_64_, v_b_52_);
v___y_54_ = v___x_65_;
goto v___jp_53_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
return v_b_52_;
}
v___jp_53_:
{
size_t v___x_55_; size_t v___x_56_; 
v___x_55_ = ((size_t)1ULL);
v___x_56_ = lean_usize_add(v_i_50_, v___x_55_);
v_i_50_ = v___x_56_;
v_b_52_ = v___y_54_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_spec__0___boxed(lean_object* v_pu_66_, lean_object* v_as_67_, lean_object* v_i_68_, lean_object* v_stop_69_, lean_object* v_b_70_){
_start:
{
uint8_t v_pu_boxed_71_; size_t v_i_boxed_72_; size_t v_stop_boxed_73_; lean_object* v_res_74_; 
v_pu_boxed_71_ = lean_unbox(v_pu_66_);
v_i_boxed_72_ = lean_unbox_usize(v_i_68_);
lean_dec(v_i_68_);
v_stop_boxed_73_ = lean_unbox_usize(v_stop_69_);
lean_dec(v_stop_69_);
v_res_74_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls_spec__0(v_pu_boxed_71_, v_as_67_, v_i_boxed_72_, v_stop_boxed_73_, v_b_70_);
lean_dec_ref(v_as_67_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls___boxed(lean_object* v_pu_75_, lean_object* v_code_76_, lean_object* v_s_77_){
_start:
{
uint8_t v_pu_boxed_78_; lean_object* v_res_79_; 
v_pu_boxed_78_ = lean_unbox(v_pu_75_);
v_res_79_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(v_pu_boxed_78_, v_code_76_, v_s_77_);
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__0(lean_object* v_opts_80_, lean_object* v_opt_81_){
_start:
{
lean_object* v_name_82_; lean_object* v_defValue_83_; lean_object* v_map_84_; lean_object* v___x_85_; 
v_name_82_ = lean_ctor_get(v_opt_81_, 0);
v_defValue_83_ = lean_ctor_get(v_opt_81_, 1);
v_map_84_ = lean_ctor_get(v_opts_80_, 0);
v___x_85_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_84_, v_name_82_);
if (!lean_is_scalar(v___x_85_))
{
lean_object* v_val_86_; 
v_val_86_ = lean_ctor_get(v___x_85_, 0);
lean_inc(v_val_86_);
lean_dec_ref_known(v___x_85_, 1);
if (lean_obj_tag(v_val_86_) == 3)
{
lean_object* v_v_87_; 
v_v_87_ = lean_ctor_get(v_val_86_, 0);
lean_inc(v_v_87_);
lean_dec_ref_known(v_val_86_, 1);
return v_v_87_;
}
else
{
lean_dec(v_val_86_);
lean_inc(v_defValue_83_);
return v_defValue_83_;
}
}
else
{
lean_inc(v_defValue_83_);
return v_defValue_83_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__0___boxed(lean_object* v_opts_88_, lean_object* v_opt_89_){
_start:
{
lean_object* v_res_90_; 
v_res_90_ = l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__0(v_opts_88_, v_opt_89_);
lean_dec_ref(v_opt_89_);
lean_dec_ref(v_opts_88_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1___redArg(lean_object* v_v_91_, lean_object* v_f_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
if (lean_ptr_tag(v_v_91_) == 0)
{
lean_object* v_code_98_; lean_object* v___x_99_; 
v_code_98_ = lean_ctor_get(v_v_91_, 0);
lean_inc_ref(v_code_98_);
lean_dec_ref_known(v_v_91_, 1);
lean_inc(v___y_96_);
lean_inc_ref(v___y_95_);
lean_inc(v___y_94_);
lean_inc_ref(v___y_93_);
v___x_99_ = lean_apply_6(v_f_92_, v_code_98_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_99_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_99_);
lean_dec_ref(v___x_99_);
return _res;
}
else
{
uint8_t v___x_100_; uint8_t v_tag_101_; lean_object* v___x_102_; 
lean_dec_ref_known(v_v_91_, 1);
lean_dec_ref(v_f_92_);
v___x_100_ = 0;
v_tag_101_ = 0;
v___x_102_ = lean_box(v___x_100_);
struct lean_results_1 _res = {v___x_102_, v_tag_101_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1___redArg___boxed(lean_object* v_v_103_, lean_object* v_f_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
lean_object* v_res_110_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1___redArg(v_v_103_, v_f_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
v_res_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_110_, 0, _res.v0);
}
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1(uint8_t v_pu_111_, lean_object* v_v_112_, lean_object* v_f_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1___redArg(v_v_112_, v_f_113_, v___y_114_, v___y_115_, v___y_116_, v___y_117_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1___boxed(lean_object* v_pu_121_, lean_object* v_v_122_, lean_object* v_f_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
uint8_t v_pu_boxed_129_; lean_object* v_res_130_; 
v_pu_boxed_129_ = lean_unbox(v_pu_121_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1(v_pu_boxed_129_, v_v_122_, v_f_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
return v_res_130_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody___lam__0(lean_object* v_toSignature_131_, uint8_t v_a_132_, uint8_t v_pu_133_, lean_object* v_code_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
lean_object* v___x_140_; lean_object* v_env_141_; lean_object* v_name_142_; uint8_t v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_140_ = lean_st_ref_get(v___y_138_);
v_env_141_ = lean_ctor_get(v___x_140_, 0);
lean_inc_ref(v_env_141_);
lean_dec(v___x_140_);
v_name_142_ = lean_ctor_get(v_toSignature_131_, 0);
v___x_143_ = 1;
v___x_144_ = l_Lean_Environment_setExporting(v_env_141_, v___x_143_);
v___x_145_ = l_Lean_Environment_findAsync_x3f(v___x_144_, v_name_142_, v_a_132_);
lean_dec_ref(v___x_144_);
if (!lean_is_scalar(v___x_145_))
{
lean_object* v_val_148_; uint8_t v_kind_149_; uint8_t v___x_150_; uint8_t v___x_151_; 
v_val_148_ = lean_ctor_get(v___x_145_, 0);
lean_inc(v_val_148_);
lean_dec_ref_known(v___x_145_, 1);
v_kind_149_ = lean_ctor_get_uint8(v_val_148_, sizeof(void*)*3);
lean_dec(v_val_148_);
v___x_150_ = 0;
v___x_151_ = l_Lean_instBEqConstantKind_beq(v_kind_149_, v___x_150_);
if (v___x_151_ == 0)
{
uint8_t v_tag_152_; lean_object* v___x_153_; 
v_tag_152_ = 0;
v___x_153_ = lean_box(v___x_151_);
struct lean_results_1 _res = {v___x_153_, v_tag_152_};
return _res;
}
else
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v___x_157_; uint8_t v_tag_158_; lean_object* v___x_159_; 
v___x_154_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_137_);
v___x_155_ = l_Lean_Compiler_LCNF_compiler_small;
v___x_156_ = l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__0(v___x_154_, v___x_155_);
lean_dec_ref(v___x_154_);
v___x_157_ = l_Lean_Compiler_LCNF_Code_sizeLe(v_pu_133_, v_code_134_, v___x_156_);
lean_dec(v___x_156_);
v_tag_158_ = 0;
v___x_159_ = lean_box(v___x_157_);
struct lean_results_1 _res = {v___x_159_, v_tag_158_};
return _res;
}
}
else
{
uint8_t v_tag_146_; lean_object* v___x_147_; 
v_tag_146_ = 0;
v___x_147_ = lean_box(v_a_132_);
struct lean_results_1 _res = {v___x_147_, v_tag_146_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody___lam__0___boxed(lean_object* v_toSignature_160_, lean_object* v_a_161_, lean_object* v_pu_162_, lean_object* v_code_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_){
_start:
{
uint8_t v_a_767__boxed_169_; uint8_t v_pu_boxed_170_; lean_object* v_res_171_; 
v_a_767__boxed_169_ = lean_unbox(v_a_161_);
v_pu_boxed_170_ = lean_unbox(v_pu_162_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody___lam__0(v_toSignature_160_, v_a_767__boxed_169_, v_pu_boxed_170_, v_code_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_);
v_res_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_171_, 0, _res.v0);
}
lean_dec(v___y_167_);
lean_dec_ref(v___y_166_);
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec_ref(v_code_163_);
lean_dec_ref(v_toSignature_160_);
return v_res_171_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody(uint8_t v_pu_172_, lean_object* v_decl_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
lean_object* v___y_179_; uint8_t v___y_180_; 
lean_inc_ref(v_decl_173_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_isTemplateLike___redArg(v_decl_173_, v_a_176_, v_a_177_);
v___y_179_ = _res.v0;
v___y_180_ = _res.v1;
}
if (v___y_180_ == 0)
{
uint8_t v___x_181_; 
v___x_181_ = lean_unbox(v___y_179_);
if (v___x_181_ == 0)
{
lean_object* v_toSignature_182_; lean_object* v_value_183_; lean_object* v___x_184_; lean_object* v___f_185_; 
v_toSignature_182_ = lean_ctor_get(v_decl_173_, 0);
lean_inc_ref(v_toSignature_182_);
v_value_183_ = lean_ctor_get(v_decl_173_, 1);
lean_inc_ref(v_value_183_);
lean_dec_ref(v_decl_173_);
v___x_184_ = lean_box(v_pu_172_);
v___f_185_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody___lam__0___boxed), 9, 3);
lean_closure_set(v___f_185_, 0, v_toSignature_182_);
lean_closure_set(v___f_185_, 1, v___y_179_);
lean_closure_set(v___f_185_, 2, v___x_184_);
return l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody_spec__1___redArg(v_value_183_, v___f_185_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
}
else
{
lean_dec_ref(v_decl_173_);
struct lean_results_1 _res = {v___y_179_, v___y_180_};
return _res;
}
}
else
{
lean_dec_ref(v_decl_173_);
struct lean_results_1 _res = {v___y_179_, v___y_180_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody___boxed(lean_object* v_pu_188_, lean_object* v_decl_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_){
_start:
{
uint8_t v_pu_boxed_195_; lean_object* v_res_196_; 
v_pu_boxed_195_ = lean_unbox(v_pu_188_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody(v_pu_boxed_195_, v_decl_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_);
v_res_196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_196_, 0, _res.v0);
}
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec(v_a_191_);
lean_dec_ref(v_a_190_);
return v_res_196_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__0(void){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_197_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__1(void){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_198_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__0, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__0_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__0);
v___x_199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_199_, 0, v___x_198_);
return v___x_199_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2(void){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_200_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__1, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__1_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__1);
v___x_201_ = lean_unsigned_to_nat(0u);
v___x_202_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_202_, 0, v___x_201_);
lean_ctor_set(v___x_202_, 1, v___x_201_);
lean_ctor_set(v___x_202_, 2, v___x_201_);
lean_ctor_set(v___x_202_, 3, v___x_201_);
lean_ctor_set(v___x_202_, 4, v___x_200_);
lean_ctor_set(v___x_202_, 5, v___x_200_);
lean_ctor_set(v___x_202_, 6, v___x_200_);
lean_ctor_set(v___x_202_, 7, v___x_200_);
lean_ctor_set(v___x_202_, 8, v___x_200_);
lean_ctor_set(v___x_202_, 9, v___x_200_);
lean_ctor_set(v___x_202_, 10, v___x_200_);
return v___x_202_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0(lean_object* v_cls_206_, lean_object* v_msg_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_){
_start:
{
lean_object* v_ref_213_; lean_object* v___x_214_; lean_object* v_env_215_; lean_object* v___x_216_; lean_object* v___y_217_; uint8_t v___y_218_; 
v_ref_213_ = lean_ctor_get(v___y_210_, 2);
v___x_214_ = lean_st_ref_get(v___y_211_);
v_env_215_ = lean_ctor_get(v___x_214_, 0);
lean_inc_ref(v_env_215_);
lean_dec(v___x_214_);
v___x_216_ = lean_st_ref_get(v___y_209_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_208_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
lean_object* v_lctx_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_270_; 
v_lctx_219_ = lean_ctor_get(v___x_216_, 0);
v_isSharedCheck_270_ = !lean_is_exclusive(v___x_216_);
if (v_isSharedCheck_270_ == 0)
{
lean_object* v_unused_271_; 
v_unused_271_ = lean_ctor_get(v___x_216_, 1);
lean_dec(v_unused_271_);
v___x_221_ = v___x_216_;
v_isShared_222_ = v_isSharedCheck_270_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_lctx_219_);
lean_dec(v___x_216_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_270_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
uint8_t v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_223_ = lean_unbox(v___y_217_);
lean_dec(v___y_217_);
v___x_224_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_219_, v___x_223_);
lean_dec_ref(v_lctx_219_);
v___x_225_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_210_);
v___x_226_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2);
v___x_227_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_227_, 0, v_env_215_);
lean_ctor_set(v___x_227_, 1, v___x_226_);
lean_ctor_set(v___x_227_, 2, v___x_224_);
lean_ctor_set(v___x_227_, 3, v___x_225_);
if (v_isShared_222_ == 0)
{
lean_ctor_set_tag(v___x_221_, 4);
lean_ctor_set(v___x_221_, 1, v_msg_207_);
lean_ctor_set(v___x_221_, 0, v___x_227_);
v___x_229_ = v___x_221_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_269_, 1, v_msg_207_);
v___x_229_ = v_reuseFailAlloc_269_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_object* v___x_230_; lean_object* v_traceState_231_; lean_object* v_env_232_; lean_object* v_nextMacroScope_233_; lean_object* v_ngen_234_; lean_object* v_auxDeclNGen_235_; lean_object* v_cache_236_; lean_object* v_recordedDeps_237_; lean_object* v_messages_238_; lean_object* v_infoState_239_; lean_object* v_snapshotTasks_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_268_; 
v___x_230_ = lean_st_ref_take(v___y_211_);
v_traceState_231_ = lean_ctor_get(v___x_230_, 4);
v_env_232_ = lean_ctor_get(v___x_230_, 0);
v_nextMacroScope_233_ = lean_ctor_get(v___x_230_, 1);
v_ngen_234_ = lean_ctor_get(v___x_230_, 2);
v_auxDeclNGen_235_ = lean_ctor_get(v___x_230_, 3);
v_cache_236_ = lean_ctor_get(v___x_230_, 5);
v_recordedDeps_237_ = lean_ctor_get(v___x_230_, 6);
v_messages_238_ = lean_ctor_get(v___x_230_, 7);
v_infoState_239_ = lean_ctor_get(v___x_230_, 8);
v_snapshotTasks_240_ = lean_ctor_get(v___x_230_, 9);
v_isSharedCheck_268_ = !lean_is_exclusive(v___x_230_);
if (v_isSharedCheck_268_ == 0)
{
v___x_242_ = v___x_230_;
v_isShared_243_ = v_isSharedCheck_268_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_snapshotTasks_240_);
lean_inc(v_infoState_239_);
lean_inc(v_messages_238_);
lean_inc(v_recordedDeps_237_);
lean_inc(v_cache_236_);
lean_inc(v_traceState_231_);
lean_inc(v_auxDeclNGen_235_);
lean_inc(v_ngen_234_);
lean_inc(v_nextMacroScope_233_);
lean_inc(v_env_232_);
lean_dec(v___x_230_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_268_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
uint64_t v_tid_244_; lean_object* v_traces_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_267_; 
v_tid_244_ = lean_ctor_get_uint64(v_traceState_231_, sizeof(void*)*1);
v_traces_245_ = lean_ctor_get(v_traceState_231_, 0);
v_isSharedCheck_267_ = !lean_is_exclusive(v_traceState_231_);
if (v_isSharedCheck_267_ == 0)
{
v___x_247_ = v_traceState_231_;
v_isShared_248_ = v_isSharedCheck_267_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_traces_245_);
lean_dec(v_traceState_231_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_267_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
lean_object* v___x_249_; lean_object* v___x_250_; double v___x_251_; uint8_t v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_260_; 
v___x_249_ = lean_box(0);
v___x_250_ = lean_box(0);
v___x_251_ = lean_float_of_bits(0ULL);
v___x_252_ = 0;
v___x_253_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__3));
v___x_254_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_254_, 0, v_cls_206_);
lean_ctor_set(v___x_254_, 1, v___x_250_);
lean_ctor_set(v___x_254_, 2, v___x_253_);
lean_ctor_set_float(v___x_254_, sizeof(void*)*3, v___x_251_);
lean_ctor_set_float(v___x_254_, sizeof(void*)*3 + 8, v___x_251_);
lean_ctor_set_uint8(v___x_254_, sizeof(void*)*3 + 16, v___x_252_);
v___x_255_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__4));
v___x_256_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_256_, 0, v___x_254_);
lean_ctor_set(v___x_256_, 1, v___x_229_);
lean_ctor_set(v___x_256_, 2, v___x_255_);
lean_inc(v_ref_213_);
v___x_257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_257_, 0, v_ref_213_);
lean_ctor_set(v___x_257_, 1, v___x_256_);
v___x_258_ = l_Lean_PersistentArray_push___redArg(v_traces_245_, v___x_257_);
if (v_isShared_248_ == 0)
{
lean_ctor_set(v___x_247_, 0, v___x_258_);
v___x_260_ = v___x_247_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v___x_258_);
lean_ctor_set_uint64(v_reuseFailAlloc_266_, sizeof(void*)*1, v_tid_244_);
v___x_260_ = v_reuseFailAlloc_266_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
lean_object* v___x_262_; 
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 4, v___x_260_);
v___x_262_ = v___x_242_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_env_232_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_nextMacroScope_233_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v_ngen_234_);
lean_ctor_set(v_reuseFailAlloc_265_, 3, v_auxDeclNGen_235_);
lean_ctor_set(v_reuseFailAlloc_265_, 4, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_265_, 5, v_cache_236_);
lean_ctor_set(v_reuseFailAlloc_265_, 6, v_recordedDeps_237_);
lean_ctor_set(v_reuseFailAlloc_265_, 7, v_messages_238_);
lean_ctor_set(v_reuseFailAlloc_265_, 8, v_infoState_239_);
lean_ctor_set(v_reuseFailAlloc_265_, 9, v_snapshotTasks_240_);
v___x_262_ = v_reuseFailAlloc_265_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
lean_object* v___x_263_; uint8_t v_tag_264_; 
v___x_263_ = lean_st_ref_put(v___y_211_, v___x_262_);
v_tag_264_ = 0;
struct lean_results_1 _res = {v___x_249_, v_tag_264_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_272_; 
lean_dec(v___x_216_);
lean_dec_ref(v_env_215_);
lean_dec_ref(v_msg_207_);
lean_dec(v_cls_206_);
v_tag_272_ = 1;
struct lean_results_1 _res = {v___y_217_, v_tag_272_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___boxed(lean_object* v_cls_273_, lean_object* v_msg_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_){
_start:
{
lean_object* v_res_280_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0(v_cls_273_, v_msg_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_);
v_res_280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_280_, 0, _res.v0);
}
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
lean_dec(v___y_276_);
lean_dec_ref(v___y_275_);
return v_res_280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2___redArg(lean_object* v_f_281_, lean_object* v_v_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_){
_start:
{
if (lean_ptr_tag(v_v_282_) == 0)
{
lean_object* v_code_288_; lean_object* v___x_289_; 
v_code_288_ = lean_ctor_get(v_v_282_, 0);
lean_inc_ref(v_code_288_);
lean_dec_ref_known(v_v_282_, 1);
lean_inc(v___y_286_);
lean_inc_ref(v___y_285_);
lean_inc(v___y_284_);
lean_inc_ref(v___y_283_);
v___x_289_ = lean_apply_6(v_f_281_, v_code_288_, v___y_283_, v___y_284_, v___y_285_, v___y_286_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_289_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_289_);
lean_dec_ref(v___x_289_);
return _res;
}
else
{
lean_object* v___x_290_; uint8_t v_tag_291_; 
lean_dec_ref_known(v_v_282_, 1);
lean_dec_ref(v_f_281_);
v___x_290_ = lean_box(0);
v_tag_291_ = 0;
struct lean_results_1 _res = {v___x_290_, v_tag_291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2___redArg___boxed(lean_object* v_f_292_, lean_object* v_v_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_){
_start:
{
lean_object* v_res_299_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2___redArg(v_f_292_, v_v_293_, v___y_294_, v___y_295_, v___y_296_, v___y_297_);
v_res_299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_299_, 0, _res.v0);
}
lean_dec(v___y_297_);
lean_dec_ref(v___y_296_);
lean_dec(v___y_295_);
lean_dec_ref(v___y_294_);
return v_res_299_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2(uint8_t v_pu_300_, lean_object* v_f_301_, lean_object* v_v_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2___redArg(v_f_301_, v_v_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2___boxed(lean_object* v_pu_310_, lean_object* v_f_311_, lean_object* v_v_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_){
_start:
{
uint8_t v_pu_boxed_318_; lean_object* v_res_319_; 
v_pu_boxed_318_ = lean_unbox(v_pu_310_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2(v_pu_boxed_318_, v_f_311_, v_v_312_, v___y_313_, v___y_314_, v___y_315_, v___y_316_);
v_res_319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_319_, 0, _res.v0);
}
lean_dec(v___y_316_);
lean_dec_ref(v___y_315_);
lean_dec(v___y_314_);
lean_dec_ref(v___y_313_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_markDeclPublicRec___lam__0___boxed(lean_object* v_pu_320_, lean_object* v_phase_321_, lean_object* v_decl_322_, lean_object* v_code_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_){
_start:
{
uint8_t v_pu_boxed_329_; uint8_t v_phase_boxed_330_; lean_object* v_res_331_; 
v_pu_boxed_329_ = lean_unbox(v_pu_320_);
v_phase_boxed_330_ = lean_unbox(v_phase_321_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_markDeclPublicRec___lam__0(v_pu_boxed_329_, v_phase_boxed_330_, v_decl_322_, v_code_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_);
v_res_331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_331_, 0, _res.v0);
}
lean_dec(v___y_327_);
lean_dec_ref(v___y_326_);
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
return v_res_331_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_markDeclPublicRec___closed__0(void){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__0, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__0_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__0);
v___x_333_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_333_, 0, v___x_332_);
return v___x_333_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1(void){
_start:
{
lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_334_ = lean_obj_once(&l_Lean_Compiler_LCNF_markDeclPublicRec___closed__0, &l_Lean_Compiler_LCNF_markDeclPublicRec___closed__0_once, _init_l_Lean_Compiler_LCNF_markDeclPublicRec___closed__0);
v___x_335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
lean_ctor_set(v___x_335_, 1, v___x_334_);
return v___x_335_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5(void){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_344_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__2));
v___x_345_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__4));
v___x_346_ = l_Lean_Name_append(v___x_345_, v___x_344_);
return v___x_346_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7(void){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_348_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__6));
v___x_349_ = l_Lean_stringToMessageData(v___x_348_);
return v___x_349_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_markDeclPublicRec___closed__3(void){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_351_ = ((lean_object*)(l_Lean_Compiler_LCNF_markDeclPublicRec___closed__2));
v___x_352_ = l_Lean_stringToMessageData(v___x_351_);
return v___x_352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_markDeclPublicRec(uint8_t v_pu_353_, uint8_t v_phase_354_, lean_object* v_decl_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___f_363_; lean_object* v___y_365_; lean_object* v___y_366_; lean_object* v___y_367_; lean_object* v___y_368_; lean_object* v___x_372_; lean_object* v_toSignature_373_; lean_object* v_env_374_; lean_object* v_nextMacroScope_375_; lean_object* v_ngen_376_; lean_object* v_auxDeclNGen_377_; lean_object* v_traceState_378_; lean_object* v_recordedDeps_379_; lean_object* v_messages_380_; lean_object* v_infoState_381_; lean_object* v_snapshotTasks_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_441_; 
v___x_361_ = lean_box(v_pu_353_);
v___x_362_ = lean_box(v_phase_354_);
lean_inc_ref(v_decl_355_);
v___f_363_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_markDeclPublicRec___lam__0___boxed), 9, 3);
lean_closure_set(v___f_363_, 0, v___x_361_);
lean_closure_set(v___f_363_, 1, v___x_362_);
lean_closure_set(v___f_363_, 2, v_decl_355_);
v___x_372_ = lean_st_ref_take(v_a_359_);
v_toSignature_373_ = lean_ctor_get(v_decl_355_, 0);
v_env_374_ = lean_ctor_get(v___x_372_, 0);
v_nextMacroScope_375_ = lean_ctor_get(v___x_372_, 1);
v_ngen_376_ = lean_ctor_get(v___x_372_, 2);
v_auxDeclNGen_377_ = lean_ctor_get(v___x_372_, 3);
v_traceState_378_ = lean_ctor_get(v___x_372_, 4);
v_recordedDeps_379_ = lean_ctor_get(v___x_372_, 6);
v_messages_380_ = lean_ctor_get(v___x_372_, 7);
v_infoState_381_ = lean_ctor_get(v___x_372_, 8);
v_snapshotTasks_382_ = lean_ctor_get(v___x_372_, 9);
v_isSharedCheck_441_ = !lean_is_exclusive(v___x_372_);
if (v_isSharedCheck_441_ == 0)
{
lean_object* v_unused_442_; 
v_unused_442_ = lean_ctor_get(v___x_372_, 5);
lean_dec(v_unused_442_);
v___x_384_ = v___x_372_;
v_isShared_385_ = v_isSharedCheck_441_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_snapshotTasks_382_);
lean_inc(v_infoState_381_);
lean_inc(v_messages_380_);
lean_inc(v_recordedDeps_379_);
lean_inc(v_traceState_378_);
lean_inc(v_auxDeclNGen_377_);
lean_inc(v_ngen_376_);
lean_inc(v_nextMacroScope_375_);
lean_inc(v_env_374_);
lean_dec(v___x_372_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_441_;
goto v_resetjp_383_;
}
v___jp_364_:
{
lean_object* v_value_369_; 
v_value_369_ = lean_ctor_get(v_decl_355_, 1);
lean_inc_ref(v_value_369_);
lean_dec_ref(v_decl_355_);
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__2___redArg(v___f_363_, v_value_369_, v___y_365_, v___y_366_, v___y_367_, v___y_368_);
}
v_resetjp_383_:
{
lean_object* v_name_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___y_390_; lean_object* v___y_391_; lean_object* v___y_392_; lean_object* v___y_393_; lean_object* v___x_415_; 
v_name_386_ = lean_ctor_get(v_toSignature_373_, 0);
lean_inc(v_name_386_);
v___x_387_ = l_Lean_Compiler_LCNF_setDeclPublic(v_env_374_, v_name_386_);
v___x_388_ = lean_obj_once(&l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1, &l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1_once, _init_l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1);
if (v_isShared_385_ == 0)
{
lean_ctor_set(v___x_384_, 5, v___x_388_);
lean_ctor_set(v___x_384_, 0, v___x_387_);
v___x_415_ = v___x_384_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v___x_387_);
lean_ctor_set(v_reuseFailAlloc_440_, 1, v_nextMacroScope_375_);
lean_ctor_set(v_reuseFailAlloc_440_, 2, v_ngen_376_);
lean_ctor_set(v_reuseFailAlloc_440_, 3, v_auxDeclNGen_377_);
lean_ctor_set(v_reuseFailAlloc_440_, 4, v_traceState_378_);
lean_ctor_set(v_reuseFailAlloc_440_, 5, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_440_, 6, v_recordedDeps_379_);
lean_ctor_set(v_reuseFailAlloc_440_, 7, v_messages_380_);
lean_ctor_set(v_reuseFailAlloc_440_, 8, v_infoState_381_);
lean_ctor_set(v_reuseFailAlloc_440_, 9, v_snapshotTasks_382_);
v___x_415_ = v_reuseFailAlloc_440_;
goto v_reusejp_414_;
}
v___jp_389_:
{
lean_object* v___x_394_; lean_object* v_env_395_; lean_object* v_nextMacroScope_396_; lean_object* v_ngen_397_; lean_object* v_auxDeclNGen_398_; lean_object* v_traceState_399_; lean_object* v_recordedDeps_400_; lean_object* v_messages_401_; lean_object* v_infoState_402_; lean_object* v_snapshotTasks_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_412_; 
v___x_394_ = lean_st_ref_take(v___y_393_);
v_env_395_ = lean_ctor_get(v___x_394_, 0);
v_nextMacroScope_396_ = lean_ctor_get(v___x_394_, 1);
v_ngen_397_ = lean_ctor_get(v___x_394_, 2);
v_auxDeclNGen_398_ = lean_ctor_get(v___x_394_, 3);
v_traceState_399_ = lean_ctor_get(v___x_394_, 4);
v_recordedDeps_400_ = lean_ctor_get(v___x_394_, 6);
v_messages_401_ = lean_ctor_get(v___x_394_, 7);
v_infoState_402_ = lean_ctor_get(v___x_394_, 8);
v_snapshotTasks_403_ = lean_ctor_get(v___x_394_, 9);
v_isSharedCheck_412_ = !lean_is_exclusive(v___x_394_);
if (v_isSharedCheck_412_ == 0)
{
lean_object* v_unused_413_; 
v_unused_413_ = lean_ctor_get(v___x_394_, 5);
lean_dec(v_unused_413_);
v___x_405_ = v___x_394_;
v_isShared_406_ = v_isSharedCheck_412_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_snapshotTasks_403_);
lean_inc(v_infoState_402_);
lean_inc(v_messages_401_);
lean_inc(v_recordedDeps_400_);
lean_inc(v_traceState_399_);
lean_inc(v_auxDeclNGen_398_);
lean_inc(v_ngen_397_);
lean_inc(v_nextMacroScope_396_);
lean_inc(v_env_395_);
lean_dec(v___x_394_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_412_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_407_; lean_object* v___x_409_; 
lean_inc(v_name_386_);
v___x_407_ = l_Lean_Compiler_LCNF_setDeclTransparent(v_env_395_, v_phase_354_, v_name_386_);
if (v_isShared_406_ == 0)
{
lean_ctor_set(v___x_405_, 5, v___x_388_);
lean_ctor_set(v___x_405_, 0, v___x_407_);
v___x_409_ = v___x_405_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v_nextMacroScope_396_);
lean_ctor_set(v_reuseFailAlloc_411_, 2, v_ngen_397_);
lean_ctor_set(v_reuseFailAlloc_411_, 3, v_auxDeclNGen_398_);
lean_ctor_set(v_reuseFailAlloc_411_, 4, v_traceState_399_);
lean_ctor_set(v_reuseFailAlloc_411_, 5, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_411_, 6, v_recordedDeps_400_);
lean_ctor_set(v_reuseFailAlloc_411_, 7, v_messages_401_);
lean_ctor_set(v_reuseFailAlloc_411_, 8, v_infoState_402_);
lean_ctor_set(v_reuseFailAlloc_411_, 9, v_snapshotTasks_403_);
v___x_409_ = v_reuseFailAlloc_411_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
lean_object* v___x_410_; 
v___x_410_ = lean_st_ref_put(v___y_393_, v___x_409_);
v___y_365_ = v___y_390_;
v___y_366_ = v___y_391_;
v___y_367_ = v___y_392_;
v___y_368_ = v___y_393_;
goto v___jp_364_;
}
}
}
v_reusejp_414_:
{
lean_object* v___x_416_; lean_object* v___y_417_; uint8_t v___y_418_; 
v___x_416_ = lean_st_ref_put(v_a_359_, v___x_415_);
lean_inc_ref(v_decl_355_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_shouldExportBody(v_pu_353_, v_decl_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
if (v___y_418_ == 0)
{
uint8_t v___x_419_; 
v___x_419_ = lean_unbox(v___y_417_);
lean_dec(v___y_417_);
if (v___x_419_ == 0)
{
lean_object* v___x_420_; uint8_t v_tag_421_; 
lean_dec_ref(v___f_363_);
lean_dec_ref(v_decl_355_);
v___x_420_ = lean_box(0);
v_tag_421_ = 0;
struct lean_results_1 _res = {v___x_420_, v_tag_421_};
return _res;
}
else
{
lean_object* v___x_422_; lean_object* v_env_423_; uint8_t v___x_424_; 
v___x_422_ = lean_st_ref_get(v_a_359_);
v_env_423_ = lean_ctor_get(v___x_422_, 0);
lean_inc_ref(v_env_423_);
lean_dec(v___x_422_);
v___x_424_ = l_Lean_Compiler_LCNF_isDeclTransparent(v_env_423_, v_phase_354_, v_name_386_);
lean_dec_ref(v_env_423_);
if (v___x_424_ == 0)
{
lean_object* v_toCold_425_; lean_object* v_options_426_; uint8_t v_hasTrace_427_; 
v_toCold_425_ = lean_ctor_get(v_a_358_, 0);
v_options_426_ = lean_ctor_get(v_toCold_425_, 2);
v_hasTrace_427_ = lean_ctor_get_uint8(v_options_426_, sizeof(void*)*1);
if (v_hasTrace_427_ == 0)
{
v___y_390_ = v_a_356_;
v___y_391_ = v_a_357_;
v___y_392_ = v_a_358_;
v___y_393_ = v_a_359_;
goto v___jp_389_;
}
else
{
lean_object* v_inheritedTraceOptions_428_; lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v___x_431_; 
v_inheritedTraceOptions_428_ = lean_ctor_get(v_toCold_425_, 11);
v___x_429_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__2));
v___x_430_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5);
v___x_431_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_428_, v_options_426_, v___x_430_);
if (v___x_431_ == 0)
{
v___y_390_ = v_a_356_;
v___y_391_ = v_a_357_;
v___y_392_ = v_a_358_;
v___y_393_ = v_a_359_;
goto v___jp_389_;
}
else
{
lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___y_437_; uint8_t v___y_438_; 
v___x_432_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7);
lean_inc(v_name_386_);
v___x_433_ = l_Lean_MessageData_ofName(v_name_386_);
v___x_434_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_434_, 0, v___x_432_);
lean_ctor_set(v___x_434_, 1, v___x_433_);
v___x_435_ = lean_obj_once(&l_Lean_Compiler_LCNF_markDeclPublicRec___closed__3, &l_Lean_Compiler_LCNF_markDeclPublicRec___closed__3_once, _init_l_Lean_Compiler_LCNF_markDeclPublicRec___closed__3);
v___x_436_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_434_);
lean_ctor_set(v___x_436_, 1, v___x_435_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0(v___x_429_, v___x_436_, v_a_356_, v_a_357_, v_a_358_, v_a_359_);
v___y_437_ = _res.v0;
v___y_438_ = _res.v1;
}
if (v___y_438_ == 0)
{
lean_dec(v___y_437_);
v___y_390_ = v_a_356_;
v___y_391_ = v_a_357_;
v___y_392_ = v_a_358_;
v___y_393_ = v_a_359_;
goto v___jp_389_;
}
else
{
lean_dec_ref(v___f_363_);
lean_dec_ref(v_decl_355_);
struct lean_results_1 _res = {v___y_437_, v___y_438_};
return _res;
}
}
}
}
else
{
v___y_365_ = v_a_356_;
v___y_366_ = v_a_357_;
v___y_367_ = v_a_358_;
v___y_368_ = v_a_359_;
goto v___jp_364_;
}
}
}
else
{
uint8_t v_tag_439_; 
lean_dec_ref(v___f_363_);
lean_dec_ref(v_decl_355_);
v_tag_439_ = 1;
struct lean_results_1 _res = {v___y_417_, v_tag_439_};
return _res;
}
}
}
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__9(void){
_start:
{
lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_444_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__8));
v___x_445_ = l_Lean_stringToMessageData(v___x_444_);
return v___x_445_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1(uint8_t v_phase_446_, lean_object* v_decl_447_, lean_object* v_init_448_, lean_object* v_x_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
if (!lean_is_scalar(v_x_449_))
{
lean_object* v_k_455_; lean_object* v_l_456_; lean_object* v_r_457_; lean_object* v___x_458_; lean_object* v___y_459_; uint8_t v___y_460_; 
v_k_455_ = lean_ctor_get(v_x_449_, 1);
lean_inc(v_k_455_);
v_l_456_ = lean_ctor_get(v_x_449_, 3);
lean_inc(v_l_456_);
v_r_457_ = lean_ctor_get(v_x_449_, 4);
lean_inc(v_r_457_);
lean_dec_ref_known(v_x_449_, 5);
v___x_458_ = lean_box(0);
lean_inc_ref(v_decl_447_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1(v_phase_446_, v_decl_447_, v_init_448_, v_l_456_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
if (v___y_460_ == 0)
{
lean_object* v___y_461_; uint8_t v___y_462_; 
lean_dec(v___y_459_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getLocalDeclAt_x3f___redArg(v_k_455_, v_phase_446_, v___y_453_);
v___y_461_ = _res.v0;
v___y_462_ = _res.v1;
}
if (v___y_462_ == 0)
{
if (lean_obj_tag(v___y_461_) == 1)
{
lean_object* v_val_463_; lean_object* v___y_465_; lean_object* v___y_466_; lean_object* v___y_467_; lean_object* v___y_468_; lean_object* v___x_475_; lean_object* v_env_476_; uint8_t v___x_477_; 
v_val_463_ = lean_ctor_get(v___y_461_, 0);
lean_inc(v_val_463_);
lean_dec_ref_known(v___y_461_, 1);
v___x_475_ = lean_st_ref_get(v___y_453_);
v_env_476_ = lean_ctor_get(v___x_475_, 0);
lean_inc_ref(v_env_476_);
lean_dec(v___x_475_);
v___x_477_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_476_, v_k_455_);
lean_dec_ref(v_env_476_);
if (v___x_477_ == 0)
{
lean_object* v_toCold_478_; lean_object* v_options_479_; uint8_t v_hasTrace_480_; 
v_toCold_478_ = lean_ctor_get(v___y_452_, 0);
v_options_479_ = lean_ctor_get(v_toCold_478_, 2);
v_hasTrace_480_ = lean_ctor_get_uint8(v_options_479_, sizeof(void*)*1);
if (v_hasTrace_480_ == 0)
{
lean_dec(v_k_455_);
v___y_465_ = v___y_450_;
v___y_466_ = v___y_451_;
v___y_467_ = v___y_452_;
v___y_468_ = v___y_453_;
goto v___jp_464_;
}
else
{
lean_object* v_inheritedTraceOptions_481_; lean_object* v___x_482_; lean_object* v___x_483_; uint8_t v___x_484_; 
v_inheritedTraceOptions_481_ = lean_ctor_get(v_toCold_478_, 11);
v___x_482_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__2));
v___x_483_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5);
v___x_484_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_481_, v_options_479_, v___x_483_);
if (v___x_484_ == 0)
{
lean_dec(v_k_455_);
v___y_465_ = v___y_450_;
v___y_466_ = v___y_451_;
v___y_467_ = v___y_452_;
v___y_468_ = v___y_453_;
goto v___jp_464_;
}
else
{
lean_object* v_toSignature_485_; lean_object* v_name_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___y_494_; uint8_t v___y_495_; 
v_toSignature_485_ = lean_ctor_get(v_decl_447_, 0);
v_name_486_ = lean_ctor_get(v_toSignature_485_, 0);
v___x_487_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7);
v___x_488_ = l_Lean_MessageData_ofName(v_k_455_);
v___x_489_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_489_, 0, v___x_487_);
lean_ctor_set(v___x_489_, 1, v___x_488_);
v___x_490_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__9, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__9_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__9);
v___x_491_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_491_, 0, v___x_489_);
lean_ctor_set(v___x_491_, 1, v___x_490_);
lean_inc(v_name_486_);
v___x_492_ = l_Lean_MessageData_ofName(v_name_486_);
v___x_493_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_493_, 0, v___x_491_);
lean_ctor_set(v___x_493_, 1, v___x_492_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0(v___x_482_, v___x_493_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
lean_dec(v___y_494_);
v___y_465_ = v___y_450_;
v___y_466_ = v___y_451_;
v___y_467_ = v___y_452_;
v___y_468_ = v___y_453_;
goto v___jp_464_;
}
else
{
uint8_t v_tag_496_; 
lean_dec(v_val_463_);
lean_dec(v_r_457_);
lean_dec_ref(v_decl_447_);
v_tag_496_ = 1;
struct lean_results_1 _res = {v___y_494_, v_tag_496_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_463_);
lean_dec(v_k_455_);
v_init_448_ = v___x_458_;
v_x_449_ = v_r_457_;
goto _start;
}
v___jp_464_:
{
uint8_t v___x_469_; lean_object* v___y_470_; uint8_t v___y_471_; 
v___x_469_ = l_Lean_Compiler_LCNF_Phase_toPurity(v_phase_446_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_markDeclPublicRec(v___x_469_, v_phase_446_, v_val_463_, v___y_465_, v___y_466_, v___y_467_, v___y_468_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
if (v___y_471_ == 0)
{
lean_dec(v___y_470_);
v_init_448_ = v___x_458_;
v_x_449_ = v_r_457_;
goto _start;
}
else
{
uint8_t v_tag_474_; 
lean_dec(v_r_457_);
lean_dec_ref(v_decl_447_);
v_tag_474_ = 1;
struct lean_results_1 _res = {v___y_470_, v_tag_474_};
return _res;
}
}
}
else
{
lean_dec(v___y_461_);
lean_dec(v_k_455_);
v_init_448_ = v___x_458_;
v_x_449_ = v_r_457_;
goto _start;
}
}
else
{
uint8_t v_tag_501_; 
lean_dec(v_r_457_);
lean_dec(v_k_455_);
lean_dec_ref(v_decl_447_);
v_tag_501_ = 1;
struct lean_results_1 _res = {v___y_461_, v_tag_501_};
return _res;
}
}
else
{
lean_dec(v_r_457_);
lean_dec(v_k_455_);
lean_dec_ref(v_decl_447_);
struct lean_results_1 _res = {v___y_459_, v___y_460_};
return _res;
}
}
else
{
lean_object* v___x_502_; uint8_t v_tag_503_; 
lean_dec_ref(v_decl_447_);
v___x_502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_502_, 0, v_init_448_);
v_tag_503_ = 0;
struct lean_results_1 _res = {v___x_502_, v_tag_503_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_markDeclPublicRec___lam__0(uint8_t v_pu_504_, uint8_t v_phase_505_, lean_object* v_decl_506_, lean_object* v_code_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___y_516_; uint8_t v___y_517_; 
v___x_513_ = l_Lean_NameSet_empty;
v___x_514_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(v_pu_504_, v_code_507_, v___x_513_);
v___x_515_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1(v_phase_505_, v_decl_506_, v___x_515_, v___x_514_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
v___y_516_ = _res.v0;
v___y_517_ = _res.v1;
}
if (v___y_517_ == 0)
{
uint8_t v_tag_518_; 
lean_dec(v___y_516_);
v_tag_518_ = 0;
struct lean_results_1 _res = {v___x_515_, v_tag_518_};
return _res;
}
else
{
uint8_t v_tag_519_; 
v_tag_519_ = 1;
struct lean_results_1 _res = {v___y_516_, v_tag_519_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___boxed(lean_object* v_phase_520_, lean_object* v_decl_521_, lean_object* v_init_522_, lean_object* v_x_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_){
_start:
{
uint8_t v_phase_boxed_529_; lean_object* v_res_530_; 
v_phase_boxed_529_ = lean_unbox(v_phase_520_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1(v_phase_boxed_529_, v_decl_521_, v_init_522_, v_x_523_, v___y_524_, v___y_525_, v___y_526_, v___y_527_);
v_res_530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_530_, 0, _res.v0);
}
lean_dec(v___y_527_);
lean_dec_ref(v___y_526_);
lean_dec(v___y_525_);
lean_dec_ref(v___y_524_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_markDeclPublicRec___boxed(lean_object* v_pu_531_, lean_object* v_phase_532_, lean_object* v_decl_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_){
_start:
{
uint8_t v_pu_boxed_539_; uint8_t v_phase_boxed_540_; lean_object* v_res_541_; 
v_pu_boxed_539_ = lean_unbox(v_pu_531_);
v_phase_boxed_540_ = lean_unbox(v_phase_532_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_markDeclPublicRec(v_pu_boxed_539_, v_phase_boxed_540_, v_decl_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_);
v_res_541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_541_, 0, _res.v0);
}
lean_dec(v_a_537_);
lean_dec_ref(v_a_536_);
lean_dec(v_a_535_);
lean_dec_ref(v_a_534_);
return v_res_541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(lean_object* v_msg_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_){
_start:
{
lean_object* v_ref_548_; lean_object* v___x_549_; lean_object* v_env_550_; lean_object* v___x_551_; lean_object* v___y_552_; uint8_t v___y_553_; 
v_ref_548_ = lean_ctor_get(v___y_545_, 2);
v___x_549_ = lean_st_ref_get(v___y_546_);
v_env_550_ = lean_ctor_get(v___x_549_, 0);
lean_inc_ref(v_env_550_);
lean_dec(v___x_549_);
v___x_551_ = lean_st_ref_get(v___y_544_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_543_);
v___y_552_ = _res.v0;
v___y_553_ = _res.v1;
}
if (v___y_553_ == 0)
{
lean_object* v_lctx_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_568_; 
v_lctx_554_ = lean_ctor_get(v___x_551_, 0);
v_isSharedCheck_568_ = !lean_is_exclusive(v___x_551_);
if (v_isSharedCheck_568_ == 0)
{
lean_object* v_unused_569_; 
v_unused_569_ = lean_ctor_get(v___x_551_, 1);
lean_dec(v_unused_569_);
v___x_556_ = v___x_551_;
v_isShared_557_ = v_isSharedCheck_568_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_lctx_554_);
lean_dec(v___x_551_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_568_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
uint8_t v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_564_; 
v___x_558_ = lean_unbox(v___y_552_);
lean_dec(v___y_552_);
v___x_559_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_554_, v___x_558_);
lean_dec_ref(v_lctx_554_);
v___x_560_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_545_);
v___x_561_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2);
v___x_562_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_562_, 0, v_env_550_);
lean_ctor_set(v___x_562_, 1, v___x_561_);
lean_ctor_set(v___x_562_, 2, v___x_559_);
lean_ctor_set(v___x_562_, 3, v___x_560_);
if (v_isShared_557_ == 0)
{
lean_ctor_set_tag(v___x_556_, 4);
lean_ctor_set(v___x_556_, 1, v_msg_542_);
lean_ctor_set(v___x_556_, 0, v___x_562_);
v___x_564_ = v___x_556_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v___x_562_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v_msg_542_);
v___x_564_ = v_reuseFailAlloc_567_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
lean_object* v___x_565_; uint8_t v_tag_566_; 
lean_inc(v_ref_548_);
v___x_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_565_, 0, v_ref_548_);
lean_ctor_set(v___x_565_, 1, v___x_564_);
v_tag_566_ = 1;
struct lean_results_1 _res = {v___x_565_, v_tag_566_};
return _res;
}
}
}
else
{
uint8_t v_tag_570_; 
lean_dec(v___x_551_);
lean_dec_ref(v_env_550_);
lean_dec_ref(v_msg_542_);
v_tag_570_ = 1;
struct lean_results_1 _res = {v___y_552_, v_tag_570_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg___boxed(lean_object* v_msg_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
lean_object* v_res_577_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(v_msg_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_);
v_res_577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_577_, 0, _res.v0);
}
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
return v_res_577_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0(lean_object* v_00_u03b1_578_, lean_object* v_msg_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(v_msg_579_, v___y_581_, v___y_582_, v___y_583_, v___y_584_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___boxed(lean_object* v_00_u03b1_588_, lean_object* v_msg_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_){
_start:
{
lean_object* v_res_596_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0(v_00_u03b1_588_, v_msg_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_, v___y_594_);
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
lean_dec(v___y_594_);
lean_dec_ref(v___y_593_);
lean_dec(v___y_592_);
lean_dec_ref(v___y_591_);
lean_dec(v___y_590_);
return v_res_596_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__1(lean_object* v_opts_597_, lean_object* v_opt_598_){
_start:
{
lean_object* v_name_599_; lean_object* v_defValue_600_; lean_object* v_map_601_; lean_object* v___x_602_; 
v_name_599_ = lean_ctor_get(v_opt_598_, 0);
v_defValue_600_ = lean_ctor_get(v_opt_598_, 1);
v_map_601_ = lean_ctor_get(v_opts_597_, 0);
v___x_602_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_601_, v_name_599_);
if (!lean_is_scalar(v___x_602_))
{
lean_object* v_val_604_; 
v_val_604_ = lean_ctor_get(v___x_602_, 0);
lean_inc(v_val_604_);
lean_dec_ref_known(v___x_602_, 1);
if (lean_obj_tag(v_val_604_) == 1)
{
uint8_t v_v_605_; 
v_v_605_ = lean_ctor_get_uint8(v_val_604_, 0);
lean_dec_ref_known(v_val_604_, 0);
return v_v_605_;
}
else
{
uint8_t v___x_606_; 
lean_dec(v_val_604_);
v___x_606_ = lean_unbox(v_defValue_600_);
return v___x_606_;
}
}
else
{
uint8_t v___x_603_; 
v___x_603_ = lean_unbox(v_defValue_600_);
return v___x_603_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__1___boxed(lean_object* v_opts_607_, lean_object* v_opt_608_){
_start:
{
uint8_t v_res_609_; lean_object* v_r_610_; 
v_res_609_ = l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__1(v_opts_607_, v_opt_608_);
lean_dec_ref(v_opt_608_);
lean_dec_ref(v_opts_607_);
v_r_610_ = lean_box(v_res_609_);
return v_r_610_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3___redArg(lean_object* v_f_611_, lean_object* v_v_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
if (lean_ptr_tag(v_v_612_) == 0)
{
lean_object* v_code_619_; lean_object* v___x_620_; 
v_code_619_ = lean_ctor_get(v_v_612_, 0);
lean_inc_ref(v_code_619_);
lean_dec_ref_known(v_v_612_, 1);
lean_inc(v___y_617_);
lean_inc_ref(v___y_616_);
lean_inc(v___y_615_);
lean_inc_ref(v___y_614_);
v___x_620_ = lean_apply_7(v_f_611_, v_code_619_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_620_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_620_);
lean_dec_ref(v___x_620_);
return _res;
}
else
{
lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v_tag_623_; 
lean_dec_ref_known(v_v_612_, 1);
lean_dec_ref(v_f_611_);
v___x_621_ = lean_box(0);
v___x_622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_622_, 0, v___x_621_);
lean_ctor_set(v___x_622_, 1, v___y_613_);
v_tag_623_ = 0;
struct lean_results_1 _res = {v___x_622_, v_tag_623_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3___redArg___boxed(lean_object* v_f_624_, lean_object* v_v_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
lean_object* v_res_632_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3___redArg(v_f_624_, v_v_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_);
v_res_632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_632_, 0, _res.v0);
}
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
lean_dec(v___y_628_);
lean_dec_ref(v___y_627_);
return v_res_632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3(uint8_t v_pu_633_, lean_object* v_f_634_, lean_object* v_v_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3___redArg(v_f_634_, v_v_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3___boxed(lean_object* v_pu_644_, lean_object* v_f_645_, lean_object* v_v_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
uint8_t v_pu_boxed_653_; lean_object* v_res_654_; 
v_pu_boxed_653_ = lean_unbox(v_pu_644_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3(v_pu_boxed_653_, v_f_645_, v_v_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_);
v_res_654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_654_, 0, _res.v0);
}
lean_dec(v___y_651_);
lean_dec_ref(v___y_650_);
lean_dec(v___y_649_);
lean_dec_ref(v___y_648_);
return v_res_654_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__1(void){
_start:
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__0));
v___x_657_ = l_Lean_stringToMessageData(v___x_656_);
return v___x_657_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__3(void){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_659_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__2));
v___x_660_ = l_Lean_stringToMessageData(v___x_659_);
return v___x_660_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__5(void){
_start:
{
lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_662_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__4));
v___x_663_ = l_Lean_stringToMessageData(v___x_662_);
return v___x_663_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__7(void){
_start:
{
lean_object* v___x_665_; lean_object* v___x_666_; 
v___x_665_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__6));
v___x_666_ = l_Lean_stringToMessageData(v___x_665_);
return v___x_666_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9(void){
_start:
{
lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_668_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__8));
v___x_669_ = l_Lean_stringToMessageData(v___x_668_);
return v___x_669_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__11(void){
_start:
{
lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_671_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__10));
v___x_672_ = l_Lean_stringToMessageData(v___x_671_);
return v___x_672_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13(void){
_start:
{
lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_674_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__12));
v___x_675_ = l_Lean_stringToMessageData(v___x_674_);
return v___x_675_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__15(void){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__14));
v___x_678_ = l_Lean_stringToMessageData(v___x_677_);
return v___x_678_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__17(void){
_start:
{
lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_680_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__16));
v___x_681_ = l_Lean_stringToMessageData(v___x_680_);
return v___x_681_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__19(void){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_683_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__18));
v___x_684_ = l_Lean_stringToMessageData(v___x_683_);
return v___x_684_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__21(void){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_686_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__20));
v___x_687_ = l_Lean_stringToMessageData(v___x_686_);
return v___x_687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2(uint8_t v_pu_688_, lean_object* v_origDecl_689_, uint8_t v_isMeta_690_, uint8_t v_isPublic_691_, lean_object* v_init_692_, lean_object* v_x_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_){
_start:
{
if (!lean_is_scalar(v_x_693_))
{
lean_object* v_k_700_; lean_object* v_l_701_; lean_object* v_r_702_; lean_object* v___x_703_; lean_object* v___y_705_; lean_object* v___y_706_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v___y_709_; uint8_t v___y_730_; lean_object* v___y_731_; lean_object* v___y_732_; lean_object* v___y_733_; lean_object* v___y_734_; lean_object* v___y_735_; lean_object* v___x_743_; lean_object* v___y_744_; uint8_t v___y_745_; 
v_k_700_ = lean_ctor_get(v_x_693_, 1);
lean_inc(v_k_700_);
v_l_701_ = lean_ctor_get(v_x_693_, 3);
lean_inc(v_l_701_);
v_r_702_ = lean_ctor_get(v_x_693_, 4);
lean_inc(v_r_702_);
lean_dec_ref_known(v_x_693_, 5);
v___x_703_ = lean_box(0);
v___x_743_ = lean_box(0);
lean_inc_ref(v_origDecl_689_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2(v_pu_688_, v_origDecl_689_, v_isMeta_690_, v_isPublic_691_, v_init_692_, v_l_701_, v___y_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
if (v___y_745_ == 0)
{
lean_object* v_snd_746_; lean_object* v___x_748_; uint8_t v_isShared_749_; uint8_t v_isSharedCheck_925_; 
v_snd_746_ = lean_ctor_get(v___y_744_, 1);
v_isSharedCheck_925_ = !lean_is_exclusive(v___y_744_);
if (v_isSharedCheck_925_ == 0)
{
lean_object* v_unused_926_; 
v_unused_926_ = lean_ctor_get(v___y_744_, 0);
lean_dec(v_unused_926_);
v___x_748_ = v___y_744_;
v_isShared_749_ = v_isSharedCheck_925_;
goto v_resetjp_747_;
}
else
{
lean_inc(v_snd_746_);
lean_dec(v___y_744_);
v___x_748_ = lean_box(0);
v_isShared_749_ = v_isSharedCheck_925_;
goto v_resetjp_747_;
}
v_resetjp_747_:
{
uint8_t v___x_750_; uint8_t v___y_752_; lean_object* v___y_753_; lean_object* v___y_754_; lean_object* v___y_755_; lean_object* v___y_756_; 
v___x_750_ = l_Lean_NameSet_contains(v_snd_746_, v_k_700_);
if (v___x_750_ == 0)
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v_env_775_; lean_object* v___y_777_; uint8_t v___y_778_; lean_object* v___y_779_; lean_object* v___y_780_; lean_object* v___y_781_; lean_object* v___y_782_; lean_object* v___y_783_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; uint8_t v___y_815_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_861_; 
lean_inc(v_k_700_);
v___x_773_ = l_Lean_NameSet_insert(v_snd_746_, v_k_700_);
v___x_774_ = lean_st_ref_get(v___y_698_);
v_env_775_ = lean_ctor_get(v___x_774_, 0);
lean_inc_ref(v_env_775_);
lean_dec(v___x_774_);
if (v_isMeta_690_ == 0)
{
v___y_857_ = v___x_773_;
v___y_858_ = v___y_695_;
v___y_859_ = v___y_696_;
v___y_860_ = v___y_697_;
v___y_861_ = v___y_698_;
goto v___jp_856_;
}
else
{
if (v_isPublic_691_ == 0)
{
v___y_857_ = v___x_773_;
v___y_858_ = v___y_695_;
v___y_859_ = v___y_696_;
v___y_860_ = v___y_697_;
v___y_861_ = v___y_698_;
goto v___jp_856_;
}
else
{
lean_object* v___x_866_; 
v___x_866_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_775_, v_k_700_);
if (lean_obj_tag(v___x_866_) == 1)
{
lean_object* v_val_867_; uint8_t v___x_868_; 
v_val_867_ = lean_ctor_get(v___x_866_, 0);
lean_inc(v_val_867_);
lean_inc(v_k_700_);
v___x_868_ = l_Lean_isMarkedMeta(v_env_775_, v_k_700_, v___x_866_);
lean_dec_ref_known(v___x_866_, 1);
if (v___x_868_ == 0)
{
lean_object* v___x_869_; lean_object* v_modules_870_; lean_object* v_moduleNames_871_; lean_object* v___x_872_; uint8_t v___x_873_; 
v___x_869_ = l_Lean_Environment_header(v_env_775_);
v_modules_870_ = lean_ctor_get(v___x_869_, 3);
lean_inc_ref(v_modules_870_);
v_moduleNames_871_ = lean_ctor_get(v___x_869_, 4);
lean_inc_ref(v_moduleNames_871_);
lean_dec_ref(v___x_869_);
v___x_872_ = lean_array_get_size(v_modules_870_);
v___x_873_ = lean_nat_dec_lt(v_val_867_, v___x_872_);
if (v___x_873_ == 0)
{
lean_dec_ref(v_moduleNames_871_);
lean_dec_ref(v_modules_870_);
lean_dec(v_val_867_);
v___y_857_ = v___x_773_;
v___y_858_ = v___y_695_;
v___y_859_ = v___y_696_;
v___y_860_ = v___y_697_;
v___y_861_ = v___y_698_;
goto v___jp_856_;
}
else
{
lean_object* v___x_874_; lean_object* v_toImport_875_; uint8_t v_isExported_876_; 
v___x_874_ = lean_array_fget(v_modules_870_, v_val_867_);
lean_dec_ref(v_modules_870_);
v_toImport_875_ = lean_ctor_get(v___x_874_, 0);
lean_inc_ref(v_toImport_875_);
lean_dec(v___x_874_);
v_isExported_876_ = lean_ctor_get_uint8(v_toImport_875_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_875_);
if (v_isExported_876_ == 0)
{
lean_object* v_toSignature_877_; lean_object* v_name_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___y_893_; uint8_t v___y_894_; uint8_t v_tag_895_; 
lean_dec_ref(v_env_775_);
lean_dec(v___x_773_);
lean_del_object(v___x_748_);
lean_dec(v_r_702_);
v_toSignature_877_ = lean_ctor_get(v_origDecl_689_, 0);
lean_inc_ref(v_toSignature_877_);
lean_dec_ref(v_origDecl_689_);
v_name_878_ = lean_ctor_get(v_toSignature_877_, 0);
lean_inc(v_name_878_);
lean_dec_ref(v_toSignature_877_);
v___x_879_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__19, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__19_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__19);
v___x_880_ = l_Lean_MessageData_ofConstName(v_name_878_, v___x_868_);
v___x_881_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_881_, 0, v___x_879_);
lean_ctor_set(v___x_881_, 1, v___x_880_);
v___x_882_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13);
v___x_883_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_883_, 0, v___x_881_);
lean_ctor_set(v___x_883_, 1, v___x_882_);
v___x_884_ = l_Lean_MessageData_ofConstName(v_k_700_, v___x_868_);
v___x_885_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_885_, 0, v___x_883_);
lean_ctor_set(v___x_885_, 1, v___x_884_);
v___x_886_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__15, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__15_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__15);
v___x_887_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_887_, 0, v___x_885_);
lean_ctor_set(v___x_887_, 1, v___x_886_);
v___x_888_ = lean_array_get(v___x_743_, v_moduleNames_871_, v_val_867_);
lean_dec(v_val_867_);
lean_dec_ref(v_moduleNames_871_);
v___x_889_ = l_Lean_MessageData_ofName(v___x_888_);
v___x_890_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_887_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
v___x_891_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9);
v___x_892_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_892_, 0, v___x_890_);
lean_ctor_set(v___x_892_, 1, v___x_891_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(v___x_892_, v___y_695_, v___y_696_, v___y_697_, v___y_698_);
v___y_893_ = _res.v0;
v___y_894_ = _res.v1;
}
v_tag_895_ = 1;
struct lean_results_1 _res = {v___y_893_, v_tag_895_};
return _res;
}
else
{
lean_dec_ref(v_moduleNames_871_);
lean_dec(v_val_867_);
v___y_857_ = v___x_773_;
v___y_858_ = v___y_695_;
v___y_859_ = v___y_696_;
v___y_860_ = v___y_697_;
v___y_861_ = v___y_698_;
goto v___jp_856_;
}
}
}
else
{
lean_object* v___x_896_; lean_object* v_modules_897_; lean_object* v_moduleNames_898_; lean_object* v___x_899_; uint8_t v___x_900_; 
v___x_896_ = l_Lean_Environment_header(v_env_775_);
v_modules_897_ = lean_ctor_get(v___x_896_, 3);
lean_inc_ref(v_modules_897_);
v_moduleNames_898_ = lean_ctor_get(v___x_896_, 4);
lean_inc_ref(v_moduleNames_898_);
lean_dec_ref(v___x_896_);
v___x_899_ = lean_array_get_size(v_modules_897_);
v___x_900_ = lean_nat_dec_lt(v_val_867_, v___x_899_);
if (v___x_900_ == 0)
{
lean_dec_ref(v_moduleNames_898_);
lean_dec_ref(v_modules_897_);
lean_dec(v_val_867_);
v___y_857_ = v___x_773_;
v___y_858_ = v___y_695_;
v___y_859_ = v___y_696_;
v___y_860_ = v___y_697_;
v___y_861_ = v___y_698_;
goto v___jp_856_;
}
else
{
lean_object* v___x_901_; lean_object* v_toImport_902_; uint8_t v_isExported_903_; 
v___x_901_ = lean_array_fget(v_modules_897_, v_val_867_);
lean_dec_ref(v_modules_897_);
v_toImport_902_ = lean_ctor_get(v___x_901_, 0);
lean_inc_ref(v_toImport_902_);
lean_dec(v___x_901_);
v_isExported_903_ = lean_ctor_get_uint8(v_toImport_902_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_902_);
if (v_isExported_903_ == 0)
{
lean_object* v_toSignature_904_; lean_object* v_name_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___y_920_; uint8_t v___y_921_; uint8_t v_tag_922_; 
lean_dec_ref(v_env_775_);
lean_dec(v___x_773_);
lean_del_object(v___x_748_);
lean_dec(v_r_702_);
v_toSignature_904_ = lean_ctor_get(v_origDecl_689_, 0);
lean_inc_ref(v_toSignature_904_);
lean_dec_ref(v_origDecl_689_);
v_name_905_ = lean_ctor_get(v_toSignature_904_, 0);
lean_inc(v_name_905_);
lean_dec_ref(v_toSignature_904_);
v___x_906_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__19, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__19_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__19);
v___x_907_ = l_Lean_MessageData_ofConstName(v_name_905_, v___x_750_);
v___x_908_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_906_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
v___x_909_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13);
v___x_910_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_908_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
v___x_911_ = l_Lean_MessageData_ofConstName(v_k_700_, v___x_750_);
v___x_912_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_912_, 0, v___x_910_);
lean_ctor_set(v___x_912_, 1, v___x_911_);
v___x_913_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__21, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__21_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__21);
v___x_914_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_912_);
lean_ctor_set(v___x_914_, 1, v___x_913_);
v___x_915_ = lean_array_get(v___x_743_, v_moduleNames_898_, v_val_867_);
lean_dec(v_val_867_);
lean_dec_ref(v_moduleNames_898_);
v___x_916_ = l_Lean_MessageData_ofName(v___x_915_);
v___x_917_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_914_);
lean_ctor_set(v___x_917_, 1, v___x_916_);
v___x_918_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9);
v___x_919_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_919_, 0, v___x_917_);
lean_ctor_set(v___x_919_, 1, v___x_918_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(v___x_919_, v___y_695_, v___y_696_, v___y_697_, v___y_698_);
v___y_920_ = _res.v0;
v___y_921_ = _res.v1;
}
v_tag_922_ = 1;
struct lean_results_1 _res = {v___y_920_, v_tag_922_};
return _res;
}
else
{
lean_dec_ref(v_moduleNames_898_);
lean_dec(v_val_867_);
v___y_857_ = v___x_773_;
v___y_858_ = v___y_695_;
v___y_859_ = v___y_696_;
v___y_860_ = v___y_697_;
v___y_861_ = v___y_698_;
goto v___jp_856_;
}
}
}
}
else
{
lean_dec(v___x_866_);
v___y_857_ = v___x_773_;
v___y_858_ = v___y_695_;
v___y_859_ = v___y_696_;
v___y_860_ = v___y_697_;
v___y_861_ = v___y_698_;
goto v___jp_856_;
}
}
}
v___jp_776_:
{
uint8_t v___x_784_; uint8_t v___x_785_; 
v___x_784_ = 1;
v___x_785_ = l_Lean_instBEqIRPhases_beq(v___y_778_, v___x_784_);
if (v___x_785_ == 0)
{
lean_dec(v___y_777_);
lean_dec_ref(v_env_775_);
lean_del_object(v___x_748_);
v___y_730_ = v___y_778_;
v___y_731_ = v___y_779_;
v___y_732_ = v___y_780_;
v___y_733_ = v___y_781_;
v___y_734_ = v___y_782_;
v___y_735_ = v___y_783_;
goto v___jp_729_;
}
else
{
if (v_isMeta_690_ == 0)
{
lean_dec(v___y_779_);
lean_dec(v_r_702_);
if (lean_obj_tag(v___y_777_) == 1)
{
lean_object* v_val_786_; uint8_t v___x_787_; 
v_val_786_ = lean_ctor_get(v___y_777_, 0);
lean_inc(v_val_786_);
lean_inc(v_k_700_);
v___x_787_ = l_Lean_isMarkedMeta(v_env_775_, v_k_700_, v___y_777_);
lean_dec_ref_known(v___y_777_, 1);
if (v___x_787_ == 0)
{
lean_object* v_toSignature_788_; lean_object* v_name_789_; lean_object* v___x_790_; lean_object* v_moduleNames_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___y_806_; uint8_t v___y_807_; uint8_t v_tag_808_; 
lean_del_object(v___x_748_);
v_toSignature_788_ = lean_ctor_get(v_origDecl_689_, 0);
lean_inc_ref(v_toSignature_788_);
lean_dec_ref(v_origDecl_689_);
v_name_789_ = lean_ctor_get(v_toSignature_788_, 0);
lean_inc(v_name_789_);
lean_dec_ref(v_toSignature_788_);
v___x_790_ = l_Lean_Environment_header(v_env_775_);
lean_dec_ref(v_env_775_);
v_moduleNames_791_ = lean_ctor_get(v___x_790_, 4);
lean_inc_ref(v_moduleNames_791_);
lean_dec_ref(v___x_790_);
v___x_792_ = l_Lean_MessageData_ofConstName(v_name_789_, v___x_750_);
v___x_793_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__1, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__1);
v___x_794_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_794_, 0, v___x_793_);
lean_ctor_set(v___x_794_, 1, v___x_792_);
v___x_795_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__3);
v___x_796_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_796_, 0, v___x_794_);
lean_ctor_set(v___x_796_, 1, v___x_795_);
v___x_797_ = l_Lean_MessageData_ofConstName(v_k_700_, v___x_750_);
v___x_798_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_798_, 0, v___x_796_);
lean_ctor_set(v___x_798_, 1, v___x_797_);
v___x_799_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__7, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__7);
v___x_800_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_800_, 0, v___x_798_);
lean_ctor_set(v___x_800_, 1, v___x_799_);
v___x_801_ = lean_array_get(v___x_743_, v_moduleNames_791_, v_val_786_);
lean_dec(v_val_786_);
lean_dec_ref(v_moduleNames_791_);
v___x_802_ = l_Lean_MessageData_ofName(v___x_801_);
v___x_803_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_803_, 0, v___x_800_);
lean_ctor_set(v___x_803_, 1, v___x_802_);
v___x_804_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9);
v___x_805_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_805_, 0, v___x_803_);
lean_ctor_set(v___x_805_, 1, v___x_804_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(v___x_805_, v___y_780_, v___y_781_, v___y_782_, v___y_783_);
v___y_806_ = _res.v0;
v___y_807_ = _res.v1;
}
v_tag_808_ = 1;
struct lean_results_1 _res = {v___y_806_, v_tag_808_};
return _res;
}
else
{
lean_dec(v_val_786_);
lean_dec_ref(v_env_775_);
v___y_752_ = v___y_778_;
v___y_753_ = v___y_780_;
v___y_754_ = v___y_781_;
v___y_755_ = v___y_782_;
v___y_756_ = v___y_783_;
goto v___jp_751_;
}
}
else
{
lean_dec(v___y_777_);
lean_dec_ref(v_env_775_);
v___y_752_ = v___y_778_;
v___y_753_ = v___y_780_;
v___y_754_ = v___y_781_;
v___y_755_ = v___y_782_;
v___y_756_ = v___y_783_;
goto v___jp_751_;
}
}
else
{
lean_dec(v___y_777_);
lean_dec_ref(v_env_775_);
lean_del_object(v___x_748_);
v___y_730_ = v___y_778_;
v___y_731_ = v___y_779_;
v___y_732_ = v___y_780_;
v___y_733_ = v___y_781_;
v___y_734_ = v___y_782_;
v___y_735_ = v___y_783_;
goto v___jp_729_;
}
}
}
v___jp_809_:
{
lean_object* v___x_816_; uint8_t v___x_817_; 
v___x_816_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_775_, v_k_700_);
lean_inc(v_k_700_);
v___x_817_ = l_Lean_getIRPhases(v_env_775_, v_k_700_, v___x_816_);
if (v___y_815_ == 0)
{
uint8_t v___x_818_; uint8_t v___x_819_; 
v___x_818_ = 0;
v___x_819_ = l_Lean_instBEqIRPhases_beq(v___x_817_, v___x_818_);
if (v___x_819_ == 0)
{
v___y_777_ = v___x_816_;
v___y_778_ = v___x_817_;
v___y_779_ = v___y_810_;
v___y_780_ = v___y_812_;
v___y_781_ = v___y_814_;
v___y_782_ = v___y_811_;
v___y_783_ = v___y_813_;
goto v___jp_776_;
}
else
{
if (v_isMeta_690_ == 0)
{
v___y_777_ = v___x_816_;
v___y_778_ = v___x_817_;
v___y_779_ = v___y_810_;
v___y_780_ = v___y_812_;
v___y_781_ = v___y_814_;
v___y_782_ = v___y_811_;
v___y_783_ = v___y_813_;
goto v___jp_776_;
}
else
{
lean_dec(v___y_810_);
lean_del_object(v___x_748_);
lean_dec(v_r_702_);
if (lean_obj_tag(v___x_816_) == 1)
{
lean_object* v_toSignature_820_; lean_object* v_val_821_; lean_object* v_name_822_; lean_object* v___x_823_; lean_object* v_moduleNames_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___y_839_; uint8_t v___y_840_; uint8_t v_tag_841_; 
v_toSignature_820_ = lean_ctor_get(v_origDecl_689_, 0);
lean_inc_ref(v_toSignature_820_);
lean_dec_ref(v_origDecl_689_);
v_val_821_ = lean_ctor_get(v___x_816_, 0);
lean_inc(v_val_821_);
lean_dec_ref_known(v___x_816_, 1);
v_name_822_ = lean_ctor_get(v_toSignature_820_, 0);
lean_inc(v_name_822_);
lean_dec_ref(v_toSignature_820_);
v___x_823_ = l_Lean_Environment_header(v_env_775_);
lean_dec_ref(v_env_775_);
v_moduleNames_824_ = lean_ctor_get(v___x_823_, 4);
lean_inc_ref(v_moduleNames_824_);
lean_dec_ref(v___x_823_);
v___x_825_ = l_Lean_MessageData_ofConstName(v_name_822_, v___x_750_);
v___x_826_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__11, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__11_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__11);
v___x_827_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_827_, 0, v___x_826_);
lean_ctor_set(v___x_827_, 1, v___x_825_);
v___x_828_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13);
v___x_829_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_829_, 0, v___x_827_);
lean_ctor_set(v___x_829_, 1, v___x_828_);
v___x_830_ = l_Lean_MessageData_ofConstName(v_k_700_, v___x_750_);
v___x_831_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_831_, 0, v___x_829_);
lean_ctor_set(v___x_831_, 1, v___x_830_);
v___x_832_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__15, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__15_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__15);
v___x_833_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_833_, 0, v___x_831_);
lean_ctor_set(v___x_833_, 1, v___x_832_);
v___x_834_ = lean_array_get(v___x_743_, v_moduleNames_824_, v_val_821_);
lean_dec(v_val_821_);
lean_dec_ref(v_moduleNames_824_);
v___x_835_ = l_Lean_MessageData_ofName(v___x_834_);
v___x_836_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_836_, 0, v___x_833_);
lean_ctor_set(v___x_836_, 1, v___x_835_);
v___x_837_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__9);
v___x_838_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_836_);
lean_ctor_set(v___x_838_, 1, v___x_837_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(v___x_838_, v___y_812_, v___y_814_, v___y_811_, v___y_813_);
v___y_839_ = _res.v0;
v___y_840_ = _res.v1;
}
v_tag_841_ = 1;
struct lean_results_1 _res = {v___y_839_, v_tag_841_};
return _res;
}
else
{
lean_object* v_toSignature_842_; lean_object* v_name_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___y_853_; uint8_t v___y_854_; uint8_t v_tag_855_; 
lean_dec(v___x_816_);
lean_dec_ref(v_env_775_);
v_toSignature_842_ = lean_ctor_get(v_origDecl_689_, 0);
lean_inc_ref(v_toSignature_842_);
lean_dec_ref(v_origDecl_689_);
v_name_843_ = lean_ctor_get(v_toSignature_842_, 0);
lean_inc(v_name_843_);
lean_dec_ref(v_toSignature_842_);
v___x_844_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__11, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__11_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__11);
v___x_845_ = l_Lean_MessageData_ofConstName(v_name_843_, v___x_750_);
v___x_846_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_844_);
lean_ctor_set(v___x_846_, 1, v___x_845_);
v___x_847_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__13);
v___x_848_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_846_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
v___x_849_ = l_Lean_MessageData_ofConstName(v_k_700_, v___x_750_);
v___x_850_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_848_);
lean_ctor_set(v___x_850_, 1, v___x_849_);
v___x_851_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__17, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__17_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__17);
v___x_852_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_852_, 0, v___x_850_);
lean_ctor_set(v___x_852_, 1, v___x_851_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(v___x_852_, v___y_812_, v___y_814_, v___y_811_, v___y_813_);
v___y_853_ = _res.v0;
v___y_854_ = _res.v1;
}
v_tag_855_ = 1;
struct lean_results_1 _res = {v___y_853_, v_tag_855_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_816_);
lean_dec_ref(v_env_775_);
lean_del_object(v___x_748_);
v___y_730_ = v___x_817_;
v___y_731_ = v___y_810_;
v___y_732_ = v___y_812_;
v___y_733_ = v___y_814_;
v___y_734_ = v___y_811_;
v___y_735_ = v___y_813_;
goto v___jp_729_;
}
}
v___jp_856_:
{
lean_object* v___x_862_; lean_object* v___x_863_; uint8_t v___x_864_; 
v___x_862_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_860_);
v___x_863_ = l_Lean_Compiler_compiler_relaxedMetaCheck;
v___x_864_ = l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__1(v___x_862_, v___x_863_);
lean_dec_ref(v___x_862_);
if (v___x_864_ == 0)
{
v___y_810_ = v___y_857_;
v___y_811_ = v___y_860_;
v___y_812_ = v___y_858_;
v___y_813_ = v___y_861_;
v___y_814_ = v___y_859_;
v___y_815_ = v___x_750_;
goto v___jp_809_;
}
else
{
uint8_t v___x_865_; 
v___x_865_ = l_Lean_Environment_isImportedConst(v_env_775_, v_k_700_);
if (v___x_865_ == 0)
{
v___y_810_ = v___y_857_;
v___y_811_ = v___y_860_;
v___y_812_ = v___y_858_;
v___y_813_ = v___y_861_;
v___y_814_ = v___y_859_;
v___y_815_ = v___x_864_;
goto v___jp_809_;
}
else
{
v___y_810_ = v___y_857_;
v___y_811_ = v___y_860_;
v___y_812_ = v___y_858_;
v___y_813_ = v___y_861_;
v___y_814_ = v___y_859_;
v___y_815_ = v___x_750_;
goto v___jp_809_;
}
}
}
}
else
{
lean_del_object(v___x_748_);
lean_dec(v_k_700_);
v_init_692_ = v___x_703_;
v_x_693_ = v_r_702_;
v___y_694_ = v_snd_746_;
goto _start;
}
v___jp_751_:
{
lean_object* v_toSignature_757_; lean_object* v_name_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_762_; 
v_toSignature_757_ = lean_ctor_get(v_origDecl_689_, 0);
lean_inc_ref(v_toSignature_757_);
lean_dec_ref(v_origDecl_689_);
v_name_758_ = lean_ctor_get(v_toSignature_757_, 0);
lean_inc(v_name_758_);
lean_dec_ref(v_toSignature_757_);
v___x_759_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__1, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__1);
v___x_760_ = l_Lean_MessageData_ofConstName(v_name_758_, v___x_750_);
if (v_isShared_749_ == 0)
{
lean_ctor_set_tag(v___x_748_, 8);
lean_ctor_set(v___x_748_, 1, v___x_760_);
lean_ctor_set(v___x_748_, 0, v___x_759_);
v___x_762_ = v___x_748_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v___x_759_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v___x_760_);
v___x_762_ = v_reuseFailAlloc_772_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___y_769_; uint8_t v___y_770_; uint8_t v_tag_771_; 
v___x_763_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__3, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__3);
v___x_764_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_762_);
lean_ctor_set(v___x_764_, 1, v___x_763_);
v___x_765_ = l_Lean_MessageData_ofConstName(v_k_700_, v___x_750_);
v___x_766_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_766_, 0, v___x_764_);
lean_ctor_set(v___x_766_, 1, v___x_765_);
v___x_767_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__5, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__5_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___closed__5);
v___x_768_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_768_, 0, v___x_766_);
lean_ctor_set(v___x_768_, 1, v___x_767_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(v___x_768_, v___y_753_, v___y_754_, v___y_755_, v___y_756_);
v___y_769_ = _res.v0;
v___y_770_ = _res.v1;
}
v_tag_771_ = 1;
struct lean_results_1 _res = {v___y_769_, v_tag_771_};
return _res;
}
}
}
}
else
{
lean_dec(v_r_702_);
lean_dec(v_k_700_);
lean_dec_ref(v_origDecl_689_);
struct lean_results_1 _res = {v___y_744_, v___y_745_};
return _res;
}
v___jp_704_:
{
lean_object* v___y_710_; uint8_t v___y_711_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v___y_706_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
if (v___y_711_ == 0)
{
uint8_t v___x_712_; lean_object* v___y_713_; uint8_t v___y_714_; 
v___x_712_ = lean_unbox(v___y_710_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getLocalDeclAt_x3f___redArg(v_k_700_, v___x_712_, v___y_709_);
v___y_713_ = _res.v0;
v___y_714_ = _res.v1;
}
lean_dec(v_k_700_);
if (v___y_714_ == 0)
{
if (lean_obj_tag(v___y_713_) == 1)
{
lean_object* v_val_715_; uint8_t v___x_716_; uint8_t v___x_717_; lean_object* v___x_718_; lean_object* v___y_719_; uint8_t v___y_720_; 
v_val_715_ = lean_ctor_get(v___y_713_, 0);
lean_inc(v_val_715_);
lean_dec_ref_known(v___y_713_, 1);
v___x_716_ = lean_unbox(v___y_710_);
lean_dec(v___y_710_);
v___x_717_ = l_Lean_Compiler_LCNF_Phase_toPurity(v___x_716_);
v___x_718_ = l_Lean_Compiler_LCNF_Decl_castPurity_x21(v___x_717_, v_val_715_, v_pu_688_);
lean_dec(v_val_715_);
lean_inc_ref(v_origDecl_689_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go(v_pu_688_, v_origDecl_689_, v_isMeta_690_, v_isPublic_691_, v___x_718_, v___y_707_, v___y_706_, v___y_708_, v___y_705_, v___y_709_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
if (v___y_720_ == 0)
{
lean_object* v_snd_721_; 
v_snd_721_ = lean_ctor_get(v___y_719_, 1);
lean_inc(v_snd_721_);
lean_dec(v___y_719_);
v_init_692_ = v___x_703_;
v_x_693_ = v_r_702_;
v___y_694_ = v_snd_721_;
goto _start;
}
else
{
uint8_t v_tag_724_; 
lean_dec(v_r_702_);
lean_dec_ref(v_origDecl_689_);
v_tag_724_ = 1;
struct lean_results_1 _res = {v___y_719_, v_tag_724_};
return _res;
}
}
else
{
lean_dec(v___y_713_);
lean_dec(v___y_710_);
v_init_692_ = v___x_703_;
v_x_693_ = v_r_702_;
v___y_694_ = v___y_707_;
goto _start;
}
}
else
{
uint8_t v_tag_727_; 
lean_dec(v___y_710_);
lean_dec(v___y_707_);
lean_dec(v_r_702_);
lean_dec_ref(v_origDecl_689_);
v_tag_727_ = 1;
struct lean_results_1 _res = {v___y_713_, v_tag_727_};
return _res;
}
}
else
{
uint8_t v_tag_728_; 
lean_dec(v___y_707_);
lean_dec(v_r_702_);
lean_dec(v_k_700_);
lean_dec_ref(v_origDecl_689_);
v_tag_728_ = 1;
struct lean_results_1 _res = {v___y_710_, v_tag_728_};
return _res;
}
}
v___jp_729_:
{
uint8_t v___x_736_; uint8_t v___x_737_; 
v___x_736_ = 2;
v___x_737_ = l_Lean_instBEqIRPhases_beq(v___y_730_, v___x_736_);
if (v___x_737_ == 0)
{
if (v_isPublic_691_ == 0)
{
lean_dec(v_k_700_);
v_init_692_ = v___x_703_;
v_x_693_ = v_r_702_;
v___y_694_ = v___y_731_;
goto _start;
}
else
{
uint8_t v___x_740_; 
v___x_740_ = l_Lean_isPrivateName(v_k_700_);
if (v___x_740_ == 0)
{
lean_dec(v_k_700_);
v_init_692_ = v___x_703_;
v_x_693_ = v_r_702_;
v___y_694_ = v___y_731_;
goto _start;
}
else
{
v___y_705_ = v___y_734_;
v___y_706_ = v___y_732_;
v___y_707_ = v___y_731_;
v___y_708_ = v___y_733_;
v___y_709_ = v___y_735_;
goto v___jp_704_;
}
}
}
else
{
v___y_705_ = v___y_734_;
v___y_706_ = v___y_732_;
v___y_707_ = v___y_731_;
v___y_708_ = v___y_733_;
v___y_709_ = v___y_735_;
goto v___jp_704_;
}
}
}
else
{
lean_object* v___x_927_; lean_object* v___x_928_; uint8_t v_tag_929_; 
lean_dec_ref(v_origDecl_689_);
v___x_927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_927_, 0, v_init_692_);
v___x_928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_927_);
lean_ctor_set(v___x_928_, 1, v___y_694_);
v_tag_929_ = 0;
struct lean_results_1 _res = {v___x_928_, v_tag_929_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go___lam__0(uint8_t v_pu_930_, lean_object* v_origDecl_931_, uint8_t v_isMeta_932_, uint8_t v_isPublic_933_, lean_object* v_code_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_){
_start:
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___y_944_; uint8_t v___y_945_; 
v___x_941_ = l_Lean_NameSet_empty;
v___x_942_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(v_pu_930_, v_code_934_, v___x_941_);
v___x_943_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2(v_pu_930_, v_origDecl_931_, v_isMeta_932_, v_isPublic_933_, v___x_943_, v___x_942_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_);
v___y_944_ = _res.v0;
v___y_945_ = _res.v1;
}
if (v___y_945_ == 0)
{
lean_object* v_snd_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_954_; 
v_snd_946_ = lean_ctor_get(v___y_944_, 1);
v_isSharedCheck_954_ = !lean_is_exclusive(v___y_944_);
if (v_isSharedCheck_954_ == 0)
{
lean_object* v_unused_955_; 
v_unused_955_ = lean_ctor_get(v___y_944_, 0);
lean_dec(v_unused_955_);
v___x_948_ = v___y_944_;
v_isShared_949_ = v_isSharedCheck_954_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_snd_946_);
lean_dec(v___y_944_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_954_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v___x_951_; 
if (v_isShared_949_ == 0)
{
lean_ctor_set(v___x_948_, 0, v___x_943_);
v___x_951_ = v___x_948_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v___x_943_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v_snd_946_);
v___x_951_ = v_reuseFailAlloc_953_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
uint8_t v_tag_952_; 
v_tag_952_ = 0;
struct lean_results_1 _res = {v___x_951_, v_tag_952_};
return _res;
}
}
}
else
{
uint8_t v_tag_956_; 
v_tag_956_ = 1;
struct lean_results_1 _res = {v___y_944_, v_tag_956_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go___lam__0___boxed(lean_object* v_pu_957_, lean_object* v_origDecl_958_, lean_object* v_isMeta_959_, lean_object* v_isPublic_960_, lean_object* v_code_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
uint8_t v_pu_boxed_968_; uint8_t v_isMeta_boxed_969_; uint8_t v_isPublic_boxed_970_; lean_object* v_res_971_; 
v_pu_boxed_968_ = lean_unbox(v_pu_957_);
v_isMeta_boxed_969_ = lean_unbox(v_isMeta_959_);
v_isPublic_boxed_970_ = lean_unbox(v_isPublic_960_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go___lam__0(v_pu_boxed_968_, v_origDecl_958_, v_isMeta_boxed_969_, v_isPublic_boxed_970_, v_code_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_);
v_res_971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_971_, 0, _res.v0);
}
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
return v_res_971_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go(uint8_t v_pu_972_, lean_object* v_origDecl_973_, uint8_t v_isMeta_974_, uint8_t v_isPublic_975_, lean_object* v_decl_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_){
_start:
{
lean_object* v_value_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___f_987_; 
v_value_983_ = lean_ctor_get(v_decl_976_, 1);
lean_inc_ref(v_value_983_);
lean_dec_ref(v_decl_976_);
v___x_984_ = lean_box(v_pu_972_);
v___x_985_ = lean_box(v_isMeta_974_);
v___x_986_ = lean_box(v_isPublic_975_);
v___f_987_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go___lam__0___boxed), 11, 4);
lean_closure_set(v___f_987_, 0, v___x_984_);
lean_closure_set(v___f_987_, 1, v_origDecl_973_);
lean_closure_set(v___f_987_, 2, v___x_985_);
lean_closure_set(v___f_987_, 3, v___x_986_);
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3___redArg(v___f_987_, v_value_983_, v_a_977_, v_a_978_, v_a_979_, v_a_980_, v_a_981_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go___boxed(lean_object* v_pu_990_, lean_object* v_origDecl_991_, lean_object* v_isMeta_992_, lean_object* v_isPublic_993_, lean_object* v_decl_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_){
_start:
{
uint8_t v_pu_boxed_1001_; uint8_t v_isMeta_boxed_1002_; uint8_t v_isPublic_boxed_1003_; lean_object* v_res_1004_; 
v_pu_boxed_1001_ = lean_unbox(v_pu_990_);
v_isMeta_boxed_1002_ = lean_unbox(v_isMeta_992_);
v_isPublic_boxed_1003_ = lean_unbox(v_isPublic_993_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go(v_pu_boxed_1001_, v_origDecl_991_, v_isMeta_boxed_1002_, v_isPublic_boxed_1003_, v_decl_994_, v_a_995_, v_a_996_, v_a_997_, v_a_998_, v_a_999_);
v_res_1004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1004_, 0, _res.v0);
}
lean_dec(v_a_999_);
lean_dec_ref(v_a_998_);
lean_dec(v_a_997_);
lean_dec_ref(v_a_996_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2___boxed(lean_object* v_pu_1005_, lean_object* v_origDecl_1006_, lean_object* v_isMeta_1007_, lean_object* v_isPublic_1008_, lean_object* v_init_1009_, lean_object* v_x_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
uint8_t v_pu_boxed_1017_; uint8_t v_isMeta_boxed_1018_; uint8_t v_isPublic_boxed_1019_; lean_object* v_res_1020_; 
v_pu_boxed_1017_ = lean_unbox(v_pu_1005_);
v_isMeta_boxed_1018_ = lean_unbox(v_isMeta_1007_);
v_isPublic_boxed_1019_ = lean_unbox(v_isPublic_1008_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__2(v_pu_boxed_1017_, v_origDecl_1006_, v_isMeta_boxed_1018_, v_isPublic_boxed_1019_, v_init_1009_, v_x_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_);
v_res_1020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1020_, 0, _res.v0);
}
lean_dec(v___y_1015_);
lean_dec_ref(v___y_1014_);
lean_dec(v___y_1013_);
lean_dec_ref(v___y_1012_);
return v_res_1020_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0___redArg(lean_object* v_opt_1021_, lean_object* v___y_1022_){
_start:
{
lean_object* v___x_1024_; uint8_t v___x_1025_; uint8_t v_tag_1026_; lean_object* v___x_1027_; 
v___x_1024_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1022_);
v___x_1025_ = l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__1(v___x_1024_, v_opt_1021_);
lean_dec_ref(v___x_1024_);
v_tag_1026_ = 0;
v___x_1027_ = lean_box(v___x_1025_);
struct lean_results_1 _res = {v___x_1027_, v_tag_1026_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0___redArg___boxed(lean_object* v_opt_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
lean_object* v_res_1031_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0___redArg(v_opt_1028_, v___y_1029_);
v_res_1031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1031_, 0, _res.v0);
}
lean_dec_ref(v___y_1029_);
lean_dec_ref(v_opt_1028_);
return v_res_1031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_checkMeta(uint8_t v_pu_1032_, lean_object* v_origDecl_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_){
_start:
{
lean_object* v___x_1039_; lean_object* v_env_1040_; lean_object* v___x_1041_; lean_object* v___y_1042_; uint8_t v___y_1043_; lean_object* v___x_1044_; lean_object* v___y_1045_; uint8_t v___y_1046_; lean_object* v___x_1050_; uint8_t v_isModule_1051_; 
v___x_1039_ = lean_st_ref_get(v_a_1037_);
v_env_1040_ = lean_ctor_get(v___x_1039_, 0);
lean_inc_ref(v_env_1040_);
lean_dec(v___x_1039_);
v___x_1041_ = l_Lean_Compiler_compiler_inLeanIR;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0___redArg(v___x_1041_, v_a_1036_);
v___y_1042_ = _res.v0;
v___y_1043_ = _res.v1;
}
v___x_1044_ = l_Lean_Compiler_compiler_checkMeta;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0___redArg(v___x_1044_, v_a_1036_);
v___y_1045_ = _res.v0;
v___y_1046_ = _res.v1;
}
v___x_1050_ = l_Lean_Environment_header(v_env_1040_);
lean_dec_ref(v_env_1040_);
v_isModule_1051_ = lean_ctor_get_uint8(v___x_1050_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1050_);
if (v_isModule_1051_ == 0)
{
lean_dec(v___y_1045_);
lean_dec(v___y_1042_);
lean_dec_ref(v_origDecl_1033_);
goto v___jp_1047_;
}
else
{
uint8_t v___x_1052_; 
v___x_1052_ = lean_unbox(v___y_1042_);
lean_dec(v___y_1042_);
if (v___x_1052_ == 0)
{
uint8_t v___x_1053_; 
v___x_1053_ = lean_unbox(v___y_1045_);
if (v___x_1053_ == 0)
{
lean_dec(v___y_1045_);
lean_dec_ref(v_origDecl_1033_);
goto v___jp_1047_;
}
else
{
lean_object* v___x_1054_; lean_object* v_toSignature_1055_; lean_object* v_env_1056_; lean_object* v_name_1057_; lean_object* v___x_1058_; uint8_t v___x_1059_; uint8_t v___y_1061_; uint8_t v___x_1070_; uint8_t v___x_1071_; 
v___x_1054_ = lean_st_ref_get(v_a_1037_);
v_toSignature_1055_ = lean_ctor_get(v_origDecl_1033_, 0);
v_env_1056_ = lean_ctor_get(v___x_1054_, 0);
lean_inc_ref(v_env_1056_);
lean_dec(v___x_1054_);
v_name_1057_ = lean_ctor_get(v_toSignature_1055_, 0);
v___x_1058_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1056_, v_name_1057_);
lean_inc(v_name_1057_);
v___x_1059_ = l_Lean_getIRPhases(v_env_1056_, v_name_1057_, v___x_1058_);
lean_dec(v___x_1058_);
lean_dec_ref(v_env_1056_);
v___x_1070_ = 2;
v___x_1071_ = l_Lean_instBEqIRPhases_beq(v___x_1059_, v___x_1070_);
if (v___x_1071_ == 0)
{
uint8_t v___x_1072_; 
v___x_1072_ = l_Lean_isPrivateName(v_name_1057_);
if (v___x_1072_ == 0)
{
uint8_t v___x_1073_; 
v___x_1073_ = lean_unbox(v___y_1045_);
lean_dec(v___y_1045_);
v___y_1061_ = v___x_1073_;
goto v___jp_1060_;
}
else
{
lean_dec(v___y_1045_);
v___y_1061_ = v___x_1071_;
goto v___jp_1060_;
}
}
else
{
lean_object* v___x_1074_; uint8_t v_tag_1075_; 
lean_dec(v___y_1045_);
lean_dec_ref(v_origDecl_1033_);
v___x_1074_ = lean_box(0);
v_tag_1075_ = 0;
struct lean_results_1 _res = {v___x_1074_, v_tag_1075_};
return _res;
}
v___jp_1060_:
{
uint8_t v___x_1062_; uint8_t v___x_1063_; lean_object* v___x_1064_; lean_object* v___y_1065_; uint8_t v___y_1066_; 
v___x_1062_ = 1;
v___x_1063_ = l_Lean_instBEqIRPhases_beq(v___x_1059_, v___x_1062_);
v___x_1064_ = l_Lean_NameSet_empty;
lean_inc_ref(v_origDecl_1033_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go(v_pu_1032_, v_origDecl_1033_, v___x_1063_, v___y_1061_, v_origDecl_1033_, v___x_1064_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_);
v___y_1065_ = _res.v0;
v___y_1066_ = _res.v1;
}
if (v___y_1066_ == 0)
{
lean_object* v_fst_1067_; uint8_t v_tag_1068_; 
v_fst_1067_ = lean_ctor_get(v___y_1065_, 0);
lean_inc(v_fst_1067_);
lean_dec(v___y_1065_);
v_tag_1068_ = 0;
struct lean_results_1 _res = {v_fst_1067_, v_tag_1068_};
return _res;
}
else
{
uint8_t v_tag_1069_; 
v_tag_1069_ = 1;
struct lean_results_1 _res = {v___y_1065_, v_tag_1069_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1045_);
lean_dec_ref(v_origDecl_1033_);
goto v___jp_1047_;
}
}
v___jp_1047_:
{
lean_object* v___x_1048_; uint8_t v_tag_1049_; 
v___x_1048_ = lean_box(0);
v_tag_1049_ = 0;
struct lean_results_1 _res = {v___x_1048_, v_tag_1049_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkMeta___boxed(lean_object* v_pu_1076_, lean_object* v_origDecl_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_){
_start:
{
uint8_t v_pu_boxed_1083_; lean_object* v_res_1084_; 
v_pu_boxed_1083_ = lean_unbox(v_pu_1076_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_checkMeta(v_pu_boxed_1083_, v_origDecl_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
v_res_1084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1084_, 0, _res.v0);
}
lean_dec(v_a_1081_);
lean_dec_ref(v_a_1080_);
lean_dec(v_a_1079_);
lean_dec_ref(v_a_1078_);
return v_res_1084_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0(lean_object* v_opt_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
return l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0___redArg(v_opt_1085_, v___y_1088_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0___boxed(lean_object* v_opt_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
lean_object* v_res_1099_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_Compiler_LCNF_checkMeta_spec__0(v_opt_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
v_res_1099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1099_, 0, _res.v0);
}
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec_ref(v_opt_1093_);
return v_res_1099_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__0(uint8_t v_isExporting_1100_, lean_object* v___x_1101_, lean_object* v_x_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v___x_1109_; lean_object* v_env_1110_; lean_object* v_nextMacroScope_1111_; lean_object* v_ngen_1112_; lean_object* v_auxDeclNGen_1113_; lean_object* v_traceState_1114_; lean_object* v_recordedDeps_1115_; lean_object* v_messages_1116_; lean_object* v_infoState_1117_; lean_object* v_snapshotTasks_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1130_; 
v___x_1109_ = lean_st_ref_take(v___y_1107_);
v_env_1110_ = lean_ctor_get(v___x_1109_, 0);
v_nextMacroScope_1111_ = lean_ctor_get(v___x_1109_, 1);
v_ngen_1112_ = lean_ctor_get(v___x_1109_, 2);
v_auxDeclNGen_1113_ = lean_ctor_get(v___x_1109_, 3);
v_traceState_1114_ = lean_ctor_get(v___x_1109_, 4);
v_recordedDeps_1115_ = lean_ctor_get(v___x_1109_, 6);
v_messages_1116_ = lean_ctor_get(v___x_1109_, 7);
v_infoState_1117_ = lean_ctor_get(v___x_1109_, 8);
v_snapshotTasks_1118_ = lean_ctor_get(v___x_1109_, 9);
v_isSharedCheck_1130_ = !lean_is_exclusive(v___x_1109_);
if (v_isSharedCheck_1130_ == 0)
{
lean_object* v_unused_1131_; 
v_unused_1131_ = lean_ctor_get(v___x_1109_, 5);
lean_dec(v_unused_1131_);
v___x_1120_ = v___x_1109_;
v_isShared_1121_ = v_isSharedCheck_1130_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_snapshotTasks_1118_);
lean_inc(v_infoState_1117_);
lean_inc(v_messages_1116_);
lean_inc(v_recordedDeps_1115_);
lean_inc(v_traceState_1114_);
lean_inc(v_auxDeclNGen_1113_);
lean_inc(v_ngen_1112_);
lean_inc(v_nextMacroScope_1111_);
lean_inc(v_env_1110_);
lean_dec(v___x_1109_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1130_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1125_; 
v___x_1122_ = lean_box(0);
v___x_1123_ = l_Lean_Environment_setExporting(v_env_1110_, v_isExporting_1100_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 5, v___x_1101_);
lean_ctor_set(v___x_1120_, 0, v___x_1123_);
v___x_1125_ = v___x_1120_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1129_, 1, v_nextMacroScope_1111_);
lean_ctor_set(v_reuseFailAlloc_1129_, 2, v_ngen_1112_);
lean_ctor_set(v_reuseFailAlloc_1129_, 3, v_auxDeclNGen_1113_);
lean_ctor_set(v_reuseFailAlloc_1129_, 4, v_traceState_1114_);
lean_ctor_set(v_reuseFailAlloc_1129_, 5, v___x_1101_);
lean_ctor_set(v_reuseFailAlloc_1129_, 6, v_recordedDeps_1115_);
lean_ctor_set(v_reuseFailAlloc_1129_, 7, v_messages_1116_);
lean_ctor_set(v_reuseFailAlloc_1129_, 8, v_infoState_1117_);
lean_ctor_set(v_reuseFailAlloc_1129_, 9, v_snapshotTasks_1118_);
v___x_1125_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; uint8_t v_tag_1128_; 
v___x_1126_ = lean_st_ref_put(v___y_1107_, v___x_1125_);
v___x_1127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1122_);
lean_ctor_set(v___x_1127_, 1, v___y_1103_);
v_tag_1128_ = 0;
struct lean_results_1 _res = {v___x_1127_, v_tag_1128_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__0___boxed(lean_object* v_isExporting_1132_, lean_object* v___x_1133_, lean_object* v_x_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
uint8_t v_isExporting_boxed_1141_; lean_object* v_res_1142_; 
v_isExporting_boxed_1141_ = lean_unbox(v_isExporting_1132_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__0(v_isExporting_boxed_1141_, v___x_1133_, v_x_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
v_res_1142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1142_, 0, _res.v0);
}
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v_x_1134_);
return v_res_1142_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__1(lean_object* v___f_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v_a_x3f_1149_){
_start:
{
if (!lean_is_scalar(v_a_x3f_1149_))
{
lean_object* v_val_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1163_; 
lean_dec(v___y_1144_);
v_val_1153_ = lean_ctor_get(v_a_x3f_1149_, 0);
v_isSharedCheck_1163_ = !lean_is_exclusive(v_a_x3f_1149_);
if (v_isSharedCheck_1163_ == 0)
{
v___x_1155_ = v_a_x3f_1149_;
v_isShared_1156_ = v_isSharedCheck_1163_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_val_1153_);
lean_dec(v_a_x3f_1149_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1163_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v_fst_1157_; lean_object* v_snd_1158_; lean_object* v___x_1160_; 
v_fst_1157_ = lean_ctor_get(v_val_1153_, 0);
lean_inc(v_fst_1157_);
v_snd_1158_ = lean_ctor_get(v_val_1153_, 1);
lean_inc(v_snd_1158_);
lean_dec(v_val_1153_);
if (v_isShared_1156_ == 0)
{
lean_ctor_set(v___x_1155_, 0, v_fst_1157_);
v___x_1160_ = v___x_1155_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v_fst_1157_);
v___x_1160_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
lean_object* v___x_1161_; 
lean_inc(v___y_1148_);
lean_inc_ref(v___y_1147_);
lean_inc(v___y_1146_);
lean_inc_ref(v___y_1145_);
v___x_1161_ = lean_apply_7(v___f_1143_, v___x_1160_, v_snd_1158_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1161_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1161_);
lean_dec_ref(v___x_1161_);
return _res;
}
}
}
else
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1151_ = lean_box(0);
lean_inc(v___y_1148_);
lean_inc_ref(v___y_1147_);
lean_inc(v___y_1146_);
lean_inc_ref(v___y_1145_);
v___x_1152_ = lean_apply_7(v___f_1143_, v___x_1151_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1152_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1152_);
lean_dec_ref(v___x_1152_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__1___boxed(lean_object* v___f_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v_a_x3f_1170_, lean_object* v___y_1171_){
_start:
{
lean_object* v_res_1172_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__1(v___f_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v_a_x3f_1170_);
v_res_1172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1172_, 0, _res.v0);
}
lean_dec(v___y_1169_);
lean_dec_ref(v___y_1168_);
lean_dec(v___y_1167_);
lean_dec_ref(v___y_1166_);
return v_res_1172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg(lean_object* v_x_1173_, uint8_t v_isExporting_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_){
_start:
{
lean_object* v___x_1181_; lean_object* v_env_1182_; lean_object* v___x_1183_; uint8_t v_isModule_1184_; 
v___x_1181_ = lean_st_ref_get(v___y_1179_);
v_env_1182_ = lean_ctor_get(v___x_1181_, 0);
lean_inc_ref(v_env_1182_);
lean_dec(v___x_1181_);
v___x_1183_ = l_Lean_Environment_header(v_env_1182_);
v_isModule_1184_ = lean_ctor_get_uint8(v___x_1183_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1183_);
if (v_isModule_1184_ == 0)
{
lean_object* v___x_1185_; 
lean_dec_ref(v_env_1182_);
lean_inc(v___y_1179_);
lean_inc_ref(v___y_1178_);
lean_inc(v___y_1177_);
lean_inc_ref(v___y_1176_);
v___x_1185_ = lean_apply_6(v_x_1173_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1185_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1185_);
lean_dec_ref(v___x_1185_);
return _res;
}
else
{
uint8_t v_isExporting_1186_; 
v_isExporting_1186_ = lean_ctor_get_uint8(v_env_1182_, sizeof(void*)*13);
lean_dec_ref(v_env_1182_);
if (v_isExporting_1174_ == 0)
{
if (v_isExporting_1186_ == 0)
{
lean_object* v___x_1240_; 
lean_inc(v___y_1179_);
lean_inc_ref(v___y_1178_);
lean_inc(v___y_1177_);
lean_inc_ref(v___y_1176_);
v___x_1240_ = lean_apply_6(v_x_1173_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1240_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1240_);
lean_dec_ref(v___x_1240_);
return _res;
}
else
{
goto v___jp_1187_;
}
}
else
{
if (v_isExporting_1186_ == 0)
{
goto v___jp_1187_;
}
else
{
lean_object* v___x_1241_; 
lean_inc(v___y_1179_);
lean_inc_ref(v___y_1178_);
lean_inc(v___y_1177_);
lean_inc_ref(v___y_1176_);
v___x_1241_ = lean_apply_6(v_x_1173_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1241_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1241_);
lean_dec_ref(v___x_1241_);
return _res;
}
}
v___jp_1187_:
{
lean_object* v___x_1188_; lean_object* v_env_1189_; lean_object* v_nextMacroScope_1190_; lean_object* v_ngen_1191_; lean_object* v_auxDeclNGen_1192_; lean_object* v_traceState_1193_; lean_object* v_recordedDeps_1194_; lean_object* v_messages_1195_; lean_object* v_infoState_1196_; lean_object* v_snapshotTasks_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1238_; 
v___x_1188_ = lean_st_ref_take(v___y_1179_);
v_env_1189_ = lean_ctor_get(v___x_1188_, 0);
v_nextMacroScope_1190_ = lean_ctor_get(v___x_1188_, 1);
v_ngen_1191_ = lean_ctor_get(v___x_1188_, 2);
v_auxDeclNGen_1192_ = lean_ctor_get(v___x_1188_, 3);
v_traceState_1193_ = lean_ctor_get(v___x_1188_, 4);
v_recordedDeps_1194_ = lean_ctor_get(v___x_1188_, 6);
v_messages_1195_ = lean_ctor_get(v___x_1188_, 7);
v_infoState_1196_ = lean_ctor_get(v___x_1188_, 8);
v_snapshotTasks_1197_ = lean_ctor_get(v___x_1188_, 9);
v_isSharedCheck_1238_ = !lean_is_exclusive(v___x_1188_);
if (v_isSharedCheck_1238_ == 0)
{
lean_object* v_unused_1239_; 
v_unused_1239_ = lean_ctor_get(v___x_1188_, 5);
lean_dec(v_unused_1239_);
v___x_1199_ = v___x_1188_;
v_isShared_1200_ = v_isSharedCheck_1238_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_snapshotTasks_1197_);
lean_inc(v_infoState_1196_);
lean_inc(v_messages_1195_);
lean_inc(v_recordedDeps_1194_);
lean_inc(v_traceState_1193_);
lean_inc(v_auxDeclNGen_1192_);
lean_inc(v_ngen_1191_);
lean_inc(v_nextMacroScope_1190_);
lean_inc(v_env_1189_);
lean_dec(v___x_1188_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1238_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___f_1204_; lean_object* v___x_1206_; 
v___x_1201_ = l_Lean_Environment_setExporting(v_env_1189_, v_isExporting_1174_);
v___x_1202_ = lean_obj_once(&l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1, &l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1_once, _init_l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1);
v___x_1203_ = lean_box(v_isExporting_1186_);
v___f_1204_ = lean_alloc_closure((void*)(l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1204_, 0, v___x_1203_);
lean_closure_set(v___f_1204_, 1, v___x_1202_);
if (v_isShared_1200_ == 0)
{
lean_ctor_set(v___x_1199_, 5, v___x_1202_);
lean_ctor_set(v___x_1199_, 0, v___x_1201_);
v___x_1206_ = v___x_1199_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v___x_1201_);
lean_ctor_set(v_reuseFailAlloc_1237_, 1, v_nextMacroScope_1190_);
lean_ctor_set(v_reuseFailAlloc_1237_, 2, v_ngen_1191_);
lean_ctor_set(v_reuseFailAlloc_1237_, 3, v_auxDeclNGen_1192_);
lean_ctor_set(v_reuseFailAlloc_1237_, 4, v_traceState_1193_);
lean_ctor_set(v_reuseFailAlloc_1237_, 5, v___x_1202_);
lean_ctor_set(v_reuseFailAlloc_1237_, 6, v_recordedDeps_1194_);
lean_ctor_set(v_reuseFailAlloc_1237_, 7, v_messages_1195_);
lean_ctor_set(v_reuseFailAlloc_1237_, 8, v_infoState_1196_);
lean_ctor_set(v_reuseFailAlloc_1237_, 9, v_snapshotTasks_1197_);
v___x_1206_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1207_; lean_object* v_r_1208_; 
v___x_1207_ = lean_st_ref_put(v___y_1179_, v___x_1206_);
lean_inc(v___y_1179_);
lean_inc_ref(v___y_1178_);
lean_inc(v___y_1177_);
lean_inc_ref(v___y_1176_);
lean_inc(v___y_1175_);
v_r_1208_ = lean_apply_6(v_x_1173_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, lean_box(0));
if (lean_ptr_tag(v_r_1208_) == 0)
{
lean_object* v_a_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1230_; 
v_a_1209_ = lean_ctor_get(v_r_1208_, 0);
v_isSharedCheck_1230_ = !lean_is_exclusive(v_r_1208_);
if (v_isSharedCheck_1230_ == 0)
{
v___x_1211_ = v_r_1208_;
v_isShared_1212_ = v_isSharedCheck_1230_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_a_1209_);
lean_dec(v_r_1208_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1230_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1214_; 
lean_inc(v_a_1209_);
if (v_isShared_1212_ == 0)
{
lean_ctor_set_tag(v___x_1211_, 1);
v___x_1214_ = v___x_1211_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v_a_1209_);
v___x_1214_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
lean_object* v___y_1215_; uint8_t v___y_1216_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__1(v___f_1204_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___x_1214_);
v___y_1215_ = _res.v0;
v___y_1216_ = _res.v1;
}
if (v___y_1216_ == 0)
{
lean_object* v_fst_1217_; lean_object* v_snd_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1226_; 
v_fst_1217_ = lean_ctor_get(v_a_1209_, 0);
lean_inc(v_fst_1217_);
lean_dec(v_a_1209_);
v_snd_1218_ = lean_ctor_get(v___y_1215_, 1);
v_isSharedCheck_1226_ = !lean_is_exclusive(v___y_1215_);
if (v_isSharedCheck_1226_ == 0)
{
lean_object* v_unused_1227_; 
v_unused_1227_ = lean_ctor_get(v___y_1215_, 0);
lean_dec(v_unused_1227_);
v___x_1220_ = v___y_1215_;
v_isShared_1221_ = v_isSharedCheck_1226_;
goto v_resetjp_1219_;
}
else
{
lean_inc(v_snd_1218_);
lean_dec(v___y_1215_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1226_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v___x_1223_; 
if (v_isShared_1221_ == 0)
{
lean_ctor_set(v___x_1220_, 0, v_fst_1217_);
v___x_1223_ = v___x_1220_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v_fst_1217_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v_snd_1218_);
v___x_1223_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
uint8_t v_tag_1224_; 
v_tag_1224_ = 0;
struct lean_results_1 _res = {v___x_1223_, v_tag_1224_};
return _res;
}
}
}
else
{
uint8_t v_tag_1228_; 
lean_dec(v_a_1209_);
v_tag_1228_ = 1;
struct lean_results_1 _res = {v___y_1215_, v_tag_1228_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1231_; lean_object* v___x_1232_; lean_object* v___y_1233_; uint8_t v___y_1234_; 
v_a_1231_ = lean_ctor_get(v_r_1208_, 0);
lean_inc(v_a_1231_);
lean_dec_ref_known(v_r_1208_, 1);
v___x_1232_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___lam__1(v___f_1204_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___x_1232_);
v___y_1233_ = _res.v0;
v___y_1234_ = _res.v1;
}
if (v___y_1234_ == 0)
{
uint8_t v_tag_1235_; 
lean_dec(v___y_1233_);
v_tag_1235_ = 1;
struct lean_results_1 _res = {v_a_1231_, v_tag_1235_};
return _res;
}
else
{
uint8_t v_tag_1236_; 
lean_dec(v_a_1231_);
v_tag_1236_ = 1;
struct lean_results_1 _res = {v___y_1233_, v_tag_1236_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg___boxed(lean_object* v_x_1242_, lean_object* v_isExporting_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_){
_start:
{
uint8_t v_isExporting_boxed_1250_; lean_object* v_res_1251_; 
v_isExporting_boxed_1250_ = lean_unbox(v_isExporting_1243_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg(v_x_1242_, v_isExporting_boxed_1250_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_);
v_res_1251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1251_, 0, _res.v0);
}
lean_dec(v___y_1248_);
lean_dec_ref(v___y_1247_);
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
return v_res_1251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2(lean_object* v_00_u03b1_1252_, lean_object* v_x_1253_, uint8_t v_isExporting_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_){
_start:
{
return l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg(v_x_1253_, v_isExporting_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___boxed(lean_object* v_00_u03b1_1263_, lean_object* v_x_1264_, lean_object* v_isExporting_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_){
_start:
{
uint8_t v_isExporting_boxed_1272_; lean_object* v_res_1273_; 
v_isExporting_boxed_1272_ = lean_unbox(v_isExporting_1265_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2(v_00_u03b1_1263_, v_x_1264_, v_isExporting_boxed_1272_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_);
v_res_1273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1273_, 0, _res.v0);
}
lean_dec(v___y_1270_);
lean_dec_ref(v___y_1269_);
lean_dec(v___y_1268_);
lean_dec_ref(v___y_1267_);
return v_res_1273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3___redArg(lean_object* v_opt_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
lean_object* v___x_1278_; uint8_t v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; uint8_t v_tag_1282_; 
v___x_1278_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1276_);
v___x_1279_ = l_Lean_Option_get___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__1(v___x_1278_, v_opt_1274_);
lean_dec_ref(v___x_1278_);
v___x_1280_ = lean_box(v___x_1279_);
v___x_1281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1281_, 0, v___x_1280_);
lean_ctor_set(v___x_1281_, 1, v___y_1275_);
v_tag_1282_ = 0;
struct lean_results_1 _res = {v___x_1281_, v_tag_1282_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3___redArg___boxed(lean_object* v_opt_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_){
_start:
{
lean_object* v_res_1287_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3___redArg(v_opt_1283_, v___y_1284_, v___y_1285_);
v_res_1287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1287_, 0, _res.v0);
}
lean_dec_ref(v___y_1285_);
lean_dec_ref(v_opt_1283_);
return v_res_1287_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9___redArg(lean_object* v_a_1288_, lean_object* v_x_1289_){
_start:
{
if (!lean_is_scalar(v_x_1289_))
{
lean_object* v_key_1291_; lean_object* v_value_1292_; lean_object* v_tail_1293_; uint8_t v___x_1294_; 
v_key_1291_ = lean_ctor_get(v_x_1289_, 0);
v_value_1292_ = lean_ctor_get(v_x_1289_, 1);
v_tail_1293_ = lean_ctor_get(v_x_1289_, 2);
v___x_1294_ = lean_name_eq(v_key_1291_, v_a_1288_);
if (v___x_1294_ == 0)
{
v_x_1289_ = v_tail_1293_;
goto _start;
}
else
{
lean_object* v___x_1296_; 
lean_inc(v_value_1292_);
v___x_1296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1296_, 0, v_value_1292_);
return v___x_1296_;
}
}
else
{
lean_object* v___x_1290_; 
v___x_1290_ = lean_box(0);
return v___x_1290_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9___redArg___boxed(lean_object* v_a_1297_, lean_object* v_x_1298_){
_start:
{
lean_object* v_res_1299_; 
v_res_1299_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9___redArg(v_a_1297_, v_x_1298_);
lean_dec(v_x_1298_);
lean_dec(v_a_1297_);
return v_res_1299_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4___redArg(lean_object* v_m_1300_, lean_object* v_a_1301_){
_start:
{
lean_object* v_buckets_1302_; lean_object* v___x_1303_; uint64_t v___y_1305_; 
v_buckets_1302_ = lean_ctor_get(v_m_1300_, 1);
v___x_1303_ = lean_array_get_size(v_buckets_1302_);
if (lean_obj_tag(v_a_1301_) == 0)
{
uint64_t v___x_1319_; 
v___x_1319_ = 1723ULL;
v___y_1305_ = v___x_1319_;
goto v___jp_1304_;
}
else
{
uint64_t v_hash_1320_; 
v_hash_1320_ = lean_ctor_get_uint64(v_a_1301_, sizeof(void*)*2);
v___y_1305_ = v_hash_1320_;
goto v___jp_1304_;
}
v___jp_1304_:
{
uint64_t v___x_1306_; uint64_t v___x_1307_; uint64_t v_fold_1308_; uint64_t v___x_1309_; uint64_t v___x_1310_; uint64_t v___x_1311_; size_t v___x_1312_; size_t v___x_1313_; size_t v___x_1314_; size_t v___x_1315_; size_t v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1306_ = 32ULL;
v___x_1307_ = lean_uint64_shift_right(v___y_1305_, v___x_1306_);
v_fold_1308_ = lean_uint64_xor(v___y_1305_, v___x_1307_);
v___x_1309_ = 16ULL;
v___x_1310_ = lean_uint64_shift_right(v_fold_1308_, v___x_1309_);
v___x_1311_ = lean_uint64_xor(v_fold_1308_, v___x_1310_);
v___x_1312_ = lean_uint64_to_usize(v___x_1311_);
v___x_1313_ = lean_usize_of_nat(v___x_1303_);
v___x_1314_ = ((size_t)1ULL);
v___x_1315_ = lean_usize_sub(v___x_1313_, v___x_1314_);
v___x_1316_ = lean_usize_land(v___x_1312_, v___x_1315_);
v___x_1317_ = lean_array_uget_borrowed(v_buckets_1302_, v___x_1316_);
v___x_1318_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9___redArg(v_a_1301_, v___x_1317_);
return v___x_1318_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4___redArg___boxed(lean_object* v_m_1321_, lean_object* v_a_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4___redArg(v_m_1321_, v_a_1322_);
lean_dec(v_a_1322_);
lean_dec_ref(v_m_1321_);
return v_res_1323_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___lam__0(lean_object* v_addEntryFn_1324_, lean_object* v_entry_1325_, lean_object* v_s_1326_){
_start:
{
lean_object* v_importedEntries_1327_; lean_object* v_state_1328_; lean_object* v___x_1330_; uint8_t v_isShared_1331_; uint8_t v_isSharedCheck_1336_; 
v_importedEntries_1327_ = lean_ctor_get(v_s_1326_, 0);
v_state_1328_ = lean_ctor_get(v_s_1326_, 1);
v_isSharedCheck_1336_ = !lean_is_exclusive(v_s_1326_);
if (v_isSharedCheck_1336_ == 0)
{
v___x_1330_ = v_s_1326_;
v_isShared_1331_ = v_isSharedCheck_1336_;
goto v_resetjp_1329_;
}
else
{
lean_inc(v_state_1328_);
lean_inc(v_importedEntries_1327_);
lean_dec(v_s_1326_);
v___x_1330_ = lean_box(0);
v_isShared_1331_ = v_isSharedCheck_1336_;
goto v_resetjp_1329_;
}
v_resetjp_1329_:
{
lean_object* v_state_1332_; lean_object* v___x_1334_; 
v_state_1332_ = lean_apply_2(v_addEntryFn_1324_, v_state_1328_, v_entry_1325_);
if (v_isShared_1331_ == 0)
{
lean_ctor_set(v___x_1330_, 1, v_state_1332_);
v___x_1334_ = v___x_1330_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1335_; 
v_reuseFailAlloc_1335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1335_, 0, v_importedEntries_1327_);
lean_ctor_set(v_reuseFailAlloc_1335_, 1, v_state_1332_);
v___x_1334_ = v_reuseFailAlloc_1335_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
return v___x_1334_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__6(lean_object* v_cls_1337_, lean_object* v_msg_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_){
_start:
{
lean_object* v_ref_1345_; lean_object* v___x_1346_; lean_object* v_env_1347_; lean_object* v___x_1348_; lean_object* v___y_1349_; uint8_t v___y_1350_; 
v_ref_1345_ = lean_ctor_get(v___y_1342_, 2);
v___x_1346_ = lean_st_ref_get(v___y_1343_);
v_env_1347_ = lean_ctor_get(v___x_1346_, 0);
lean_inc_ref(v_env_1347_);
lean_dec(v___x_1346_);
v___x_1348_ = lean_st_ref_get(v___y_1341_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_1340_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
if (v___y_1350_ == 0)
{
lean_object* v_lctx_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1403_; 
v_lctx_1351_ = lean_ctor_get(v___x_1348_, 0);
v_isSharedCheck_1403_ = !lean_is_exclusive(v___x_1348_);
if (v_isSharedCheck_1403_ == 0)
{
lean_object* v_unused_1404_; 
v_unused_1404_ = lean_ctor_get(v___x_1348_, 1);
lean_dec(v_unused_1404_);
v___x_1353_ = v___x_1348_;
v_isShared_1354_ = v_isSharedCheck_1403_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_lctx_1351_);
lean_dec(v___x_1348_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1403_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
uint8_t v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1361_; 
v___x_1355_ = lean_unbox(v___y_1349_);
lean_dec(v___y_1349_);
v___x_1356_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_1351_, v___x_1355_);
lean_dec_ref(v_lctx_1351_);
v___x_1357_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1342_);
v___x_1358_ = lean_obj_once(&l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2, &l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2_once, _init_l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__2);
v___x_1359_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1359_, 0, v_env_1347_);
lean_ctor_set(v___x_1359_, 1, v___x_1358_);
lean_ctor_set(v___x_1359_, 2, v___x_1356_);
lean_ctor_set(v___x_1359_, 3, v___x_1357_);
if (v_isShared_1354_ == 0)
{
lean_ctor_set_tag(v___x_1353_, 4);
lean_ctor_set(v___x_1353_, 1, v_msg_1338_);
lean_ctor_set(v___x_1353_, 0, v___x_1359_);
v___x_1361_ = v___x_1353_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v___x_1359_);
lean_ctor_set(v_reuseFailAlloc_1402_, 1, v_msg_1338_);
v___x_1361_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
lean_object* v___x_1362_; lean_object* v_traceState_1363_; lean_object* v_env_1364_; lean_object* v_nextMacroScope_1365_; lean_object* v_ngen_1366_; lean_object* v_auxDeclNGen_1367_; lean_object* v_cache_1368_; lean_object* v_recordedDeps_1369_; lean_object* v_messages_1370_; lean_object* v_infoState_1371_; lean_object* v_snapshotTasks_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1401_; 
v___x_1362_ = lean_st_ref_take(v___y_1343_);
v_traceState_1363_ = lean_ctor_get(v___x_1362_, 4);
v_env_1364_ = lean_ctor_get(v___x_1362_, 0);
v_nextMacroScope_1365_ = lean_ctor_get(v___x_1362_, 1);
v_ngen_1366_ = lean_ctor_get(v___x_1362_, 2);
v_auxDeclNGen_1367_ = lean_ctor_get(v___x_1362_, 3);
v_cache_1368_ = lean_ctor_get(v___x_1362_, 5);
v_recordedDeps_1369_ = lean_ctor_get(v___x_1362_, 6);
v_messages_1370_ = lean_ctor_get(v___x_1362_, 7);
v_infoState_1371_ = lean_ctor_get(v___x_1362_, 8);
v_snapshotTasks_1372_ = lean_ctor_get(v___x_1362_, 9);
v_isSharedCheck_1401_ = !lean_is_exclusive(v___x_1362_);
if (v_isSharedCheck_1401_ == 0)
{
v___x_1374_ = v___x_1362_;
v_isShared_1375_ = v_isSharedCheck_1401_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_snapshotTasks_1372_);
lean_inc(v_infoState_1371_);
lean_inc(v_messages_1370_);
lean_inc(v_recordedDeps_1369_);
lean_inc(v_cache_1368_);
lean_inc(v_traceState_1363_);
lean_inc(v_auxDeclNGen_1367_);
lean_inc(v_ngen_1366_);
lean_inc(v_nextMacroScope_1365_);
lean_inc(v_env_1364_);
lean_dec(v___x_1362_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1401_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
uint64_t v_tid_1376_; lean_object* v_traces_1377_; lean_object* v___x_1379_; uint8_t v_isShared_1380_; uint8_t v_isSharedCheck_1400_; 
v_tid_1376_ = lean_ctor_get_uint64(v_traceState_1363_, sizeof(void*)*1);
v_traces_1377_ = lean_ctor_get(v_traceState_1363_, 0);
v_isSharedCheck_1400_ = !lean_is_exclusive(v_traceState_1363_);
if (v_isSharedCheck_1400_ == 0)
{
v___x_1379_ = v_traceState_1363_;
v_isShared_1380_ = v_isSharedCheck_1400_;
goto v_resetjp_1378_;
}
else
{
lean_inc(v_traces_1377_);
lean_dec(v_traceState_1363_);
v___x_1379_ = lean_box(0);
v_isShared_1380_ = v_isSharedCheck_1400_;
goto v_resetjp_1378_;
}
v_resetjp_1378_:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; double v___x_1383_; uint8_t v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1392_; 
v___x_1381_ = lean_box(0);
v___x_1382_ = lean_box(0);
v___x_1383_ = lean_float_of_bits(0ULL);
v___x_1384_ = 0;
v___x_1385_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__3));
v___x_1386_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1386_, 0, v_cls_1337_);
lean_ctor_set(v___x_1386_, 1, v___x_1382_);
lean_ctor_set(v___x_1386_, 2, v___x_1385_);
lean_ctor_set_float(v___x_1386_, sizeof(void*)*3, v___x_1383_);
lean_ctor_set_float(v___x_1386_, sizeof(void*)*3 + 8, v___x_1383_);
lean_ctor_set_uint8(v___x_1386_, sizeof(void*)*3 + 16, v___x_1384_);
v___x_1387_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__4));
v___x_1388_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1388_, 0, v___x_1386_);
lean_ctor_set(v___x_1388_, 1, v___x_1361_);
lean_ctor_set(v___x_1388_, 2, v___x_1387_);
lean_inc(v_ref_1345_);
v___x_1389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1389_, 0, v_ref_1345_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
v___x_1390_ = l_Lean_PersistentArray_push___redArg(v_traces_1377_, v___x_1389_);
if (v_isShared_1380_ == 0)
{
lean_ctor_set(v___x_1379_, 0, v___x_1390_);
v___x_1392_ = v___x_1379_;
goto v_reusejp_1391_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v___x_1390_);
lean_ctor_set_uint64(v_reuseFailAlloc_1399_, sizeof(void*)*1, v_tid_1376_);
v___x_1392_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1391_;
}
v_reusejp_1391_:
{
lean_object* v___x_1394_; 
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 4, v___x_1392_);
v___x_1394_ = v___x_1374_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1398_; 
v_reuseFailAlloc_1398_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1398_, 0, v_env_1364_);
lean_ctor_set(v_reuseFailAlloc_1398_, 1, v_nextMacroScope_1365_);
lean_ctor_set(v_reuseFailAlloc_1398_, 2, v_ngen_1366_);
lean_ctor_set(v_reuseFailAlloc_1398_, 3, v_auxDeclNGen_1367_);
lean_ctor_set(v_reuseFailAlloc_1398_, 4, v___x_1392_);
lean_ctor_set(v_reuseFailAlloc_1398_, 5, v_cache_1368_);
lean_ctor_set(v_reuseFailAlloc_1398_, 6, v_recordedDeps_1369_);
lean_ctor_set(v_reuseFailAlloc_1398_, 7, v_messages_1370_);
lean_ctor_set(v_reuseFailAlloc_1398_, 8, v_infoState_1371_);
lean_ctor_set(v_reuseFailAlloc_1398_, 9, v_snapshotTasks_1372_);
v___x_1394_ = v_reuseFailAlloc_1398_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; uint8_t v_tag_1397_; 
v___x_1395_ = lean_st_ref_put(v___y_1343_, v___x_1394_);
v___x_1396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1396_, 0, v___x_1381_);
lean_ctor_set(v___x_1396_, 1, v___y_1339_);
v_tag_1397_ = 0;
struct lean_results_1 _res = {v___x_1396_, v_tag_1397_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1405_; 
lean_dec(v___x_1348_);
lean_dec_ref(v_env_1347_);
lean_dec(v___y_1339_);
lean_dec_ref(v_msg_1338_);
lean_dec(v_cls_1337_);
v_tag_1405_ = 1;
struct lean_results_1 _res = {v___y_1349_, v_tag_1405_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__6___boxed(lean_object* v_cls_1406_, lean_object* v_msg_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_){
_start:
{
lean_object* v_res_1414_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__6(v_cls_1406_, v_msg_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
v_res_1414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1414_, 0, _res.v0);
}
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
lean_dec(v___y_1410_);
lean_dec_ref(v___y_1409_);
return v_res_1414_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12___redArg(lean_object* v_keys_1415_, lean_object* v_k_1416_, uint8_t v_miss_1417_, size_t v_i_1418_){
_start:
{
size_t v___x_1419_; uint8_t v___x_1420_; 
v___x_1419_ = lean_array_size(v_keys_1415_);
v___x_1420_ = lean_usize_dec_lt(v_i_1418_, v___x_1419_);
if (v___x_1420_ == 0)
{
return v_miss_1417_;
}
else
{
lean_object* v_key_1421_; uint8_t v___x_1422_; 
v_key_1421_ = lean_array_uget_borrowed(v_keys_1415_, v_i_1418_);
v___x_1422_ = l_Lean_instBEqExtraModUse_beq(v_k_1416_, v_key_1421_);
if (v___x_1422_ == 0)
{
size_t v___x_1423_; size_t v___x_1424_; 
v___x_1423_ = ((size_t)1ULL);
v___x_1424_ = lean_usize_add(v_i_1418_, v___x_1423_);
v_i_1418_ = v___x_1424_;
goto _start;
}
else
{
return v___x_1422_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12___redArg___boxed(lean_object* v_keys_1426_, lean_object* v_k_1427_, lean_object* v_miss_1428_, lean_object* v_i_1429_){
_start:
{
uint8_t v_miss_boxed_1430_; size_t v_i_boxed_1431_; uint8_t v_res_1432_; lean_object* v_r_1433_; 
v_miss_boxed_1430_ = lean_unbox(v_miss_1428_);
v_i_boxed_1431_ = lean_unbox_usize(v_i_1429_);
lean_dec(v_i_1429_);
v_res_1432_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12___redArg(v_keys_1426_, v_k_1427_, v_miss_boxed_1430_, v_i_boxed_1431_);
lean_dec_ref(v_k_1427_);
lean_dec_ref(v_keys_1426_);
v_r_1433_ = lean_box(v_res_1432_);
return v_r_1433_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8___redArg(lean_object* v_x_1434_, size_t v_x_1435_, lean_object* v_x_1436_){
_start:
{
if (lean_ptr_tag(v_x_1434_) == 0)
{
lean_object* v_es_1437_; lean_object* v___x_1438_; size_t v___x_1439_; size_t v___x_1440_; lean_object* v_j_1441_; lean_object* v___x_1442_; 
v_es_1437_ = lean_ctor_get(v_x_1434_, 0);
v___x_1438_ = lean_box(2);
v___x_1439_ = ((size_t)31ULL);
v___x_1440_ = lean_usize_land(v_x_1435_, v___x_1439_);
v_j_1441_ = lean_usize_to_nat(v___x_1440_);
v___x_1442_ = lean_array_get_borrowed(v___x_1438_, v_es_1437_, v_j_1441_);
lean_dec(v_j_1441_);
switch(lean_obj_tag(v___x_1442_))
{
case 0:
{
lean_object* v_key_1443_; uint8_t v___x_1444_; 
v_key_1443_ = lean_ctor_get(v___x_1442_, 0);
v___x_1444_ = l_Lean_instBEqExtraModUse_beq(v_x_1436_, v_key_1443_);
return v___x_1444_;
}
case 1:
{
lean_object* v_node_1445_; size_t v___x_1446_; size_t v___x_1447_; 
v_node_1445_ = lean_ctor_get(v___x_1442_, 0);
v___x_1446_ = ((size_t)5ULL);
v___x_1447_ = lean_usize_shift_right(v_x_1435_, v___x_1446_);
v_x_1434_ = v_node_1445_;
v_x_1435_ = v___x_1447_;
goto _start;
}
case 2:
{
uint8_t v___x_1449_; 
v___x_1449_ = 0;
return v___x_1449_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1450_; uint8_t v___x_1451_; size_t v_i_1452_; uint8_t v___x_1453_; 
v_ks_1450_ = lean_ctor_get(v_x_1434_, 0);
v___x_1451_ = 0;
v_i_1452_ = ((size_t)0ULL);
v___x_1453_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12___redArg(v_ks_1450_, v_x_1436_, v___x_1451_, v_i_1452_);
return v___x_1453_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8___redArg___boxed(lean_object* v_x_1454_, lean_object* v_x_1455_, lean_object* v_x_1456_){
_start:
{
size_t v_x_22279__boxed_1457_; uint8_t v_res_1458_; lean_object* v_r_1459_; 
v_x_22279__boxed_1457_ = lean_unbox_usize(v_x_1455_);
lean_dec(v_x_1455_);
v_res_1458_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8___redArg(v_x_1454_, v_x_22279__boxed_1457_, v_x_1456_);
lean_dec_ref(v_x_1456_);
lean_dec_ref(v_x_1454_);
v_r_1459_ = lean_box(v_res_1458_);
return v_r_1459_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5___redArg(lean_object* v_x_1460_, lean_object* v_x_1461_){
_start:
{
uint64_t v___x_1462_; size_t v___x_1463_; uint8_t v___x_1464_; 
v___x_1462_ = l_Lean_instHashableExtraModUse_hash(v_x_1461_);
v___x_1463_ = lean_uint64_to_usize(v___x_1462_);
v___x_1464_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8___redArg(v_x_1460_, v___x_1463_, v_x_1461_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_x_1465_, lean_object* v_x_1466_){
_start:
{
uint8_t v_res_1467_; lean_object* v_r_1468_; 
v_res_1467_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5___redArg(v_x_1465_, v_x_1466_);
lean_dec_ref(v_x_1466_);
lean_dec_ref(v_x_1465_);
v_r_1468_ = lean_box(v_res_1467_);
return v_r_1468_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1469_; 
v___x_1469_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_1469_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1470_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__0);
v___x_1471_ = lean_thunk_pure(v___x_1470_);
return v___x_1471_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__2(void){
_start:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; 
v___x_1472_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__1);
v___x_1473_ = lean_box(0);
v___x_1474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1473_);
lean_ctor_set(v___x_1474_, 1, v___x_1472_);
return v___x_1474_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1475_; lean_object* v___x_1476_; 
v___x_1475_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__2);
v___x_1476_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1475_);
return v___x_1476_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__7(void){
_start:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; 
v___x_1481_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__6));
v___x_1482_ = l_Lean_stringToMessageData(v___x_1481_);
return v___x_1482_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__9(void){
_start:
{
lean_object* v___x_1484_; lean_object* v___x_1485_; 
v___x_1484_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__8));
v___x_1485_ = l_Lean_stringToMessageData(v___x_1484_);
return v___x_1485_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__10(void){
_start:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1486_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0___closed__3));
v___x_1487_ = l_Lean_stringToMessageData(v___x_1486_);
return v___x_1487_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__11(void){
_start:
{
lean_object* v_cls_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v_cls_1488_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__5));
v___x_1489_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__4));
v___x_1490_ = l_Lean_Name_append(v___x_1489_, v_cls_1488_);
return v___x_1490_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__13(void){
_start:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1492_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__12));
v___x_1493_ = l_Lean_stringToMessageData(v___x_1492_);
return v___x_1493_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__15(void){
_start:
{
lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1495_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__14));
v___x_1496_ = l_Lean_stringToMessageData(v___x_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2(lean_object* v_mod_1501_, uint8_t v_isMeta_1502_, lean_object* v_hint_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_){
_start:
{
lean_object* v___y_1511_; lean_object* v___y_1512_; lean_object* v___y_1513_; lean_object* v___y_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1519_; lean_object* v___y_1520_; lean_object* v___y_1521_; lean_object* v___y_1522_; lean_object* v___x_1528_; lean_object* v_env_1529_; uint8_t v_isExporting_1530_; lean_object* v_entry_1531_; lean_object* v___x_1532_; lean_object* v_env_1533_; lean_object* v___x_1534_; lean_object* v_toEnvExtension_1535_; lean_object* v_addEntryFn_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; uint8_t v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v_state_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1621_; 
v___x_1528_ = lean_st_ref_get(v___y_1508_);
v_env_1529_ = lean_ctor_get(v___x_1528_, 0);
lean_inc_ref(v_env_1529_);
lean_dec(v___x_1528_);
v_isExporting_1530_ = lean_ctor_get_uint8(v_env_1529_, sizeof(void*)*13);
lean_dec_ref(v_env_1529_);
lean_inc(v_mod_1501_);
v_entry_1531_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_1531_, 0, v_mod_1501_);
lean_ctor_set_uint8(v_entry_1531_, sizeof(void*)*1, v_isExporting_1530_);
lean_ctor_set_uint8(v_entry_1531_, sizeof(void*)*1 + 1, v_isMeta_1502_);
v___x_1532_ = lean_st_ref_get(v___y_1508_);
v_env_1533_ = lean_ctor_get(v___x_1532_, 0);
lean_inc_ref(v_env_1533_);
lean_dec(v___x_1532_);
v___x_1534_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_1535_ = lean_ctor_get(v___x_1534_, 0);
v_addEntryFn_1536_ = lean_ctor_get(v___x_1534_, 3);
v___x_1537_ = lean_box(1);
v___x_1538_ = lean_box(0);
v___x_1539_ = 0;
v___x_1540_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__3);
v___x_1541_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1540_, v_toEnvExtension_1535_, v_env_1533_, v___x_1537_, v___x_1538_, v___x_1539_);
lean_dec_ref(v_env_1533_);
v_state_1542_ = lean_ctor_get(v___x_1541_, 1);
v_isSharedCheck_1621_ = !lean_is_exclusive(v___x_1541_);
if (v_isSharedCheck_1621_ == 0)
{
lean_object* v_unused_1622_; 
v_unused_1622_ = lean_ctor_get(v___x_1541_, 0);
lean_dec(v_unused_1622_);
v___x_1544_ = v___x_1541_;
v_isShared_1545_ = v_isSharedCheck_1621_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_state_1542_);
lean_dec(v___x_1541_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1621_;
goto v_resetjp_1543_;
}
v___jp_1510_:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; uint8_t v_tag_1527_; 
v___x_1523_ = lean_obj_once(&l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1, &l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1_once, _init_l_Lean_Compiler_LCNF_markDeclPublicRec___closed__1);
v___x_1524_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1524_, 0, v___y_1522_);
lean_ctor_set(v___x_1524_, 1, v___y_1518_);
lean_ctor_set(v___x_1524_, 2, v___y_1515_);
lean_ctor_set(v___x_1524_, 3, v___y_1521_);
lean_ctor_set(v___x_1524_, 4, v___y_1520_);
lean_ctor_set(v___x_1524_, 5, v___x_1523_);
lean_ctor_set(v___x_1524_, 6, v___y_1512_);
lean_ctor_set(v___x_1524_, 7, v___y_1511_);
lean_ctor_set(v___x_1524_, 8, v___y_1513_);
lean_ctor_set(v___x_1524_, 9, v___y_1514_);
v___x_1525_ = lean_st_ref_put(v___y_1519_, v___x_1524_);
v___x_1526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___y_1517_);
lean_ctor_set(v___x_1526_, 1, v___y_1516_);
v_tag_1527_ = 0;
struct lean_results_1 _res = {v___x_1526_, v_tag_1527_};
return _res;
}
v_resetjp_1543_:
{
lean_object* v_snd_1546_; lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1619_; 
v_snd_1546_ = lean_ctor_get(v_state_1542_, 1);
v_isSharedCheck_1619_ = !lean_is_exclusive(v_state_1542_);
if (v_isSharedCheck_1619_ == 0)
{
lean_object* v_unused_1620_; 
v_unused_1620_ = lean_ctor_get(v_state_1542_, 0);
lean_dec(v_unused_1620_);
v___x_1548_ = v_state_1542_;
v_isShared_1549_ = v_isSharedCheck_1619_;
goto v_resetjp_1547_;
}
else
{
lean_inc(v_snd_1546_);
lean_dec(v_state_1542_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1619_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v___x_1550_; uint8_t v___x_1551_; 
v___x_1550_ = lean_thunk_get_own(v_snd_1546_);
lean_dec(v_snd_1546_);
v___x_1551_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5___redArg(v___x_1550_, v_entry_1531_);
lean_dec(v___x_1550_);
if (v___x_1551_ == 0)
{
lean_object* v_toCold_1552_; lean_object* v_options_1553_; lean_object* v_inheritedTraceOptions_1554_; uint8_t v_hasTrace_1555_; lean_object* v___f_1556_; uint8_t v___x_1557_; lean_object* v___y_1559_; lean_object* v___y_1560_; 
lean_del_object(v___x_1548_);
v_toCold_1552_ = lean_ctor_get(v___y_1507_, 0);
v_options_1553_ = lean_ctor_get(v_toCold_1552_, 2);
v_inheritedTraceOptions_1554_ = lean_ctor_get(v_toCold_1552_, 11);
v_hasTrace_1555_ = lean_ctor_get_uint8(v_options_1553_, sizeof(void*)*1);
lean_inc(v_addEntryFn_1536_);
v___f_1556_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___lam__0), 3, 2);
lean_closure_set(v___f_1556_, 0, v_addEntryFn_1536_);
lean_closure_set(v___f_1556_, 1, v_entry_1531_);
v___x_1557_ = 1;
if (v_hasTrace_1555_ == 0)
{
lean_del_object(v___x_1544_);
lean_dec(v_hint_1503_);
lean_dec(v_mod_1501_);
v___y_1559_ = v___y_1504_;
v___y_1560_ = v___y_1508_;
goto v___jp_1558_;
}
else
{
lean_object* v_cls_1577_; lean_object* v___y_1579_; lean_object* v___y_1580_; lean_object* v___y_1588_; lean_object* v___y_1589_; lean_object* v___x_1601_; uint8_t v___x_1602_; 
v_cls_1577_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__5));
v___x_1601_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__11);
v___x_1602_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1554_, v_options_1553_, v___x_1601_);
if (v___x_1602_ == 0)
{
lean_del_object(v___x_1544_);
lean_dec(v_hint_1503_);
lean_dec(v_mod_1501_);
v___y_1559_ = v___y_1504_;
v___y_1560_ = v___y_1508_;
goto v___jp_1558_;
}
else
{
lean_object* v___x_1603_; lean_object* v___y_1605_; 
v___x_1603_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__13);
if (v_isExporting_1530_ == 0)
{
lean_object* v___x_1612_; 
v___x_1612_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__18));
v___y_1605_ = v___x_1612_;
goto v___jp_1604_;
}
else
{
lean_object* v___x_1613_; 
v___x_1613_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__19));
v___y_1605_ = v___x_1613_;
goto v___jp_1604_;
}
v___jp_1604_:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; 
lean_inc_ref(v___y_1605_);
v___x_1606_ = l_Lean_stringToMessageData(v___y_1605_);
v___x_1607_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1607_, 0, v___x_1603_);
lean_ctor_set(v___x_1607_, 1, v___x_1606_);
v___x_1608_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__15);
v___x_1609_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1609_, 0, v___x_1607_);
lean_ctor_set(v___x_1609_, 1, v___x_1608_);
if (v_isMeta_1502_ == 0)
{
lean_object* v___x_1610_; 
v___x_1610_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__16));
v___y_1588_ = v___x_1609_;
v___y_1589_ = v___x_1610_;
goto v___jp_1587_;
}
else
{
lean_object* v___x_1611_; 
v___x_1611_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__17));
v___y_1588_ = v___x_1609_;
v___y_1589_ = v___x_1611_;
goto v___jp_1587_;
}
}
}
v___jp_1578_:
{
lean_object* v___x_1582_; 
if (v_isShared_1545_ == 0)
{
lean_ctor_set_tag(v___x_1544_, 8);
lean_ctor_set(v___x_1544_, 1, v___y_1580_);
lean_ctor_set(v___x_1544_, 0, v___y_1579_);
v___x_1582_ = v___x_1544_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___y_1579_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v___y_1580_);
v___x_1582_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
lean_object* v___y_1583_; uint8_t v___y_1584_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__6(v_cls_1577_, v___x_1582_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_);
v___y_1583_ = _res.v0;
v___y_1584_ = _res.v1;
}
if (v___y_1584_ == 0)
{
lean_object* v_snd_1585_; 
v_snd_1585_ = lean_ctor_get(v___y_1583_, 1);
lean_inc(v_snd_1585_);
lean_dec(v___y_1583_);
v___y_1559_ = v_snd_1585_;
v___y_1560_ = v___y_1508_;
goto v___jp_1558_;
}
else
{
lean_dec_ref(v___f_1556_);
struct lean_results_1 _res = {v___y_1583_, v___y_1584_};
return _res;
}
}
}
v___jp_1587_:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; uint8_t v___x_1596_; 
lean_inc_ref(v___y_1589_);
v___x_1590_ = l_Lean_stringToMessageData(v___y_1589_);
v___x_1591_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1591_, 0, v___y_1588_);
lean_ctor_set(v___x_1591_, 1, v___x_1590_);
v___x_1592_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__7);
v___x_1593_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1591_);
lean_ctor_set(v___x_1593_, 1, v___x_1592_);
v___x_1594_ = l_Lean_MessageData_ofName(v_mod_1501_);
v___x_1595_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1595_, 0, v___x_1593_);
lean_ctor_set(v___x_1595_, 1, v___x_1594_);
v___x_1596_ = l_Lean_Name_isAnonymous(v_hint_1503_);
if (v___x_1596_ == 0)
{
lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1597_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__9);
v___x_1598_ = l_Lean_MessageData_ofName(v_hint_1503_);
v___x_1599_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1599_, 0, v___x_1597_);
lean_ctor_set(v___x_1599_, 1, v___x_1598_);
v___y_1579_ = v___x_1595_;
v___y_1580_ = v___x_1599_;
goto v___jp_1578_;
}
else
{
lean_object* v___x_1600_; 
lean_dec(v_hint_1503_);
v___x_1600_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___closed__10);
v___y_1579_ = v___x_1595_;
v___y_1580_ = v___x_1600_;
goto v___jp_1578_;
}
}
}
v___jp_1558_:
{
lean_object* v___x_1561_; lean_object* v_env_1562_; lean_object* v_nextMacroScope_1563_; lean_object* v_ngen_1564_; lean_object* v_auxDeclNGen_1565_; lean_object* v_traceState_1566_; lean_object* v_recordedDeps_1567_; lean_object* v_messages_1568_; lean_object* v_infoState_1569_; lean_object* v_snapshotTasks_1570_; lean_object* v_asyncMode_1571_; uint8_t v_logWrites_1572_; lean_object* v___x_1573_; 
v___x_1561_ = lean_st_ref_take(v___y_1560_);
v_env_1562_ = lean_ctor_get(v___x_1561_, 0);
lean_inc_ref(v_env_1562_);
v_nextMacroScope_1563_ = lean_ctor_get(v___x_1561_, 1);
lean_inc(v_nextMacroScope_1563_);
v_ngen_1564_ = lean_ctor_get(v___x_1561_, 2);
lean_inc_ref(v_ngen_1564_);
v_auxDeclNGen_1565_ = lean_ctor_get(v___x_1561_, 3);
lean_inc_ref(v_auxDeclNGen_1565_);
v_traceState_1566_ = lean_ctor_get(v___x_1561_, 4);
lean_inc_ref(v_traceState_1566_);
v_recordedDeps_1567_ = lean_ctor_get(v___x_1561_, 6);
lean_inc_ref(v_recordedDeps_1567_);
v_messages_1568_ = lean_ctor_get(v___x_1561_, 7);
lean_inc_ref(v_messages_1568_);
v_infoState_1569_ = lean_ctor_get(v___x_1561_, 8);
lean_inc_ref(v_infoState_1569_);
v_snapshotTasks_1570_ = lean_ctor_get(v___x_1561_, 9);
lean_inc_ref(v_snapshotTasks_1570_);
lean_dec(v___x_1561_);
v_asyncMode_1571_ = lean_ctor_get(v_toEnvExtension_1535_, 2);
v_logWrites_1572_ = lean_ctor_get_uint8(v_toEnvExtension_1535_, sizeof(void*)*6);
v___x_1573_ = lean_box(0);
if (v_logWrites_1572_ == 0)
{
lean_object* v___x_1574_; 
lean_inc_ref(v_toEnvExtension_1535_);
v___x_1574_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1535_, v_env_1562_, v___f_1556_, v_asyncMode_1571_, v___x_1538_, v___x_1557_);
v___y_1511_ = v_messages_1568_;
v___y_1512_ = v_recordedDeps_1567_;
v___y_1513_ = v_infoState_1569_;
v___y_1514_ = v_snapshotTasks_1570_;
v___y_1515_ = v_ngen_1564_;
v___y_1516_ = v___y_1559_;
v___y_1517_ = v___x_1573_;
v___y_1518_ = v_nextMacroScope_1563_;
v___y_1519_ = v___y_1560_;
v___y_1520_ = v_traceState_1566_;
v___y_1521_ = v_auxDeclNGen_1565_;
v___y_1522_ = v___x_1574_;
goto v___jp_1510_;
}
else
{
lean_object* v___x_1575_; lean_object* v___x_1576_; 
lean_inc_ref_n(v_toEnvExtension_1535_, 2);
v___x_1575_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1535_, v_env_1562_);
lean_dec_ref(v_env_1562_);
v___x_1576_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1535_, v___x_1575_, v___f_1556_, v_asyncMode_1571_, v___x_1538_, v___x_1557_);
v___y_1511_ = v_messages_1568_;
v___y_1512_ = v_recordedDeps_1567_;
v___y_1513_ = v_infoState_1569_;
v___y_1514_ = v_snapshotTasks_1570_;
v___y_1515_ = v_ngen_1564_;
v___y_1516_ = v___y_1559_;
v___y_1517_ = v___x_1573_;
v___y_1518_ = v_nextMacroScope_1563_;
v___y_1519_ = v___y_1560_;
v___y_1520_ = v_traceState_1566_;
v___y_1521_ = v_auxDeclNGen_1565_;
v___y_1522_ = v___x_1576_;
goto v___jp_1510_;
}
}
}
else
{
lean_object* v___x_1614_; lean_object* v___x_1616_; 
lean_del_object(v___x_1544_);
lean_dec_ref_known(v_entry_1531_, 1);
lean_dec(v_hint_1503_);
lean_dec(v_mod_1501_);
v___x_1614_ = lean_box(0);
if (v_isShared_1549_ == 0)
{
lean_ctor_set(v___x_1548_, 1, v___y_1504_);
lean_ctor_set(v___x_1548_, 0, v___x_1614_);
v___x_1616_ = v___x_1548_;
goto v_reusejp_1615_;
}
else
{
lean_object* v_reuseFailAlloc_1618_; 
v_reuseFailAlloc_1618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1618_, 0, v___x_1614_);
lean_ctor_set(v_reuseFailAlloc_1618_, 1, v___y_1504_);
v___x_1616_ = v_reuseFailAlloc_1618_;
goto v_reusejp_1615_;
}
v_reusejp_1615_:
{
uint8_t v_tag_1617_; 
v_tag_1617_ = 0;
struct lean_results_1 _res = {v___x_1616_, v_tag_1617_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2___boxed(lean_object* v_mod_1623_, lean_object* v_isMeta_1624_, lean_object* v_hint_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_){
_start:
{
uint8_t v_isMeta_boxed_1632_; lean_object* v_res_1633_; 
v_isMeta_boxed_1632_ = lean_unbox(v_isMeta_1624_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2(v_mod_1623_, v_isMeta_boxed_1632_, v_hint_1625_, v___y_1626_, v___y_1627_, v___y_1628_, v___y_1629_, v___y_1630_);
v_res_1633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1633_, 0, _res.v0);
}
lean_dec(v___y_1630_);
lean_dec_ref(v___y_1629_);
lean_dec(v___y_1628_);
lean_dec_ref(v___y_1627_);
return v_res_1633_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__3(lean_object* v___x_1634_, lean_object* v_declName_1635_, lean_object* v_as_1636_, size_t v_sz_1637_, size_t v_i_1638_, lean_object* v_b_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_){
_start:
{
uint8_t v___x_1646_; 
v___x_1646_ = lean_usize_dec_lt(v_i_1638_, v_sz_1637_);
if (v___x_1646_ == 0)
{
lean_object* v___x_1647_; uint8_t v_tag_1648_; 
lean_dec(v_declName_1635_);
v___x_1647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1647_, 0, v_b_1639_);
lean_ctor_set(v___x_1647_, 1, v___y_1640_);
v_tag_1648_ = 0;
struct lean_results_1 _res = {v___x_1647_, v_tag_1648_};
return _res;
}
else
{
lean_object* v___x_1649_; lean_object* v_modules_1650_; lean_object* v___x_1651_; lean_object* v_a_1652_; lean_object* v___x_1653_; lean_object* v_toImport_1654_; lean_object* v_module_1655_; lean_object* v___x_1656_; uint8_t v___x_1657_; lean_object* v___y_1658_; uint8_t v___y_1659_; 
v___x_1649_ = l_Lean_Environment_header(v___x_1634_);
v_modules_1650_ = lean_ctor_get(v___x_1649_, 3);
lean_inc_ref(v_modules_1650_);
lean_dec_ref(v___x_1649_);
v___x_1651_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_1652_ = lean_array_uget_borrowed(v_as_1636_, v_i_1638_);
v___x_1653_ = lean_array_get(v___x_1651_, v_modules_1650_, v_a_1652_);
lean_dec_ref(v_modules_1650_);
v_toImport_1654_ = lean_ctor_get(v___x_1653_, 0);
lean_inc_ref(v_toImport_1654_);
lean_dec(v___x_1653_);
v_module_1655_ = lean_ctor_get(v_toImport_1654_, 0);
lean_inc(v_module_1655_);
lean_dec_ref(v_toImport_1654_);
v___x_1656_ = lean_box(0);
v___x_1657_ = 0;
lean_inc(v_declName_1635_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2(v_module_1655_, v___x_1657_, v_declName_1635_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_);
v___y_1658_ = _res.v0;
v___y_1659_ = _res.v1;
}
if (v___y_1659_ == 0)
{
lean_object* v_snd_1660_; size_t v___x_1661_; size_t v___x_1662_; 
v_snd_1660_ = lean_ctor_get(v___y_1658_, 1);
lean_inc(v_snd_1660_);
lean_dec(v___y_1658_);
v___x_1661_ = ((size_t)1ULL);
v___x_1662_ = lean_usize_add(v_i_1638_, v___x_1661_);
v_i_1638_ = v___x_1662_;
v_b_1639_ = v___x_1656_;
v___y_1640_ = v_snd_1660_;
goto _start;
}
else
{
lean_dec(v_declName_1635_);
struct lean_results_1 _res = {v___y_1658_, v___y_1659_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__3___boxed(lean_object* v___x_1665_, lean_object* v_declName_1666_, lean_object* v_as_1667_, lean_object* v_sz_1668_, lean_object* v_i_1669_, lean_object* v_b_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_){
_start:
{
size_t v_sz_boxed_1677_; size_t v_i_boxed_1678_; lean_object* v_res_1679_; 
v_sz_boxed_1677_ = lean_unbox_usize(v_sz_1668_);
lean_dec(v_sz_1668_);
v_i_boxed_1678_ = lean_unbox_usize(v_i_1669_);
lean_dec(v_i_1669_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__3(v___x_1665_, v_declName_1666_, v_as_1667_, v_sz_boxed_1677_, v_i_boxed_1678_, v_b_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_);
v_res_1679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1679_, 0, _res.v0);
}
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
lean_dec(v___y_1673_);
lean_dec_ref(v___y_1672_);
lean_dec_ref(v_as_1667_);
lean_dec_ref(v___x_1665_);
return v_res_1679_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1680_; 
v___x_1680_ = l_Std_HashMap_instInhabited___redArg();
return v___x_1680_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1681_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__0);
v___x_1682_ = lean_thunk_pure(v___x_1681_);
return v___x_1682_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__2(void){
_start:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; 
v___x_1683_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__1);
v___x_1684_ = lean_box(0);
v___x_1685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
lean_ctor_set(v___x_1685_, 1, v___x_1683_);
return v___x_1685_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__3(void){
_start:
{
lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1686_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__2);
v___x_1687_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1686_);
return v___x_1687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1(lean_object* v_declName_1690_, uint8_t v_isMeta_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
lean_object* v___x_1698_; lean_object* v_env_1703_; lean_object* v___y_1705_; lean_object* v___y_1706_; lean_object* v___x_1722_; 
v___x_1698_ = lean_st_ref_get(v___y_1696_);
v_env_1703_ = lean_ctor_get(v___x_1698_, 0);
lean_inc_ref(v_env_1703_);
lean_dec(v___x_1698_);
v___x_1722_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1703_, v_declName_1690_);
if (!lean_is_scalar(v___x_1722_))
{
lean_object* v_val_1723_; lean_object* v___x_1724_; lean_object* v_modules_1725_; lean_object* v___x_1726_; uint8_t v___x_1727_; 
v_val_1723_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_val_1723_);
lean_dec_ref_known(v___x_1722_, 1);
v___x_1724_ = l_Lean_Environment_header(v_env_1703_);
v_modules_1725_ = lean_ctor_get(v___x_1724_, 3);
lean_inc_ref(v_modules_1725_);
lean_dec_ref(v___x_1724_);
v___x_1726_ = lean_array_get_size(v_modules_1725_);
v___x_1727_ = lean_nat_dec_lt(v_val_1723_, v___x_1726_);
if (v___x_1727_ == 0)
{
lean_dec_ref(v_modules_1725_);
lean_dec(v_val_1723_);
lean_dec_ref(v_env_1703_);
lean_dec(v_declName_1690_);
goto v___jp_1699_;
}
else
{
lean_object* v___x_1728_; lean_object* v___x_1729_; uint8_t v___y_1731_; 
v___x_1728_ = lean_array_fget(v_modules_1725_, v_val_1723_);
lean_dec(v_val_1723_);
lean_dec_ref(v_modules_1725_);
v___x_1729_ = lean_st_ref_get(v___y_1696_);
if (v_isMeta_1691_ == 0)
{
lean_dec(v___x_1729_);
v___y_1731_ = v_isMeta_1691_;
goto v___jp_1730_;
}
else
{
lean_object* v_env_1750_; lean_object* v___x_1751_; uint8_t v___x_1752_; 
v_env_1750_ = lean_ctor_get(v___x_1729_, 0);
lean_inc_ref(v_env_1750_);
lean_dec(v___x_1729_);
v___x_1751_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1750_, v_declName_1690_);
lean_inc(v_declName_1690_);
v___x_1752_ = l_Lean_isMarkedMeta(v_env_1750_, v_declName_1690_, v___x_1751_);
lean_dec(v___x_1751_);
lean_dec_ref(v_env_1750_);
if (v___x_1752_ == 0)
{
v___y_1731_ = v_isMeta_1691_;
goto v___jp_1730_;
}
else
{
uint8_t v___x_1753_; 
v___x_1753_ = 0;
v___y_1731_ = v___x_1753_;
goto v___jp_1730_;
}
}
v___jp_1730_:
{
lean_object* v_toImport_1732_; lean_object* v_module_1733_; lean_object* v___y_1734_; uint8_t v___y_1735_; 
v_toImport_1732_ = lean_ctor_get(v___x_1728_, 0);
lean_inc_ref(v_toImport_1732_);
lean_dec(v___x_1728_);
v_module_1733_ = lean_ctor_get(v_toImport_1732_, 0);
lean_inc(v_module_1733_);
lean_dec_ref(v_toImport_1732_);
lean_inc(v_declName_1690_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2(v_module_1733_, v___y_1731_, v_declName_1690_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_);
v___y_1734_ = _res.v0;
v___y_1735_ = _res.v1;
}
if (v___y_1735_ == 0)
{
lean_object* v_snd_1736_; lean_object* v___x_1737_; lean_object* v_toEnvExtension_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; uint8_t v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v_state_1744_; lean_object* v_snd_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; 
v_snd_1736_ = lean_ctor_get(v___y_1734_, 1);
lean_inc(v_snd_1736_);
lean_dec(v___y_1734_);
v___x_1737_ = l_Lean_indirectModUseExt;
v_toEnvExtension_1738_ = lean_ctor_get(v___x_1737_, 0);
v___x_1739_ = lean_box(1);
v___x_1740_ = lean_box(0);
v___x_1741_ = 0;
v___x_1742_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__3);
v___x_1743_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1742_, v_toEnvExtension_1738_, v_env_1703_, v___x_1739_, v___x_1740_, v___x_1741_);
v_state_1744_ = lean_ctor_get(v___x_1743_, 1);
lean_inc(v_state_1744_);
lean_dec(v___x_1743_);
v_snd_1745_ = lean_ctor_get(v_state_1744_, 1);
lean_inc(v_snd_1745_);
lean_dec(v_state_1744_);
v___x_1746_ = lean_thunk_get_own(v_snd_1745_);
lean_dec(v_snd_1745_);
v___x_1747_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4___redArg(v___x_1746_, v_declName_1690_);
lean_dec(v___x_1746_);
if (!lean_is_scalar(v___x_1747_))
{
lean_object* v_val_1749_; 
v_val_1749_ = lean_ctor_get(v___x_1747_, 0);
lean_inc(v_val_1749_);
lean_dec_ref_known(v___x_1747_, 1);
v___y_1705_ = v_snd_1736_;
v___y_1706_ = v_val_1749_;
goto v___jp_1704_;
}
else
{
lean_object* v___x_1748_; 
v___x_1748_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___closed__4));
v___y_1705_ = v_snd_1736_;
v___y_1706_ = v___x_1748_;
goto v___jp_1704_;
}
}
else
{
lean_dec_ref(v_env_1703_);
lean_dec(v_declName_1690_);
struct lean_results_1 _res = {v___y_1734_, v___y_1735_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_1703_);
lean_dec(v_declName_1690_);
goto v___jp_1699_;
}
v___jp_1699_:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; uint8_t v_tag_1702_; 
v___x_1700_ = lean_box(0);
v___x_1701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1701_, 0, v___x_1700_);
lean_ctor_set(v___x_1701_, 1, v___y_1692_);
v_tag_1702_ = 0;
struct lean_results_1 _res = {v___x_1701_, v_tag_1702_};
return _res;
}
v___jp_1704_:
{
lean_object* v___x_1707_; size_t v_sz_1708_; size_t v___x_1709_; lean_object* v___y_1710_; uint8_t v___y_1711_; 
v___x_1707_ = lean_box(0);
v_sz_1708_ = lean_array_size(v___y_1706_);
v___x_1709_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__3(v_env_1703_, v_declName_1690_, v___y_1706_, v_sz_1708_, v___x_1709_, v___x_1707_, v___y_1705_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_);
v___y_1710_ = _res.v0;
v___y_1711_ = _res.v1;
}
lean_dec_ref(v___y_1706_);
lean_dec_ref(v_env_1703_);
if (v___y_1711_ == 0)
{
lean_object* v_snd_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1720_; 
v_snd_1712_ = lean_ctor_get(v___y_1710_, 1);
v_isSharedCheck_1720_ = !lean_is_exclusive(v___y_1710_);
if (v_isSharedCheck_1720_ == 0)
{
lean_object* v_unused_1721_; 
v_unused_1721_ = lean_ctor_get(v___y_1710_, 0);
lean_dec(v_unused_1721_);
v___x_1714_ = v___y_1710_;
v_isShared_1715_ = v_isSharedCheck_1720_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_snd_1712_);
lean_dec(v___y_1710_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1720_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1717_; 
if (v_isShared_1715_ == 0)
{
lean_ctor_set(v___x_1714_, 0, v___x_1707_);
v___x_1717_ = v___x_1714_;
goto v_reusejp_1716_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v___x_1707_);
lean_ctor_set(v_reuseFailAlloc_1719_, 1, v_snd_1712_);
v___x_1717_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1716_;
}
v_reusejp_1716_:
{
uint8_t v_tag_1718_; 
v_tag_1718_ = 0;
struct lean_results_1 _res = {v___x_1717_, v_tag_1718_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1710_, v___y_1711_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___boxed(lean_object* v_declName_1754_, lean_object* v_isMeta_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_){
_start:
{
uint8_t v_isMeta_boxed_1762_; lean_object* v_res_1763_; 
v_isMeta_boxed_1762_ = lean_unbox(v_isMeta_1755_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1(v_declName_1754_, v_isMeta_boxed_1762_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_);
v_res_1763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1763_, 0, _res.v0);
}
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec(v___y_1758_);
lean_dec_ref(v___y_1757_);
return v_res_1763_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_1764_, lean_object* v_vals_1765_, lean_object* v_k_1766_, lean_object* v_miss_1767_, size_t v_i_1768_){
_start:
{
size_t v___x_1769_; uint8_t v___x_1770_; 
v___x_1769_ = lean_array_size(v_keys_1764_);
v___x_1770_ = lean_usize_dec_lt(v_i_1768_, v___x_1769_);
if (v___x_1770_ == 0)
{
lean_inc(v_miss_1767_);
return v_miss_1767_;
}
else
{
lean_object* v_key_1771_; uint8_t v___x_1772_; 
v_key_1771_ = lean_array_uget_borrowed(v_keys_1764_, v_i_1768_);
v___x_1772_ = lean_name_eq(v_k_1766_, v_key_1771_);
if (v___x_1772_ == 0)
{
size_t v___x_1773_; size_t v___x_1774_; 
v___x_1773_ = ((size_t)1ULL);
v___x_1774_ = lean_usize_add(v_i_1768_, v___x_1773_);
v_i_1768_ = v___x_1774_;
goto _start;
}
else
{
lean_object* v___x_1776_; lean_object* v___x_1777_; 
v___x_1776_ = lean_array_uget_borrowed(v_vals_1765_, v_i_1768_);
lean_inc(v___x_1776_);
v___x_1777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1776_);
return v___x_1777_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_1778_, lean_object* v_vals_1779_, lean_object* v_k_1780_, lean_object* v_miss_1781_, lean_object* v_i_1782_){
_start:
{
size_t v_i_boxed_1783_; lean_object* v_res_1784_; 
v_i_boxed_1783_ = lean_unbox_usize(v_i_1782_);
lean_dec(v_i_1782_);
v_res_1784_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2___redArg(v_keys_1778_, v_vals_1779_, v_k_1780_, v_miss_1781_, v_i_boxed_1783_);
lean_dec(v_miss_1781_);
lean_dec(v_k_1780_);
lean_dec_ref(v_vals_1779_);
lean_dec_ref(v_keys_1778_);
return v_res_1784_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0___redArg(lean_object* v_x_1785_, size_t v_x_1786_, lean_object* v_x_1787_){
_start:
{
if (lean_ptr_tag(v_x_1785_) == 0)
{
lean_object* v_es_1788_; lean_object* v___x_1789_; size_t v___x_1790_; size_t v___x_1791_; lean_object* v_j_1792_; lean_object* v___x_1793_; 
v_es_1788_ = lean_ctor_get(v_x_1785_, 0);
v___x_1789_ = lean_box(2);
v___x_1790_ = ((size_t)31ULL);
v___x_1791_ = lean_usize_land(v_x_1786_, v___x_1790_);
v_j_1792_ = lean_usize_to_nat(v___x_1791_);
v___x_1793_ = lean_array_get_borrowed(v___x_1789_, v_es_1788_, v_j_1792_);
lean_dec(v_j_1792_);
switch(lean_obj_tag(v___x_1793_))
{
case 0:
{
lean_object* v_key_1794_; lean_object* v_val_1795_; uint8_t v___x_1796_; 
v_key_1794_ = lean_ctor_get(v___x_1793_, 0);
v_val_1795_ = lean_ctor_get(v___x_1793_, 1);
v___x_1796_ = lean_name_eq(v_x_1787_, v_key_1794_);
if (v___x_1796_ == 0)
{
lean_object* v___x_1797_; 
v___x_1797_ = lean_box(0);
return v___x_1797_;
}
else
{
lean_object* v___x_1798_; 
lean_inc(v_val_1795_);
v___x_1798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1798_, 0, v_val_1795_);
return v___x_1798_;
}
}
case 1:
{
lean_object* v_node_1799_; size_t v___x_1800_; size_t v___x_1801_; 
v_node_1799_ = lean_ctor_get(v___x_1793_, 0);
v___x_1800_ = ((size_t)5ULL);
v___x_1801_ = lean_usize_shift_right(v_x_1786_, v___x_1800_);
v_x_1785_ = v_node_1799_;
v_x_1786_ = v___x_1801_;
goto _start;
}
case 2:
{
lean_object* v___x_1803_; 
v___x_1803_ = lean_box(0);
return v___x_1803_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1804_; lean_object* v_vs_1805_; lean_object* v___x_1806_; size_t v_i_1807_; lean_object* v___x_1808_; 
v_ks_1804_ = lean_ctor_get(v_x_1785_, 0);
v_vs_1805_ = lean_ctor_get(v_x_1785_, 1);
v___x_1806_ = lean_box(0);
v_i_1807_ = ((size_t)0ULL);
v___x_1808_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2___redArg(v_ks_1804_, v_vs_1805_, v_x_1787_, v___x_1806_, v_i_1807_);
return v___x_1808_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0___redArg___boxed(lean_object* v_x_1809_, lean_object* v_x_1810_, lean_object* v_x_1811_){
_start:
{
size_t v_x_22864__boxed_1812_; lean_object* v_res_1813_; 
v_x_22864__boxed_1812_ = lean_unbox_usize(v_x_1810_);
lean_dec(v_x_1810_);
v_res_1813_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0___redArg(v_x_1809_, v_x_22864__boxed_1812_, v_x_1811_);
lean_dec(v_x_1811_);
lean_dec_ref(v_x_1809_);
return v_res_1813_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0___redArg(lean_object* v_x_1814_, lean_object* v_x_1815_){
_start:
{
uint64_t v___y_1817_; 
if (lean_obj_tag(v_x_1815_) == 0)
{
uint64_t v___x_1820_; 
v___x_1820_ = 1723ULL;
v___y_1817_ = v___x_1820_;
goto v___jp_1816_;
}
else
{
uint64_t v_hash_1821_; 
v_hash_1821_ = lean_ctor_get_uint64(v_x_1815_, sizeof(void*)*2);
v___y_1817_ = v_hash_1821_;
goto v___jp_1816_;
}
v___jp_1816_:
{
size_t v___x_1818_; lean_object* v___x_1819_; 
v___x_1818_ = lean_uint64_to_usize(v___y_1817_);
v___x_1819_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0___redArg(v_x_1814_, v___x_1818_, v_x_1815_);
return v___x_1819_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0___redArg___boxed(lean_object* v_x_1822_, lean_object* v_x_1823_){
_start:
{
lean_object* v_res_1824_; 
v_res_1824_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0___redArg(v_x_1822_, v_x_1823_);
lean_dec(v_x_1823_);
lean_dec_ref(v_x_1822_);
return v_res_1824_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1825_; 
v___x_1825_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_1825_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1826_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__0, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__0_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__0);
v___x_1827_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1826_);
return v___x_1827_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; 
v___x_1829_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__2));
v___x_1830_ = l_Lean_stringToMessageData(v___x_1829_);
return v___x_1830_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__5(void){
_start:
{
lean_object* v___x_1832_; lean_object* v___x_1833_; 
v___x_1832_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__4));
v___x_1833_ = l_Lean_stringToMessageData(v___x_1832_);
return v___x_1833_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__7(void){
_start:
{
lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1835_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__6));
v___x_1836_ = l_Lean_stringToMessageData(v___x_1835_);
return v___x_1836_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__9(void){
_start:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__8));
v___x_1839_ = l_Lean_stringToMessageData(v___x_1838_);
return v___x_1839_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4(lean_object* v_origDecl_1840_, lean_object* v_init_1841_, lean_object* v_x_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_){
_start:
{
if (!lean_is_scalar(v_x_1842_))
{
lean_object* v_k_1849_; lean_object* v_l_1850_; lean_object* v_r_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___y_1854_; uint8_t v___y_1855_; 
v_k_1849_ = lean_ctor_get(v_x_1842_, 1);
lean_inc(v_k_1849_);
v_l_1850_ = lean_ctor_get(v_x_1842_, 3);
lean_inc(v_l_1850_);
v_r_1851_ = lean_ctor_get(v_x_1842_, 4);
lean_inc(v_r_1851_);
lean_dec_ref_known(v_x_1842_, 5);
v___x_1852_ = lean_box(0);
v___x_1853_ = lean_box(0);
lean_inc_ref(v_origDecl_1840_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4(v_origDecl_1840_, v_init_1841_, v_l_1850_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
v___y_1854_ = _res.v0;
v___y_1855_ = _res.v1;
}
if (v___y_1855_ == 0)
{
lean_object* v_snd_1856_; lean_object* v___x_1858_; uint8_t v_isShared_1859_; uint8_t v_isSharedCheck_1970_; 
v_snd_1856_ = lean_ctor_get(v___y_1854_, 1);
v_isSharedCheck_1970_ = !lean_is_exclusive(v___y_1854_);
if (v_isSharedCheck_1970_ == 0)
{
lean_object* v_unused_1971_; 
v_unused_1971_ = lean_ctor_get(v___y_1854_, 0);
lean_dec(v_unused_1971_);
v___x_1858_ = v___y_1854_;
v_isShared_1859_ = v_isSharedCheck_1970_;
goto v_resetjp_1857_;
}
else
{
lean_inc(v_snd_1856_);
lean_dec(v___y_1854_);
v___x_1858_ = lean_box(0);
v_isShared_1859_ = v_isSharedCheck_1970_;
goto v_resetjp_1857_;
}
v_resetjp_1857_:
{
uint8_t v___x_1860_; 
v___x_1860_ = l_Lean_NameSet_contains(v_snd_1856_, v_k_1849_);
if (v___x_1860_ == 0)
{
uint8_t v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v_env_1864_; lean_object* v___x_1865_; lean_object* v_toEnvExtension_1866_; lean_object* v_asyncMode_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v_state_1870_; lean_object* v___x_1872_; uint8_t v_isShared_1873_; uint8_t v_isSharedCheck_1966_; 
v___x_1861_ = 1;
lean_inc(v_k_1849_);
v___x_1862_ = l_Lean_NameSet_insert(v_snd_1856_, v_k_1849_);
v___x_1863_ = lean_st_ref_get(v___y_1847_);
v_env_1864_ = lean_ctor_get(v___x_1863_, 0);
lean_inc_ref(v_env_1864_);
lean_dec(v___x_1863_);
v___x_1865_ = l_Lean_Compiler_LCNF_baseExt;
v_toEnvExtension_1866_ = lean_ctor_get(v___x_1865_, 0);
v_asyncMode_1867_ = lean_ctor_get(v_toEnvExtension_1866_, 2);
v___x_1868_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__1, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__1_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__1);
v___x_1869_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1868_, v_toEnvExtension_1866_, v_env_1864_, v_asyncMode_1867_, v___x_1853_, v___x_1860_);
lean_dec_ref(v_env_1864_);
v_state_1870_ = lean_ctor_get(v___x_1869_, 1);
v_isSharedCheck_1966_ = !lean_is_exclusive(v___x_1869_);
if (v_isSharedCheck_1966_ == 0)
{
lean_object* v_unused_1967_; 
v_unused_1967_ = lean_ctor_get(v___x_1869_, 0);
lean_dec(v_unused_1967_);
v___x_1872_ = v___x_1869_;
v_isShared_1873_ = v_isSharedCheck_1966_;
goto v_resetjp_1871_;
}
else
{
lean_inc(v_state_1870_);
lean_dec(v___x_1869_);
v___x_1872_ = lean_box(0);
v_isShared_1873_ = v_isSharedCheck_1966_;
goto v_resetjp_1871_;
}
v_resetjp_1871_:
{
lean_object* v___x_1874_; 
v___x_1874_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0___redArg(v_state_1870_, v_k_1849_);
lean_dec(v_state_1870_);
if (lean_obj_tag(v___x_1874_) == 1)
{
lean_object* v_val_1875_; lean_object* v___y_1876_; uint8_t v___y_1877_; 
lean_del_object(v___x_1872_);
lean_del_object(v___x_1858_);
lean_dec(v_k_1849_);
v_val_1875_ = lean_ctor_get(v___x_1874_, 0);
lean_inc_n(v_val_1875_, 2);
lean_dec_ref_known(v___x_1874_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_isTemplateLike___redArg(v_val_1875_, v___y_1846_, v___y_1847_);
v___y_1876_ = _res.v0;
v___y_1877_ = _res.v1;
}
if (v___y_1877_ == 0)
{
lean_object* v_toSignature_1878_; lean_object* v_name_1879_; uint8_t v___x_1880_; 
v_toSignature_1878_ = lean_ctor_get(v_val_1875_, 0);
v_name_1879_ = lean_ctor_get(v_toSignature_1878_, 0);
v___x_1880_ = l_Lean_isPrivateName(v_name_1879_);
if (v___x_1880_ == 0)
{
lean_dec(v___y_1876_);
lean_dec(v_val_1875_);
v_init_1841_ = v___x_1852_;
v_x_1842_ = v_r_1851_;
v___y_1843_ = v___x_1862_;
goto _start;
}
else
{
uint8_t v___x_1883_; 
v___x_1883_ = lean_unbox(v___y_1876_);
lean_dec(v___y_1876_);
if (v___x_1883_ == 0)
{
lean_dec(v_val_1875_);
v_init_1841_ = v___x_1852_;
v_x_1842_ = v_r_1851_;
v___y_1843_ = v___x_1862_;
goto _start;
}
else
{
lean_object* v___y_1886_; uint8_t v___y_1887_; 
lean_inc_ref(v_origDecl_1840_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go(v_origDecl_1840_, v_val_1875_, v___x_1862_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
v___y_1886_ = _res.v0;
v___y_1887_ = _res.v1;
}
if (v___y_1887_ == 0)
{
lean_object* v_snd_1888_; 
v_snd_1888_ = lean_ctor_get(v___y_1886_, 1);
lean_inc(v_snd_1888_);
lean_dec(v___y_1886_);
v_init_1841_ = v___x_1852_;
v_x_1842_ = v_r_1851_;
v___y_1843_ = v_snd_1888_;
goto _start;
}
else
{
uint8_t v_tag_1891_; 
lean_dec(v_r_1851_);
lean_dec_ref(v_origDecl_1840_);
v_tag_1891_ = 1;
struct lean_results_1 _res = {v___y_1886_, v_tag_1891_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1892_; 
lean_dec(v_val_1875_);
lean_dec(v___x_1862_);
lean_dec(v_r_1851_);
lean_dec_ref(v_origDecl_1840_);
v_tag_1892_ = 1;
struct lean_results_1 _res = {v___y_1876_, v_tag_1892_};
return _res;
}
}
else
{
lean_object* v___x_1893_; lean_object* v_env_1894_; lean_object* v___x_1895_; 
lean_dec(v___x_1874_);
v___x_1893_ = lean_st_ref_get(v___y_1847_);
v_env_1894_ = lean_ctor_get(v___x_1893_, 0);
lean_inc_ref(v_env_1894_);
lean_dec(v___x_1893_);
v___x_1895_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1894_, v_k_1849_);
lean_dec_ref(v_env_1894_);
if (lean_obj_tag(v___x_1895_) == 1)
{
lean_object* v_val_1896_; lean_object* v___x_1897_; lean_object* v_env_1913_; lean_object* v___x_1914_; lean_object* v_modules_1915_; lean_object* v___x_1916_; uint8_t v___x_1917_; 
v_val_1896_ = lean_ctor_get(v___x_1895_, 0);
lean_inc(v_val_1896_);
lean_dec_ref_known(v___x_1895_, 1);
v___x_1897_ = lean_st_ref_get(v___y_1847_);
v_env_1913_ = lean_ctor_get(v___x_1897_, 0);
lean_inc_ref(v_env_1913_);
lean_dec(v___x_1897_);
v___x_1914_ = l_Lean_Environment_header(v_env_1913_);
lean_dec_ref(v_env_1913_);
v_modules_1915_ = lean_ctor_get(v___x_1914_, 3);
lean_inc_ref(v_modules_1915_);
lean_dec_ref(v___x_1914_);
v___x_1916_ = lean_array_get_size(v_modules_1915_);
v___x_1917_ = lean_nat_dec_lt(v_val_1896_, v___x_1916_);
if (v___x_1917_ == 0)
{
lean_dec_ref(v_modules_1915_);
lean_dec(v_val_1896_);
lean_del_object(v___x_1872_);
lean_del_object(v___x_1858_);
goto v___jp_1898_;
}
else
{
lean_object* v___x_1918_; lean_object* v_toImport_1919_; uint8_t v_isExported_1920_; 
v___x_1918_ = lean_array_fget(v_modules_1915_, v_val_1896_);
lean_dec_ref(v_modules_1915_);
v_toImport_1919_ = lean_ctor_get(v___x_1918_, 0);
lean_inc_ref(v_toImport_1919_);
lean_dec(v___x_1918_);
v_isExported_1920_ = lean_ctor_get_uint8(v_toImport_1919_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1919_);
if (v_isExported_1920_ == 0)
{
lean_object* v___x_1921_; lean_object* v___y_1922_; uint8_t v___y_1923_; lean_object* v_fst_1924_; uint8_t v___x_1925_; 
v___x_1921_ = l_Lean_Compiler_compiler_inLeanIR;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3___redArg(v___x_1921_, v___x_1862_, v___y_1846_);
v___y_1922_ = _res.v0;
v___y_1923_ = _res.v1;
}
v_fst_1924_ = lean_ctor_get(v___y_1922_, 0);
v___x_1925_ = lean_unbox(v_fst_1924_);
if (v___x_1925_ == 0)
{
lean_object* v___x_1927_; uint8_t v_isShared_1928_; uint8_t v_isSharedCheck_1958_; 
lean_dec(v_r_1851_);
v_isSharedCheck_1958_ = !lean_is_exclusive(v___y_1922_);
if (v_isSharedCheck_1958_ == 0)
{
lean_object* v_unused_1959_; lean_object* v_unused_1960_; 
v_unused_1959_ = lean_ctor_get(v___y_1922_, 1);
lean_dec(v_unused_1959_);
v_unused_1960_ = lean_ctor_get(v___y_1922_, 0);
lean_dec(v_unused_1960_);
v___x_1927_ = v___y_1922_;
v_isShared_1928_ = v_isSharedCheck_1958_;
goto v_resetjp_1926_;
}
else
{
lean_dec(v___y_1922_);
v___x_1927_ = lean_box(0);
v_isShared_1928_ = v_isSharedCheck_1958_;
goto v_resetjp_1926_;
}
v_resetjp_1926_:
{
lean_object* v___x_1929_; lean_object* v_toSignature_1930_; lean_object* v_env_1931_; lean_object* v_name_1932_; lean_object* v___x_1933_; lean_object* v_moduleNames_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1938_; 
v___x_1929_ = lean_st_ref_get(v___y_1847_);
v_toSignature_1930_ = lean_ctor_get(v_origDecl_1840_, 0);
lean_inc_ref(v_toSignature_1930_);
lean_dec_ref(v_origDecl_1840_);
v_env_1931_ = lean_ctor_get(v___x_1929_, 0);
lean_inc_ref(v_env_1931_);
lean_dec(v___x_1929_);
v_name_1932_ = lean_ctor_get(v_toSignature_1930_, 0);
lean_inc(v_name_1932_);
lean_dec_ref(v_toSignature_1930_);
v___x_1933_ = l_Lean_Environment_header(v_env_1931_);
lean_dec_ref(v_env_1931_);
v_moduleNames_1934_ = lean_ctor_get(v___x_1933_, 4);
lean_inc_ref(v_moduleNames_1934_);
lean_dec_ref(v___x_1933_);
v___x_1935_ = l_Lean_MessageData_ofConstName(v_name_1932_, v___x_1860_);
v___x_1936_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__3, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__3);
if (v_isShared_1928_ == 0)
{
lean_ctor_set_tag(v___x_1927_, 8);
lean_ctor_set(v___x_1927_, 1, v___x_1935_);
lean_ctor_set(v___x_1927_, 0, v___x_1936_);
v___x_1938_ = v___x_1927_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v___x_1936_);
lean_ctor_set(v_reuseFailAlloc_1957_, 1, v___x_1935_);
v___x_1938_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
lean_object* v___x_1939_; lean_object* v___x_1941_; 
v___x_1939_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__5, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__5_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__5);
if (v_isShared_1873_ == 0)
{
lean_ctor_set_tag(v___x_1872_, 8);
lean_ctor_set(v___x_1872_, 1, v___x_1939_);
lean_ctor_set(v___x_1872_, 0, v___x_1938_);
v___x_1941_ = v___x_1872_;
goto v_reusejp_1940_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v___x_1938_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v___x_1939_);
v___x_1941_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1940_;
}
v_reusejp_1940_:
{
lean_object* v___x_1942_; lean_object* v___x_1944_; 
v___x_1942_ = l_Lean_MessageData_ofConstName(v_k_1849_, v___x_1860_);
if (v_isShared_1859_ == 0)
{
lean_ctor_set_tag(v___x_1858_, 8);
lean_ctor_set(v___x_1858_, 1, v___x_1942_);
lean_ctor_set(v___x_1858_, 0, v___x_1941_);
v___x_1944_ = v___x_1858_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v___x_1941_);
lean_ctor_set(v_reuseFailAlloc_1955_, 1, v___x_1942_);
v___x_1944_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___y_1952_; uint8_t v___y_1953_; uint8_t v_tag_1954_; 
v___x_1945_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__7, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__7);
v___x_1946_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1946_, 0, v___x_1944_);
lean_ctor_set(v___x_1946_, 1, v___x_1945_);
v___x_1947_ = lean_array_get(v___x_1853_, v_moduleNames_1934_, v_val_1896_);
lean_dec(v_val_1896_);
lean_dec_ref(v_moduleNames_1934_);
v___x_1948_ = l_Lean_MessageData_ofName(v___x_1947_);
v___x_1949_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1949_, 0, v___x_1946_);
lean_ctor_set(v___x_1949_, 1, v___x_1948_);
v___x_1950_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__9, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__9_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___closed__9);
v___x_1951_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1951_, 0, v___x_1949_);
lean_ctor_set(v___x_1951_, 1, v___x_1950_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__0___redArg(v___x_1951_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
v___y_1952_ = _res.v0;
v___y_1953_ = _res.v1;
}
v_tag_1954_ = 1;
struct lean_results_1 _res = {v___y_1952_, v_tag_1954_};
return _res;
}
}
}
}
}
else
{
lean_object* v_snd_1961_; 
lean_dec(v_val_1896_);
lean_del_object(v___x_1872_);
lean_del_object(v___x_1858_);
lean_dec(v_k_1849_);
v_snd_1961_ = lean_ctor_get(v___y_1922_, 1);
lean_inc(v_snd_1961_);
lean_dec(v___y_1922_);
v_init_1841_ = v___x_1852_;
v_x_1842_ = v_r_1851_;
v___y_1843_ = v_snd_1961_;
goto _start;
}
}
else
{
lean_dec(v_val_1896_);
lean_del_object(v___x_1872_);
lean_del_object(v___x_1858_);
goto v___jp_1898_;
}
}
v___jp_1898_:
{
lean_object* v___x_1899_; lean_object* v_env_1900_; lean_object* v___x_1901_; uint8_t v___x_1902_; uint8_t v___x_1903_; uint8_t v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___y_1907_; uint8_t v___y_1908_; 
v___x_1899_ = lean_st_ref_get(v___y_1847_);
v_env_1900_ = lean_ctor_get(v___x_1899_, 0);
lean_inc_ref(v_env_1900_);
lean_dec(v___x_1899_);
v___x_1901_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1900_, v_k_1849_);
lean_inc(v_k_1849_);
v___x_1902_ = l_Lean_getIRPhases(v_env_1900_, v_k_1849_, v___x_1901_);
lean_dec(v___x_1901_);
lean_dec_ref(v_env_1900_);
v___x_1903_ = 1;
v___x_1904_ = l_Lean_instBEqIRPhases_beq(v___x_1902_, v___x_1903_);
v___x_1905_ = lean_box(v___x_1904_);
v___x_1906_ = lean_alloc_closure((void*)(l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1___boxed), 8, 2);
lean_closure_set(v___x_1906_, 0, v_k_1849_);
lean_closure_set(v___x_1906_, 1, v___x_1905_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__2___redArg(v___x_1906_, v___x_1861_, v___x_1862_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
v___y_1907_ = _res.v0;
v___y_1908_ = _res.v1;
}
if (v___y_1908_ == 0)
{
lean_object* v_snd_1909_; 
v_snd_1909_ = lean_ctor_get(v___y_1907_, 1);
lean_inc(v_snd_1909_);
lean_dec(v___y_1907_);
v_init_1841_ = v___x_1852_;
v_x_1842_ = v_r_1851_;
v___y_1843_ = v_snd_1909_;
goto _start;
}
else
{
uint8_t v_tag_1912_; 
lean_dec(v_r_1851_);
lean_dec_ref(v_origDecl_1840_);
v_tag_1912_ = 1;
struct lean_results_1 _res = {v___y_1907_, v_tag_1912_};
return _res;
}
}
}
else
{
lean_dec(v___x_1895_);
lean_del_object(v___x_1872_);
lean_del_object(v___x_1858_);
lean_dec(v_k_1849_);
v_init_1841_ = v___x_1852_;
v_x_1842_ = v_r_1851_;
v___y_1843_ = v___x_1862_;
goto _start;
}
}
}
}
else
{
lean_del_object(v___x_1858_);
lean_dec(v_k_1849_);
v_init_1841_ = v___x_1852_;
v_x_1842_ = v_r_1851_;
v___y_1843_ = v_snd_1856_;
goto _start;
}
}
}
else
{
lean_dec(v_r_1851_);
lean_dec(v_k_1849_);
lean_dec_ref(v_origDecl_1840_);
struct lean_results_1 _res = {v___y_1854_, v___y_1855_};
return _res;
}
}
else
{
lean_object* v___x_1972_; lean_object* v___x_1973_; uint8_t v_tag_1974_; 
lean_dec_ref(v_origDecl_1840_);
v___x_1972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1972_, 0, v_init_1841_);
v___x_1973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1972_);
lean_ctor_set(v___x_1973_, 1, v___y_1843_);
v_tag_1974_ = 0;
struct lean_results_1 _res = {v___x_1973_, v_tag_1974_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go___lam__0(uint8_t v___x_1975_, lean_object* v_origDecl_1976_, lean_object* v_code_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_){
_start:
{
lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___y_1987_; uint8_t v___y_1988_; 
v___x_1984_ = l_Lean_NameSet_empty;
v___x_1985_ = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_collectUsedDecls(v___x_1975_, v_code_1977_, v___x_1984_);
v___x_1986_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4(v_origDecl_1976_, v___x_1986_, v___x_1985_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_);
v___y_1987_ = _res.v0;
v___y_1988_ = _res.v1;
}
if (v___y_1988_ == 0)
{
lean_object* v_snd_1989_; lean_object* v___x_1991_; uint8_t v_isShared_1992_; uint8_t v_isSharedCheck_1997_; 
v_snd_1989_ = lean_ctor_get(v___y_1987_, 1);
v_isSharedCheck_1997_ = !lean_is_exclusive(v___y_1987_);
if (v_isSharedCheck_1997_ == 0)
{
lean_object* v_unused_1998_; 
v_unused_1998_ = lean_ctor_get(v___y_1987_, 0);
lean_dec(v_unused_1998_);
v___x_1991_ = v___y_1987_;
v_isShared_1992_ = v_isSharedCheck_1997_;
goto v_resetjp_1990_;
}
else
{
lean_inc(v_snd_1989_);
lean_dec(v___y_1987_);
v___x_1991_ = lean_box(0);
v_isShared_1992_ = v_isSharedCheck_1997_;
goto v_resetjp_1990_;
}
v_resetjp_1990_:
{
lean_object* v___x_1994_; 
if (v_isShared_1992_ == 0)
{
lean_ctor_set(v___x_1991_, 0, v___x_1986_);
v___x_1994_ = v___x_1991_;
goto v_reusejp_1993_;
}
else
{
lean_object* v_reuseFailAlloc_1996_; 
v_reuseFailAlloc_1996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1996_, 0, v___x_1986_);
lean_ctor_set(v_reuseFailAlloc_1996_, 1, v_snd_1989_);
v___x_1994_ = v_reuseFailAlloc_1996_;
goto v_reusejp_1993_;
}
v_reusejp_1993_:
{
uint8_t v_tag_1995_; 
v_tag_1995_ = 0;
struct lean_results_1 _res = {v___x_1994_, v_tag_1995_};
return _res;
}
}
}
else
{
uint8_t v_tag_1999_; 
v_tag_1999_ = 1;
struct lean_results_1 _res = {v___y_1987_, v_tag_1999_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go___lam__0___boxed(lean_object* v___x_2000_, lean_object* v_origDecl_2001_, lean_object* v_code_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
uint8_t v___x_22984__boxed_2009_; lean_object* v_res_2010_; 
v___x_22984__boxed_2009_ = lean_unbox(v___x_2000_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go___lam__0(v___x_22984__boxed_2009_, v_origDecl_2001_, v_code_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_, v___y_2007_);
v_res_2010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2010_, 0, _res.v0);
}
lean_dec(v___y_2007_);
lean_dec_ref(v___y_2006_);
lean_dec(v___y_2005_);
lean_dec_ref(v___y_2004_);
return v_res_2010_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go(lean_object* v_origDecl_2011_, lean_object* v_decl_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_){
_start:
{
lean_object* v_value_2019_; uint8_t v___x_2020_; lean_object* v___x_2021_; lean_object* v___f_2022_; 
v_value_2019_ = lean_ctor_get(v_decl_2012_, 1);
lean_inc_ref(v_value_2019_);
lean_dec_ref(v_decl_2012_);
v___x_2020_ = 0;
v___x_2021_ = lean_box(v___x_2020_);
v___f_2022_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go___lam__0___boxed), 9, 2);
lean_closure_set(v___f_2022_, 0, v___x_2021_);
lean_closure_set(v___f_2022_, 1, v_origDecl_2011_);
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkMeta_go_spec__3___redArg(v___f_2022_, v_value_2019_, v_a_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go___boxed(lean_object* v_origDecl_2025_, lean_object* v_decl_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_, lean_object* v_a_2032_){
_start:
{
lean_object* v_res_2033_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go(v_origDecl_2025_, v_decl_2026_, v_a_2027_, v_a_2028_, v_a_2029_, v_a_2030_, v_a_2031_);
v_res_2033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2033_, 0, _res.v0);
}
lean_dec(v_a_2031_);
lean_dec_ref(v_a_2030_);
lean_dec(v_a_2029_);
lean_dec_ref(v_a_2028_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4___boxed(lean_object* v_origDecl_2034_, lean_object* v_init_2035_, lean_object* v_x_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_){
_start:
{
lean_object* v_res_2043_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__4(v_origDecl_2034_, v_init_2035_, v_x_2036_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
v_res_2043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2043_, 0, _res.v0);
}
lean_dec(v___y_2041_);
lean_dec_ref(v___y_2040_);
lean_dec(v___y_2039_);
lean_dec_ref(v___y_2038_);
return v_res_2043_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0(lean_object* v_00_u03b2_2044_, lean_object* v_x_2045_, lean_object* v_x_2046_){
_start:
{
lean_object* v___x_2047_; 
v___x_2047_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0___redArg(v_x_2045_, v_x_2046_);
return v___x_2047_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0___boxed(lean_object* v_00_u03b2_2048_, lean_object* v_x_2049_, lean_object* v_x_2050_){
_start:
{
lean_object* v_res_2051_; 
v_res_2051_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0(v_00_u03b2_2048_, v_x_2049_, v_x_2050_);
lean_dec(v_x_2050_);
lean_dec_ref(v_x_2049_);
return v_res_2051_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3(lean_object* v_opt_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_){
_start:
{
return l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3___redArg(v_opt_2052_, v___y_2053_, v___y_2056_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3___boxed(lean_object* v_opt_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_){
_start:
{
lean_object* v_res_2068_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__3(v_opt_2061_, v___y_2062_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_);
v_res_2068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2068_, 0, _res.v0);
}
lean_dec(v___y_2066_);
lean_dec_ref(v___y_2065_);
lean_dec(v___y_2064_);
lean_dec_ref(v___y_2063_);
lean_dec_ref(v_opt_2061_);
return v_res_2068_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0(lean_object* v_00_u03b2_2069_, lean_object* v_x_2070_, size_t v_x_2071_, lean_object* v_x_2072_){
_start:
{
lean_object* v___x_2073_; 
v___x_2073_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0___redArg(v_x_2070_, v_x_2071_, v_x_2072_);
return v___x_2073_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2074_, lean_object* v_x_2075_, lean_object* v_x_2076_, lean_object* v_x_2077_){
_start:
{
size_t v_x_23359__boxed_2078_; lean_object* v_res_2079_; 
v_x_23359__boxed_2078_ = lean_unbox_usize(v_x_2076_);
lean_dec(v_x_2076_);
v_res_2079_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0(v_00_u03b2_2074_, v_x_2075_, v_x_23359__boxed_2078_, v_x_2077_);
lean_dec(v_x_2077_);
lean_dec_ref(v_x_2075_);
return v_res_2079_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4(lean_object* v_00_u03b2_2080_, lean_object* v_m_2081_, lean_object* v_a_2082_){
_start:
{
lean_object* v___x_2083_; 
v___x_2083_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4___redArg(v_m_2081_, v_a_2082_);
return v___x_2083_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4___boxed(lean_object* v_00_u03b2_2084_, lean_object* v_m_2085_, lean_object* v_a_2086_){
_start:
{
lean_object* v_res_2087_; 
v_res_2087_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4(v_00_u03b2_2084_, v_m_2085_, v_a_2086_);
lean_dec(v_a_2086_);
lean_dec_ref(v_m_2085_);
return v_res_2087_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2088_, lean_object* v_keys_2089_, lean_object* v_vals_2090_, lean_object* v_heq_2091_, lean_object* v_k_2092_, lean_object* v_miss_2093_, size_t v_i_2094_){
_start:
{
lean_object* v___x_2095_; 
v___x_2095_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2___redArg(v_keys_2089_, v_vals_2090_, v_k_2092_, v_miss_2093_, v_i_2094_);
return v___x_2095_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2096_, lean_object* v_keys_2097_, lean_object* v_vals_2098_, lean_object* v_heq_2099_, lean_object* v_k_2100_, lean_object* v_miss_2101_, lean_object* v_i_2102_){
_start:
{
size_t v_i_boxed_2103_; lean_object* v_res_2104_; 
v_i_boxed_2103_ = lean_unbox_usize(v_i_2102_);
lean_dec(v_i_2102_);
v_res_2104_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__0_spec__0_spec__2(v_00_u03b2_2096_, v_keys_2097_, v_vals_2098_, v_heq_2099_, v_k_2100_, v_miss_2101_, v_i_boxed_2103_);
lean_dec(v_miss_2101_);
lean_dec(v_k_2100_);
lean_dec_ref(v_vals_2098_);
lean_dec_ref(v_keys_2097_);
return v_res_2104_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_2105_, lean_object* v_x_2106_, lean_object* v_x_2107_){
_start:
{
uint8_t v___x_2108_; 
v___x_2108_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5___redArg(v_x_2106_, v_x_2107_);
return v___x_2108_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_2109_, lean_object* v_x_2110_, lean_object* v_x_2111_){
_start:
{
uint8_t v_res_2112_; lean_object* v_r_2113_; 
v_res_2112_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5(v_00_u03b2_2109_, v_x_2110_, v_x_2111_);
lean_dec_ref(v_x_2111_);
lean_dec_ref(v_x_2110_);
v_r_2113_ = lean_box(v_res_2112_);
return v_r_2113_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9(lean_object* v_00_u03b2_2114_, lean_object* v_a_2115_, lean_object* v_x_2116_){
_start:
{
lean_object* v___x_2117_; 
v___x_2117_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9___redArg(v_a_2115_, v_x_2116_);
return v___x_2117_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9___boxed(lean_object* v_00_u03b2_2118_, lean_object* v_a_2119_, lean_object* v_x_2120_){
_start:
{
lean_object* v_res_2121_; 
v_res_2121_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__4_spec__9(v_00_u03b2_2118_, v_a_2119_, v_x_2120_);
lean_dec(v_x_2120_);
lean_dec(v_a_2119_);
return v_res_2121_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8(lean_object* v_00_u03b2_2122_, lean_object* v_x_2123_, size_t v_x_2124_, lean_object* v_x_2125_){
_start:
{
uint8_t v___x_2126_; 
v___x_2126_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8___redArg(v_x_2123_, v_x_2124_, v_x_2125_);
return v___x_2126_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8___boxed(lean_object* v_00_u03b2_2127_, lean_object* v_x_2128_, lean_object* v_x_2129_, lean_object* v_x_2130_){
_start:
{
size_t v_x_23387__boxed_2131_; uint8_t v_res_2132_; lean_object* v_r_2133_; 
v_x_23387__boxed_2131_ = lean_unbox_usize(v_x_2129_);
lean_dec(v_x_2129_);
v_res_2132_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8(v_00_u03b2_2127_, v_x_2128_, v_x_23387__boxed_2131_, v_x_2130_);
lean_dec_ref(v_x_2130_);
lean_dec_ref(v_x_2128_);
v_r_2133_ = lean_box(v_res_2132_);
return v_r_2133_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12(lean_object* v_00_u03b2_2134_, lean_object* v_keys_2135_, lean_object* v_vals_2136_, lean_object* v_heq_2137_, lean_object* v_k_2138_, uint8_t v_miss_2139_, size_t v_i_2140_){
_start:
{
uint8_t v___x_2141_; 
v___x_2141_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12___redArg(v_keys_2135_, v_k_2138_, v_miss_2139_, v_i_2140_);
return v___x_2141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12___boxed(lean_object* v_00_u03b2_2142_, lean_object* v_keys_2143_, lean_object* v_vals_2144_, lean_object* v_heq_2145_, lean_object* v_k_2146_, lean_object* v_miss_2147_, lean_object* v_i_2148_){
_start:
{
uint8_t v_miss_boxed_2149_; size_t v_i_boxed_2150_; uint8_t v_res_2151_; lean_object* v_r_2152_; 
v_miss_boxed_2149_ = lean_unbox(v_miss_2147_);
v_i_boxed_2150_ = lean_unbox_usize(v_i_2148_);
lean_dec(v_i_2148_);
v_res_2151_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go_spec__1_spec__2_spec__5_spec__8_spec__12(v_00_u03b2_2142_, v_keys_2143_, v_vals_2144_, v_heq_2145_, v_k_2146_, v_miss_boxed_2149_, v_i_boxed_2150_);
lean_dec_ref(v_k_2146_);
lean_dec_ref(v_vals_2144_);
lean_dec_ref(v_keys_2143_);
v_r_2152_ = lean_box(v_res_2151_);
return v_r_2152_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_checkTemplateVisibility_spec__0(lean_object* v_as_2153_, size_t v_sz_2154_, size_t v_i_2155_, lean_object* v_b_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
lean_object* v_a_2163_; uint8_t v___x_2168_; 
v___x_2168_ = lean_usize_dec_lt(v_i_2155_, v_sz_2154_);
if (v___x_2168_ == 0)
{
uint8_t v_tag_2169_; 
v_tag_2169_ = 0;
struct lean_results_1 _res = {v_b_2156_, v_tag_2169_};
return _res;
}
else
{
lean_object* v___x_2170_; lean_object* v_a_2171_; lean_object* v___y_2172_; uint8_t v___y_2173_; 
v___x_2170_ = lean_box(0);
v_a_2171_ = lean_array_uget_borrowed(v_as_2153_, v_i_2155_);
lean_inc(v_a_2171_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_isTemplateLike___redArg(v_a_2171_, v___y_2159_, v___y_2160_);
v___y_2172_ = _res.v0;
v___y_2173_ = _res.v1;
}
if (v___y_2173_ == 0)
{
lean_object* v_toSignature_2174_; lean_object* v_name_2175_; uint8_t v___x_2176_; 
v_toSignature_2174_ = lean_ctor_get(v_a_2171_, 0);
v_name_2175_ = lean_ctor_get(v_toSignature_2174_, 0);
v___x_2176_ = l_Lean_isPrivateName(v_name_2175_);
if (v___x_2176_ == 0)
{
uint8_t v___x_2177_; 
v___x_2177_ = lean_unbox(v___y_2172_);
lean_dec(v___y_2172_);
if (v___x_2177_ == 0)
{
v_a_2163_ = v___x_2170_;
goto v___jp_2162_;
}
else
{
lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___y_2180_; uint8_t v___y_2181_; 
v___x_2178_ = lean_st_ref_get(v___y_2160_);
lean_dec(v___x_2178_);
v___x_2179_ = l_Lean_NameSet_empty;
lean_inc_n(v_a_2171_, 2);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_checkTemplateVisibility_go(v_a_2171_, v_a_2171_, v___x_2179_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_);
v___y_2180_ = _res.v0;
v___y_2181_ = _res.v1;
}
if (v___y_2181_ == 0)
{
lean_dec(v___y_2180_);
v_a_2163_ = v___x_2170_;
goto v___jp_2162_;
}
else
{
uint8_t v_tag_2182_; 
v_tag_2182_ = 1;
struct lean_results_1 _res = {v___y_2180_, v_tag_2182_};
return _res;
}
}
}
else
{
lean_dec(v___y_2172_);
v_a_2163_ = v___x_2170_;
goto v___jp_2162_;
}
}
else
{
uint8_t v_tag_2183_; 
v_tag_2183_ = 1;
struct lean_results_1 _res = {v___y_2172_, v_tag_2183_};
return _res;
}
}
v___jp_2162_:
{
size_t v___x_2164_; size_t v___x_2165_; 
v___x_2164_ = ((size_t)1ULL);
v___x_2165_ = lean_usize_add(v_i_2155_, v___x_2164_);
v_i_2155_ = v___x_2165_;
v_b_2156_ = v_a_2163_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_checkTemplateVisibility_spec__0___boxed(lean_object* v_as_2184_, lean_object* v_sz_2185_, lean_object* v_i_2186_, lean_object* v_b_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_){
_start:
{
size_t v_sz_boxed_2193_; size_t v_i_boxed_2194_; lean_object* v_res_2195_; 
v_sz_boxed_2193_ = lean_unbox_usize(v_sz_2185_);
lean_dec(v_sz_2185_);
v_i_boxed_2194_ = lean_unbox_usize(v_i_2186_);
lean_dec(v_i_2186_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_checkTemplateVisibility_spec__0(v_as_2184_, v_sz_boxed_2193_, v_i_boxed_2194_, v_b_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_);
v_res_2195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2195_, 0, _res.v0);
}
lean_dec(v___y_2191_);
lean_dec_ref(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec_ref(v___y_2188_);
lean_dec_ref(v_as_2184_);
return v_res_2195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_checkTemplateVisibility___lam__0(lean_object* v_decls_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_){
_start:
{
lean_object* v___x_2202_; lean_object* v_env_2203_; lean_object* v___x_2204_; uint8_t v_isModule_2205_; 
v___x_2202_ = lean_st_ref_get(v___y_2200_);
v_env_2203_ = lean_ctor_get(v___x_2202_, 0);
lean_inc_ref(v_env_2203_);
lean_dec(v___x_2202_);
v___x_2204_ = l_Lean_Environment_header(v_env_2203_);
lean_dec_ref(v_env_2203_);
v_isModule_2205_ = lean_ctor_get_uint8(v___x_2204_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2204_);
if (v_isModule_2205_ == 0)
{
uint8_t v_tag_2206_; 
v_tag_2206_ = 0;
struct lean_results_1 _res = {v_decls_2196_, v_tag_2206_};
return _res;
}
else
{
lean_object* v___x_2207_; size_t v_sz_2208_; size_t v___x_2209_; lean_object* v___y_2210_; uint8_t v___y_2211_; 
v___x_2207_ = lean_box(0);
v_sz_2208_ = lean_array_size(v_decls_2196_);
v___x_2209_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_checkTemplateVisibility_spec__0(v_decls_2196_, v_sz_2208_, v___x_2209_, v___x_2207_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_);
v___y_2210_ = _res.v0;
v___y_2211_ = _res.v1;
}
if (v___y_2211_ == 0)
{
uint8_t v_tag_2212_; 
lean_dec(v___y_2210_);
v_tag_2212_ = 0;
struct lean_results_1 _res = {v_decls_2196_, v_tag_2212_};
return _res;
}
else
{
uint8_t v_tag_2213_; 
lean_dec_ref(v_decls_2196_);
v_tag_2213_ = 1;
struct lean_results_1 _res = {v___y_2210_, v_tag_2213_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkTemplateVisibility___lam__0___boxed(lean_object* v_decls_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
lean_object* v_res_2220_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_checkTemplateVisibility___lam__0(v_decls_2214_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_);
v_res_2220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2220_, 0, _res.v0);
}
lean_dec(v___y_2218_);
lean_dec_ref(v___y_2217_);
lean_dec(v___y_2216_);
lean_dec_ref(v___y_2215_);
return v_res_2220_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2233_; lean_object* v___x_2234_; 
v___x_2233_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___closed__0));
v___x_2234_ = l_Lean_stringToMessageData(v___x_2233_);
return v___x_2234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0(uint8_t v_phase_2235_, uint8_t v___x_2236_, lean_object* v_as_2237_, size_t v_sz_2238_, size_t v_i_2239_, lean_object* v_b_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_){
_start:
{
lean_object* v_a_2247_; uint8_t v___x_2252_; 
v___x_2252_ = lean_usize_dec_lt(v_i_2239_, v_sz_2238_);
if (v___x_2252_ == 0)
{
uint8_t v_tag_2253_; 
v_tag_2253_ = 0;
struct lean_results_1 _res = {v_b_2240_, v_tag_2253_};
return _res;
}
else
{
lean_object* v___x_2254_; lean_object* v_a_2255_; lean_object* v___y_2257_; lean_object* v___y_2258_; lean_object* v___y_2259_; lean_object* v___y_2260_; lean_object* v___x_2264_; lean_object* v_toSignature_2265_; lean_object* v_env_2266_; lean_object* v_name_2267_; lean_object* v___x_2268_; uint8_t v___x_2269_; 
v___x_2254_ = lean_box(0);
v_a_2255_ = lean_array_uget_borrowed(v_as_2237_, v_i_2239_);
v___x_2264_ = lean_st_ref_get(v___y_2244_);
v_toSignature_2265_ = lean_ctor_get(v_a_2255_, 0);
v_env_2266_ = lean_ctor_get(v___x_2264_, 0);
lean_inc_ref(v_env_2266_);
lean_dec(v___x_2264_);
v_name_2267_ = lean_ctor_get(v_toSignature_2265_, 0);
v___x_2268_ = l_Lean_Environment_setExporting(v_env_2266_, v___x_2236_);
v___x_2269_ = l_Lean_Environment_contains(v___x_2268_, v_name_2267_, v___x_2236_);
lean_dec_ref(v___x_2268_);
if (v___x_2269_ == 0)
{
v_a_2247_ = v___x_2254_;
goto v___jp_2246_;
}
else
{
lean_object* v_toCold_2270_; lean_object* v_options_2271_; uint8_t v_hasTrace_2272_; 
v_toCold_2270_ = lean_ctor_get(v___y_2243_, 0);
v_options_2271_ = lean_ctor_get(v_toCold_2270_, 2);
v_hasTrace_2272_ = lean_ctor_get_uint8(v_options_2271_, sizeof(void*)*1);
if (v_hasTrace_2272_ == 0)
{
v___y_2257_ = v___y_2241_;
v___y_2258_ = v___y_2242_;
v___y_2259_ = v___y_2243_;
v___y_2260_ = v___y_2244_;
goto v___jp_2256_;
}
else
{
lean_object* v_inheritedTraceOptions_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; uint8_t v___x_2276_; 
v_inheritedTraceOptions_2273_ = lean_ctor_get(v_toCold_2270_, 11);
v___x_2274_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__2));
v___x_2275_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__5);
v___x_2276_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2273_, v_options_2271_, v___x_2275_);
if (v___x_2276_ == 0)
{
v___y_2257_ = v___y_2241_;
v___y_2258_ = v___y_2242_;
v___y_2259_ = v___y_2243_;
v___y_2260_ = v___y_2244_;
goto v___jp_2256_;
}
else
{
lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___y_2282_; uint8_t v___y_2283_; 
v___x_2277_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__7);
lean_inc(v_name_2267_);
v___x_2278_ = l_Lean_MessageData_ofName(v_name_2267_);
v___x_2279_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2279_, 0, v___x_2277_);
lean_ctor_set(v___x_2279_, 1, v___x_2278_);
v___x_2280_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___closed__1);
v___x_2281_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2279_);
lean_ctor_set(v___x_2281_, 1, v___x_2280_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__0(v___x_2274_, v___x_2281_, v___y_2241_, v___y_2242_, v___y_2243_, v___y_2244_);
v___y_2282_ = _res.v0;
v___y_2283_ = _res.v1;
}
if (v___y_2283_ == 0)
{
lean_dec(v___y_2282_);
v___y_2257_ = v___y_2241_;
v___y_2258_ = v___y_2242_;
v___y_2259_ = v___y_2243_;
v___y_2260_ = v___y_2244_;
goto v___jp_2256_;
}
else
{
struct lean_results_1 _res = {v___y_2282_, v___y_2283_};
return _res;
}
}
}
}
v___jp_2256_:
{
uint8_t v___x_2261_; lean_object* v___y_2262_; uint8_t v___y_2263_; 
v___x_2261_ = l_Lean_Compiler_LCNF_Phase_toPurity(v_phase_2235_);
lean_inc(v_a_2255_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_markDeclPublicRec(v___x_2261_, v_phase_2235_, v_a_2255_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
if (v___y_2263_ == 0)
{
lean_dec(v___y_2262_);
v_a_2247_ = v___x_2254_;
goto v___jp_2246_;
}
else
{
struct lean_results_1 _res = {v___y_2262_, v___y_2263_};
return _res;
}
}
}
v___jp_2246_:
{
size_t v___x_2248_; size_t v___x_2249_; 
v___x_2248_ = ((size_t)1ULL);
v___x_2249_ = lean_usize_add(v_i_2239_, v___x_2248_);
v_i_2239_ = v___x_2249_;
v_b_2240_ = v_a_2247_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0___boxed(lean_object* v_phase_2284_, lean_object* v___x_2285_, lean_object* v_as_2286_, lean_object* v_sz_2287_, lean_object* v_i_2288_, lean_object* v_b_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_){
_start:
{
uint8_t v_phase_boxed_2295_; uint8_t v___x_1817__boxed_2296_; size_t v_sz_boxed_2297_; size_t v_i_boxed_2298_; lean_object* v_res_2299_; 
v_phase_boxed_2295_ = lean_unbox(v_phase_2284_);
v___x_1817__boxed_2296_ = lean_unbox(v___x_2285_);
v_sz_boxed_2297_ = lean_unbox_usize(v_sz_2287_);
lean_dec(v_sz_2287_);
v_i_boxed_2298_ = lean_unbox_usize(v_i_2288_);
lean_dec(v_i_2288_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0(v_phase_boxed_2295_, v___x_1817__boxed_2296_, v_as_2286_, v_sz_boxed_2297_, v_i_boxed_2298_, v_b_2289_, v___y_2290_, v___y_2291_, v___y_2292_, v___y_2293_);
v_res_2299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2299_, 0, _res.v0);
}
lean_dec(v___y_2293_);
lean_dec_ref(v___y_2292_);
lean_dec(v___y_2291_);
lean_dec_ref(v___y_2290_);
lean_dec_ref(v_as_2286_);
return v_res_2299_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_inferVisibility___lam__0(uint8_t v_phase_2300_, lean_object* v_decls_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_){
_start:
{
lean_object* v___x_2307_; lean_object* v_env_2308_; lean_object* v___x_2309_; uint8_t v_isModule_2310_; 
v___x_2307_ = lean_st_ref_get(v___y_2305_);
v_env_2308_ = lean_ctor_get(v___x_2307_, 0);
lean_inc_ref(v_env_2308_);
lean_dec(v___x_2307_);
v___x_2309_ = l_Lean_Environment_header(v_env_2308_);
lean_dec_ref(v_env_2308_);
v_isModule_2310_ = lean_ctor_get_uint8(v___x_2309_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2309_);
if (v_isModule_2310_ == 0)
{
uint8_t v_tag_2311_; 
v_tag_2311_ = 0;
struct lean_results_1 _res = {v_decls_2301_, v_tag_2311_};
return _res;
}
else
{
lean_object* v___x_2312_; size_t v_sz_2313_; size_t v___x_2314_; lean_object* v___y_2315_; uint8_t v___y_2316_; 
v___x_2312_ = lean_box(0);
v_sz_2313_ = lean_array_size(v_decls_2301_);
v___x_2314_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_inferVisibility_spec__0(v_phase_2300_, v_isModule_2310_, v_decls_2301_, v_sz_2313_, v___x_2314_, v___x_2312_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_);
v___y_2315_ = _res.v0;
v___y_2316_ = _res.v1;
}
if (v___y_2316_ == 0)
{
uint8_t v_tag_2317_; 
lean_dec(v___y_2315_);
v_tag_2317_ = 0;
struct lean_results_1 _res = {v_decls_2301_, v_tag_2317_};
return _res;
}
else
{
uint8_t v_tag_2318_; 
lean_dec_ref(v_decls_2301_);
v_tag_2318_ = 1;
struct lean_results_1 _res = {v___y_2315_, v_tag_2318_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inferVisibility___lam__0___boxed(lean_object* v_phase_2319_, lean_object* v_decls_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_){
_start:
{
uint8_t v_phase_boxed_2326_; lean_object* v_res_2327_; 
v_phase_boxed_2326_ = lean_unbox(v_phase_2319_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_inferVisibility___lam__0(v_phase_boxed_2326_, v_decls_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_);
v_res_2327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2327_, 0, _res.v0);
}
lean_dec(v___y_2324_);
lean_dec_ref(v___y_2323_);
lean_dec(v___y_2322_);
lean_dec_ref(v___y_2321_);
return v_res_2327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inferVisibility(uint8_t v_phase_2330_){
_start:
{
lean_object* v___x_2331_; lean_object* v___f_2332_; lean_object* v___x_2333_; uint8_t v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2331_ = lean_box(v_phase_2330_);
v___f_2332_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_inferVisibility___lam__0___boxed), 7, 1);
lean_closure_set(v___f_2332_, 0, v___x_2331_);
v___x_2333_ = lean_unsigned_to_nat(0u);
v___x_2334_ = 0;
v___x_2335_ = ((lean_object*)(l_Lean_Compiler_LCNF_inferVisibility___closed__0));
v___x_2336_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2336_, 0, v___x_2333_);
lean_ctor_set(v___x_2336_, 1, v___x_2335_);
lean_ctor_set(v___x_2336_, 2, v___f_2332_);
lean_ctor_set_uint8(v___x_2336_, sizeof(void*)*3, v_phase_2330_);
lean_ctor_set_uint8(v___x_2336_, sizeof(void*)*3 + 1, v_phase_2330_);
lean_ctor_set_uint8(v___x_2336_, sizeof(void*)*3 + 2, v___x_2334_);
return v___x_2336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inferVisibility___boxed(lean_object* v_phase_2337_){
_start:
{
uint8_t v_phase_boxed_2338_; lean_object* v_res_2339_; 
v_phase_boxed_2338_ = lean_unbox(v_phase_2337_);
v_res_2339_ = l_Lean_Compiler_LCNF_inferVisibility(v_phase_boxed_2338_);
return v_res_2339_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; 
v___x_2391_ = lean_unsigned_to_nat(3356661454u);
v___x_2392_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_));
v___x_2393_ = l_Lean_Name_num___override(v___x_2392_, v___x_2391_);
return v___x_2393_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; 
v___x_2395_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_));
v___x_2396_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_);
v___x_2397_ = l_Lean_Name_str___override(v___x_2396_, v___x_2395_);
return v___x_2397_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; 
v___x_2399_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_));
v___x_2400_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_);
v___x_2401_ = l_Lean_Name_str___override(v___x_2400_, v___x_2399_);
return v___x_2401_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v___x_2402_ = lean_unsigned_to_nat(2u);
v___x_2403_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_);
v___x_2404_ = l_Lean_Name_num___override(v___x_2403_, v___x_2402_);
return v___x_2404_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2406_; uint8_t v___x_2407_; lean_object* v___x_2408_; 
v___x_2406_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Compiler_LCNF_markDeclPublicRec_spec__1___closed__2));
v___x_2407_ = 0;
v___x_2408_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_2406_, v___x_2407_, v___x_2408_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2____boxed(lean_object* v_a_2411_){
_start:
{
lean_object* v_res_2412_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2_();
v_res_2412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2412_, 0, _res.v0);
}
return v_res_2412_;
}
}
lean_object* runtime_initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_ExtraModUses(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Visibility(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ExtraModUses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_Visibility_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_Visibility_3356661454____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Visibility(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* initialize_Lean_ExtraModUses(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Visibility(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ExtraModUses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Visibility(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Visibility(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Visibility(builtin);
}
#ifdef __cplusplus
}
#endif
