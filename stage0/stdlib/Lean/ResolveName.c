// Lean compiler output
// Module: Lean.ResolveName
// Imports: public import Lean.Modifiers public import Lean.Exception public import Lean.Namespace public import Lean.Log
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
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_filterTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_throwUnknownConstantAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_dbgToString___boxed(lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_List_toString___redArg(lean_object*, lean_object*);
lean_object* l_Lean_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_extractMacroScopes(lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Lean_MacroScopesView_review(lean_object*);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l_Lean_MacroScopesView_isSuffixOf(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_findSomeRevM_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t l_List_any___redArg(lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
uint8_t l_Lean_Name_isAtomic(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l_Lean_SMap_instInhabited___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_Lean_isProtected(lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Environment_containsOnBranch(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_mkPrivateNameCore(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_replacePrefix(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_List_eraseDupsBy___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_rootNamespace;
lean_object* l_List_find_x3f___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_KVMap_instValueBool;
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_logWarning___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Option_getM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
uint8_t l_Lean_Environment_isNamespace(lean_object*, lean_object*);
uint8_t l_Lean_initializing();
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName(lean_object*);
lean_object* l_Lean_Name_revIter(lean_object*);
lean_object* l_Lean_Name_appendCore(lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_pure(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_lift(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadEnvOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_lift___redArg___lam__0(lean_object*, lean_object*);
lean_object* l_Lean_instMonadOptionsOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instMonadLogOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Name_instToString___lam__0(lean_object*);
lean_object* l_List_filterMapTR_go___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instAlternative___redArg(lean_object*);
lean_object* l_Option_isNone___boxed(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwReservedNameNotAvailable___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "failed to declare `"};
static const lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__0 = (const lean_object*)&l_Lean_throwReservedNameNotAvailable___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwReservedNameNotAvailable___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__1;
static const lean_string_object l_Lean_throwReservedNameNotAvailable___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "` because `"};
static const lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__2 = (const lean_object*)&l_Lean_throwReservedNameNotAvailable___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwReservedNameNotAvailable___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__3;
static const lean_string_object l_Lean_throwReservedNameNotAvailable___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "` has already been declared"};
static const lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__4 = (const lean_object*)&l_Lean_throwReservedNameNotAvailable___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwReservedNameNotAvailable___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwReservedNameNotAvailable___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_throwReservedNameNotAvailable___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwReservedNameNotAvailable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef;
static const lean_string_object l_Lean_registerReservedNamePredicate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 110, .m_capacity = 110, .m_length = 109, .m_data = "failed to register reserved name suffix predicate, this operation can only be performed during initialization"};
static const lean_object* l_Lean_registerReservedNamePredicate___closed__0 = (const lean_object*)&l_Lean_registerReservedNamePredicate___closed__0_value;
static lean_once_cell_t l_Lean_registerReservedNamePredicate___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerReservedNamePredicate___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_registerReservedNamePredicate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerReservedNamePredicate___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ResolveName"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__6_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(33, 177, 204, 170, 165, 172, 163, 11)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__6_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__6_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__7_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__6_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(196, 116, 196, 114, 71, 43, 230, 17)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__7_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__7_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__8_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__7_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(165, 182, 208, 129, 167, 183, 199, 41)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__8_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__8_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_initFn___closed__9_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "reservedNamePredsExt"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__9_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__9_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__10_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__8_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__9_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(234, 95, 79, 214, 117, 203, 5, 233)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__10_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__10_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_isReservedNameCandidate___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isReservedNameCandidate___closed__0;
LEAN_EXPORT uint8_t l_Lean_isReservedNameCandidate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReservedNameCandidate___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_is_reserved_name(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReservedName___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_addAliasEntry_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_addAliasEntry_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addAliasEntry(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object*);
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "aliasExtension"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(255, 78, 120, 122, 20, 252, 110, 252)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_addAliasEntry, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_aliasExtension;
LEAN_EXPORT lean_object* l_Lean_addAlias___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addAlias(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_getAliasState___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getAliasState___closed__0;
static lean_once_cell_t l_Lean_getAliasState___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getAliasState___closed__1;
static lean_once_cell_t l_Lean_getAliasState___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getAliasState___closed__2;
static lean_once_cell_t l_Lean_getAliasState___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getAliasState___closed__3;
LEAN_EXPORT lean_object* l_Lean_getAliasState(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAliasState___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAliases(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_getAliases___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRevAliases(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getRevAliases___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "backward"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "privateInPublic"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 137, 140, 74, 72, 128, 49, 11)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 227, .m_capacity = 227, .m_length = 226, .m_data = "(module system) Export `private` declarations, allowing for arbitrary access to them while code is being ported to the module system. Such accesses will generate warnings\n    unless `backward.privateInPublic.warn` is disabled."};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(213, 127, 67, 6, 186, 49, 191, 64)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(131, 161, 136, 183, 131, 203, 158, 84)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(94, 154, 217, 244, 61, 155, 3, 144)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_backward_privateInPublic;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "warn"};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 137, 140, 74, 72, 128, 49, 11)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(44, 52, 68, 203, 224, 27, 156, 169)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 126, .m_capacity = 126, .m_length = 125, .m_data = "(module system) Warn on accesses to `private` declarations that are allowed only by `backward.privateInPublic` being enabled."};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__3_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(213, 127, 67, 6, 186, 49, 191, 64)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(131, 161, 136, 183, 131, 203, 158, 84)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(94, 154, 217, 244, 61, 155, 3, 144)}};
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__0_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(50, 1, 203, 3, 164, 240, 100, 244)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_backward_privateInPublic_warn;
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0___closed__0 = (const lean_object*)&l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_ResolveName_resolveNamespaceUsingScope_x3f_spec__0(lean_object*);
static const lean_string_object l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.ResolveName"};
static const lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0 = (const lean_object*)&l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0_value;
static const lean_string_object l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Lean.ResolveName.resolveNamespaceUsingScope\?"};
static const lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__1 = (const lean_object*)&l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__1_value;
static const lean_string_object l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2 = (const lean_object*)&l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2_value;
static lean_once_cell_t l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3;
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkPrivateInPublic___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Private declaration `"};
static const lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1;
static const lean_string_object l_Lean_checkPrivateInPublic___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 167, .m_capacity = 167, .m_length = 166, .m_data = "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning."};
static const lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_resolveGlobalName___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveGlobalName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_resolveGlobalName___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveGlobalName___redArg___closed__0 = (const lean_object*)&l_Lean_resolveGlobalName___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_resolveNamespaceCore___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "unknown namespace `"};
static const lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_resolveNamespaceCore___redArg___lam__1___closed__0_value;
static const lean_string_object l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveNamespace___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_resolveNamespace___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveNamespace___redArg___closed__0 = (const lean_object*)&l_Lean_resolveNamespace___redArg___closed__0_value;
static const lean_array_object l_Lean_resolveNamespace___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_resolveNamespace___redArg___closed__1 = (const lean_object*)&l_Lean_resolveNamespace___redArg___closed__1_value;
static const lean_string_object l_Lean_resolveNamespace___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "expected identifier"};
static const lean_object* l_Lean_resolveNamespace___redArg___closed__2 = (const lean_object*)&l_Lean_resolveNamespace___redArg___closed__2_value;
static const lean_ctor_object l_Lean_resolveNamespace___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_resolveNamespace___redArg___closed__2_value)}};
static const lean_object* l_Lean_resolveNamespace___redArg___closed__3 = (const lean_object*)&l_Lean_resolveNamespace___redArg___closed__3_value;
static const lean_ctor_object l_Lean_resolveNamespace___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_resolveNamespace___redArg___closed__3_value)}};
static const lean_object* l_Lean_resolveNamespace___redArg___closed__4 = (const lean_object*)&l_Lean_resolveNamespace___redArg___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "ambiguous namespace `"};
static const lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "`, possible interpretations: `"};
static const lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveUniqueNamespace___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_instToString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveUniqueNamespace___redArg___closed__0 = (const lean_object*)&l_Lean_resolveUniqueNamespace___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_filterFieldList___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_filterFieldList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_filterFieldList___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_filterFieldList___redArg___closed__0 = (const lean_object*)&l_Lean_filterFieldList___redArg___closed__0_value;
static const lean_closure_object l_Lean_filterFieldList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_filterFieldList___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_filterFieldList___redArg___closed__1 = (const lean_object*)&l_Lean_filterFieldList___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lean_ensureNoOverload___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ensureNoOverload___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ensureNoOverload___redArg___closed__0 = (const lean_object*)&l_Lean_ensureNoOverload___redArg___closed__0_value;
static const lean_string_object l_Lean_ensureNoOverload___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Ambiguous identifier `"};
static const lean_object* l_Lean_ensureNoOverload___redArg___closed__1 = (const lean_object*)&l_Lean_ensureNoOverload___redArg___closed__1_value;
static lean_once_cell_t l_Lean_ensureNoOverload___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureNoOverload___redArg___closed__2;
static const lean_string_object l_Lean_ensureNoOverload___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "`; possible interpretations: "};
static const lean_object* l_Lean_ensureNoOverload___redArg___closed__3 = (const lean_object*)&l_Lean_ensureNoOverload___redArg___closed__3_value;
static lean_once_cell_t l_Lean_ensureNoOverload___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureNoOverload___redArg___closed__4;
static const lean_closure_object l_Lean_ensureNoOverload___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofExpr, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ensureNoOverload___redArg___closed__5 = (const lean_object*)&l_Lean_ensureNoOverload___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_preprocessSyntaxAndResolve___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_preprocessSyntaxAndResolve___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___closed__0 = (const lean_object*)&l_Lean_preprocessSyntaxAndResolve___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ensureNonAmbiguous___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.ensureNonAmbiguous"};
static const lean_object* l_Lean_ensureNonAmbiguous___redArg___closed__0 = (const lean_object*)&l_Lean_ensureNonAmbiguous___redArg___closed__0_value;
static lean_once_cell_t l_Lean_ensureNonAmbiguous___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureNonAmbiguous___redArg___closed__1;
static const lean_closure_object l_Lean_ensureNonAmbiguous___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_dbgToString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ensureNonAmbiguous___redArg___closed__2 = (const lean_object*)&l_Lean_ensureNonAmbiguous___redArg___closed__2_value;
static const lean_string_object l_Lean_ensureNonAmbiguous___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ambiguous identifier `"};
static const lean_object* l_Lean_ensureNonAmbiguous___redArg___closed__3 = (const lean_object*)&l_Lean_ensureNonAmbiguous___redArg___closed__3_value;
static const lean_string_object l_Lean_ensureNonAmbiguous___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "`, possible interpretations: "};
static const lean_object* l_Lean_ensureNonAmbiguous___redArg___closed__4 = (const lean_object*)&l_Lean_ensureNonAmbiguous___redArg___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__0_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__1_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__2 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__2_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__3 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__3_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__4 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__4_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__5 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__5_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__6 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__6_value;
static const lean_ctor_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__0_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__1_value)}};
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__7 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__7_value;
static const lean_ctor_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__7_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__2_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__3_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__4_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__5_value)}};
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__8 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__8_value;
static const lean_ctor_object l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__8_value),((lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__6_value)}};
static const lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___closed__0 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___closed__0_value;
static const lean_closure_object l_Lean_resolveLocalNameCore___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_resolveLocalNameCore___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_resolveLocalNameCore___redArg___closed__1 = (const lean_object*)&l_Lean_resolveLocalNameCore___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveLocalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__0(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__0_value)}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6___boxed(lean_object**);
static const lean_ctor_object l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___closed__0 = (const lean_object*)&l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Option_isNone___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = ((lean_object*)(l_Lean_throwReservedNameNotAvailable___redArg___closed__0));
v___x_3_ = l_Lean_stringToMessageData(v___x_2_);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__3(void){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = ((lean_object*)(l_Lean_throwReservedNameNotAvailable___redArg___closed__2));
v___x_6_ = l_Lean_stringToMessageData(v___x_5_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__5(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_8_ = ((lean_object*)(l_Lean_throwReservedNameNotAvailable___redArg___closed__4));
v___x_9_ = l_Lean_stringToMessageData(v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwReservedNameNotAvailable___redArg(lean_object* v_inst_10_, lean_object* v_inst_11_, lean_object* v_declName_12_, lean_object* v_reservedName_13_){
_start:
{
lean_object* v___x_14_; uint8_t v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_14_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___redArg___closed__1, &l_Lean_throwReservedNameNotAvailable___redArg___closed__1_once, _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__1);
v___x_15_ = 0;
v___x_16_ = l_Lean_MessageData_ofConstName(v_declName_12_, v___x_15_);
v___x_17_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_14_);
lean_ctor_set(v___x_17_, 1, v___x_16_);
v___x_18_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___redArg___closed__3, &l_Lean_throwReservedNameNotAvailable___redArg___closed__3_once, _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__3);
v___x_19_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_17_);
lean_ctor_set(v___x_19_, 1, v___x_18_);
v___x_20_ = 1;
v___x_21_ = l_Lean_MessageData_ofConstName(v_reservedName_13_, v___x_20_);
v___x_22_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_22_, 0, v___x_19_);
lean_ctor_set(v___x_22_, 1, v___x_21_);
v___x_23_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___redArg___closed__5, &l_Lean_throwReservedNameNotAvailable___redArg___closed__5_once, _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__5);
v___x_24_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_24_, 0, v___x_22_);
lean_ctor_set(v___x_24_, 1, v___x_23_);
v___x_25_ = l_Lean_throwError___redArg(v_inst_10_, v_inst_11_, v___x_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwReservedNameNotAvailable(lean_object* v_m_26_, lean_object* v_inst_27_, lean_object* v_inst_28_, lean_object* v_declName_29_, lean_object* v_reservedName_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_throwReservedNameNotAvailable___redArg(v_inst_27_, v_inst_28_, v_declName_29_, v_reservedName_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg___lam__0(lean_object* v_reservedName_32_, lean_object* v_toPure_33_, lean_object* v_inst_34_, lean_object* v_inst_35_, lean_object* v_declName_36_, lean_object* v_____do__lift_37_){
_start:
{
uint8_t v___x_38_; uint8_t v___x_39_; 
v___x_38_ = 1;
v___x_39_ = l_Lean_Environment_contains(v_____do__lift_37_, v_reservedName_32_, v___x_38_);
if (v___x_39_ == 0)
{
lean_object* v___x_40_; lean_object* v___x_41_; 
lean_dec(v_declName_36_);
lean_dec_ref(v_inst_35_);
lean_dec_ref(v_inst_34_);
lean_dec(v_reservedName_32_);
v___x_40_ = lean_box(0);
v___x_41_ = lean_apply_2(v_toPure_33_, lean_box(0), v___x_40_);
return v___x_41_;
}
else
{
lean_object* v___x_42_; 
lean_dec(v_toPure_33_);
v___x_42_ = l_Lean_throwReservedNameNotAvailable___redArg(v_inst_34_, v_inst_35_, v_declName_36_, v_reservedName_32_);
return v___x_42_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg___lam__0___boxed(lean_object* v_reservedName_43_, lean_object* v_toPure_44_, lean_object* v_inst_45_, lean_object* v_inst_46_, lean_object* v_declName_47_, lean_object* v_____do__lift_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Lean_ensureReservedNameAvailable___redArg___lam__0(v_reservedName_43_, v_toPure_44_, v_inst_45_, v_inst_46_, v_declName_47_, v_____do__lift_48_);
lean_dec_ref(v_____do__lift_48_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable___redArg(lean_object* v_inst_50_, lean_object* v_inst_51_, lean_object* v_inst_52_, lean_object* v_declName_53_, lean_object* v_suffix_54_){
_start:
{
lean_object* v_toApplicative_55_; lean_object* v_toBind_56_; lean_object* v_getEnv_57_; lean_object* v_toPure_58_; lean_object* v_reservedName_59_; lean_object* v___f_60_; lean_object* v___x_61_; 
v_toApplicative_55_ = lean_ctor_get(v_inst_50_, 0);
v_toBind_56_ = lean_ctor_get(v_inst_50_, 1);
lean_inc(v_toBind_56_);
v_getEnv_57_ = lean_ctor_get(v_inst_51_, 0);
lean_inc(v_getEnv_57_);
lean_dec_ref(v_inst_51_);
v_toPure_58_ = lean_ctor_get(v_toApplicative_55_, 1);
lean_inc(v_toPure_58_);
lean_inc(v_declName_53_);
v_reservedName_59_ = l_Lean_Name_str___override(v_declName_53_, v_suffix_54_);
v___f_60_ = lean_alloc_closure((void*)(l_Lean_ensureReservedNameAvailable___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_60_, 0, v_reservedName_59_);
lean_closure_set(v___f_60_, 1, v_toPure_58_);
lean_closure_set(v___f_60_, 2, v_inst_50_);
lean_closure_set(v___f_60_, 3, v_inst_52_);
lean_closure_set(v___f_60_, 4, v_declName_53_);
v___x_61_ = lean_apply_4(v_toBind_56_, lean_box(0), lean_box(0), v_getEnv_57_, v___f_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureReservedNameAvailable(lean_object* v_m_62_, lean_object* v_inst_63_, lean_object* v_inst_64_, lean_object* v_inst_65_, lean_object* v_declName_66_, lean_object* v_suffix_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = l_Lean_ensureReservedNameAvailable___redArg(v_inst_63_, v_inst_64_, v_inst_65_, v_declName_66_, v_suffix_67_);
return v___x_68_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; uint8_t v_tag_74_; 
v___x_72_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_));
v___x_73_ = lean_st_mk_ref(v___x_72_);
v_tag_74_ = 0;
struct lean_results_1 _res = {v___x_73_, v_tag_74_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2____boxed(lean_object* v_a_75_){
_start:
{
lean_object* v_res_76_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_();
v_res_76_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_76_, 0, _res.v0);
}
return v_res_76_;
}
}
static lean_object* _init_l_Lean_registerReservedNamePredicate___closed__1(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = ((lean_object*)(l_Lean_registerReservedNamePredicate___closed__0));
v___x_79_ = lean_mk_io_user_error(v___x_78_);
return v___x_79_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerReservedNamePredicate(lean_object* v_isCandidate_80_, lean_object* v_isReserved_81_){
_start:
{
uint8_t v___x_83_; 
v___x_83_ = l_Lean_initializing();
if (v___x_83_ == 0)
{
lean_object* v___x_84_; uint8_t v_tag_85_; 
lean_dec_ref(v_isReserved_81_);
lean_dec_ref(v_isCandidate_80_);
v___x_84_ = lean_obj_once(&l_Lean_registerReservedNamePredicate___closed__1, &l_Lean_registerReservedNamePredicate___closed__1_once, _init_l_Lean_registerReservedNamePredicate___closed__1);
v_tag_85_ = 1;
struct lean_results_1 _res = {v___x_84_, v_tag_85_};
return _res;
}
else
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v_tag_91_; 
v___x_86_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef;
v___x_87_ = lean_st_ref_take(v___x_86_);
v___x_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_88_, 0, v_isCandidate_80_);
lean_ctor_set(v___x_88_, 1, v_isReserved_81_);
v___x_89_ = lean_array_push(v___x_87_, v___x_88_);
v___x_90_ = lean_st_ref_put(v___x_86_, v___x_89_);
v_tag_91_ = 0;
struct lean_results_1 _res = {v___x_90_, v_tag_91_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerReservedNamePredicate___boxed(lean_object* v_isCandidate_92_, lean_object* v_isReserved_93_, lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
{
struct lean_results_1 _res = l_Lean_registerReservedNamePredicate(v_isCandidate_92_, v_isReserved_93_);
v_res_95_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_95_, 0, _res.v0);
}
return v_res_95_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(lean_object* v___x_96_){
_start:
{
lean_object* v___x_98_; uint8_t v_tag_99_; 
v___x_98_ = lean_st_ref_get(v___x_96_);
v_tag_99_ = 0;
struct lean_results_1 _res = {v___x_98_, v_tag_99_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_object* v___x_100_, lean_object* v___y_101_){
_start:
{
lean_object* v_res_102_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(v___x_100_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec(v___x_100_);
return v_res_102_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_103_; lean_object* v___f_104_; 
v___x_103_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef;
v___f_104_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_104_, 0, v___x_103_);
return v___f_104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; uint8_t v___x_133_; 
v___f_128_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_);
v___x_129_ = lean_box(0);
v___x_130_ = lean_box(2);
v___x_131_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_initFn___closed__10_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_));
v___x_132_ = 0;
v___x_133_ = 1;
return l_Lean_registerEnvExtension___redArg(v___f_128_, v___x_129_, v___x_130_, v___x_131_, v___x_132_, v___x_133_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_object* v_a_136_){
_start:
{
lean_object* v_res_137_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_();
v_res_137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_137_, 0, _res.v0);
}
return v_res_137_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(lean_object* v_s_138_, lean_object* v_as_139_, size_t v_i_140_, size_t v_stop_141_){
_start:
{
uint8_t v___x_142_; 
v___x_142_ = lean_usize_dec_eq(v_i_140_, v_stop_141_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; lean_object* v_isCandidate_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v___x_143_ = lean_array_uget_borrowed(v_as_139_, v_i_140_);
v_isCandidate_144_ = lean_ctor_get(v___x_143_, 0);
lean_inc_ref(v_isCandidate_144_);
lean_inc_ref(v_s_138_);
v___x_145_ = lean_apply_1(v_isCandidate_144_, v_s_138_);
v___x_146_ = lean_unbox(v___x_145_);
if (v___x_146_ == 0)
{
size_t v___x_147_; size_t v___x_148_; 
v___x_147_ = ((size_t)1ULL);
v___x_148_ = lean_usize_add(v_i_140_, v___x_147_);
v_i_140_ = v___x_148_;
goto _start;
}
else
{
uint8_t v___x_150_; 
lean_dec_ref(v_s_138_);
v___x_150_ = lean_unbox(v___x_145_);
return v___x_150_;
}
}
else
{
uint8_t v___x_151_; 
lean_dec_ref(v_s_138_);
v___x_151_ = 0;
return v___x_151_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0___boxed(lean_object* v_s_152_, lean_object* v_as_153_, lean_object* v_i_154_, lean_object* v_stop_155_){
_start:
{
size_t v_i_boxed_156_; size_t v_stop_boxed_157_; uint8_t v_res_158_; lean_object* v_r_159_; 
v_i_boxed_156_ = lean_unbox_usize(v_i_154_);
lean_dec(v_i_154_);
v_stop_boxed_157_ = lean_unbox_usize(v_stop_155_);
lean_dec(v_stop_155_);
v_res_158_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(v_s_152_, v_as_153_, v_i_boxed_156_, v_stop_boxed_157_);
lean_dec_ref(v_as_153_);
v_r_159_ = lean_box(v_res_158_);
return v_r_159_;
}
}
static lean_object* _init_l_Lean_isReservedNameCandidate___closed__0(void){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l_Array_instInhabited___redArg();
return v___x_160_;
}
}
LEAN_EXPORT uint8_t l_Lean_isReservedNameCandidate(lean_object* v_env_161_, lean_object* v_s_162_){
_start:
{
lean_object* v___x_163_; lean_object* v_asyncMode_164_; lean_object* v___x_165_; lean_object* v___x_166_; uint8_t v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; uint8_t v___x_171_; 
v___x_163_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt;
v_asyncMode_164_ = lean_ctor_get(v___x_163_, 2);
v___x_165_ = lean_obj_once(&l_Lean_isReservedNameCandidate___closed__0, &l_Lean_isReservedNameCandidate___closed__0_once, _init_l_Lean_isReservedNameCandidate___closed__0);
v___x_166_ = lean_box(0);
v___x_167_ = 0;
v___x_168_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_165_, v___x_163_, v_env_161_, v_asyncMode_164_, v___x_166_, v___x_167_);
v___x_169_ = lean_unsigned_to_nat(0u);
v___x_170_ = lean_array_get_size(v___x_168_);
v___x_171_ = lean_nat_dec_lt(v___x_169_, v___x_170_);
if (v___x_171_ == 0)
{
lean_dec(v___x_168_);
lean_dec_ref(v_s_162_);
return v___x_171_;
}
else
{
if (v___x_171_ == 0)
{
lean_dec(v___x_168_);
lean_dec_ref(v_s_162_);
return v___x_171_;
}
else
{
size_t v___x_172_; size_t v___x_173_; uint8_t v___x_174_; 
v___x_172_ = ((size_t)0ULL);
v___x_173_ = lean_usize_of_nat(v___x_170_);
v___x_174_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(v_s_162_, v___x_168_, v___x_172_, v___x_173_);
lean_dec(v___x_168_);
return v___x_174_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReservedNameCandidate___boxed(lean_object* v_env_175_, lean_object* v_s_176_){
_start:
{
uint8_t v_res_177_; lean_object* v_r_178_; 
v_res_177_ = l_Lean_isReservedNameCandidate(v_env_175_, v_s_176_);
lean_dec_ref(v_env_175_);
v_r_178_ = lean_box(v_res_177_);
return v_r_178_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(lean_object* v_str_179_, lean_object* v_env_180_, lean_object* v_name_181_, lean_object* v_as_182_, size_t v_i_183_, size_t v_stop_184_){
_start:
{
uint8_t v___x_189_; 
v___x_189_ = lean_usize_dec_eq(v_i_183_, v_stop_184_);
if (v___x_189_ == 0)
{
lean_object* v___x_190_; lean_object* v_isCandidate_191_; lean_object* v_isReserved_192_; lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_190_ = lean_array_uget_borrowed(v_as_182_, v_i_183_);
v_isCandidate_191_ = lean_ctor_get(v___x_190_, 0);
v_isReserved_192_ = lean_ctor_get(v___x_190_, 1);
lean_inc_ref(v_isCandidate_191_);
lean_inc_ref(v_str_179_);
v___x_193_ = lean_apply_1(v_isCandidate_191_, v_str_179_);
v___x_194_ = lean_unbox(v___x_193_);
if (v___x_194_ == 0)
{
goto v___jp_185_;
}
else
{
lean_object* v___x_195_; uint8_t v___x_196_; 
lean_inc_ref(v_isReserved_192_);
lean_inc(v_name_181_);
lean_inc_ref(v_env_180_);
v___x_195_ = lean_apply_2(v_isReserved_192_, v_env_180_, v_name_181_);
v___x_196_ = lean_unbox(v___x_195_);
if (v___x_196_ == 0)
{
goto v___jp_185_;
}
else
{
uint8_t v___x_197_; 
lean_dec_ref(v_str_179_);
v___x_197_ = lean_unbox(v___x_195_);
return v___x_197_;
}
}
}
else
{
uint8_t v___x_198_; 
lean_dec_ref(v_str_179_);
v___x_198_ = 0;
return v___x_198_;
}
v___jp_185_:
{
size_t v___x_186_; size_t v___x_187_; 
v___x_186_ = ((size_t)1ULL);
v___x_187_ = lean_usize_add(v_i_183_, v___x_186_);
v_i_183_ = v___x_187_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0___boxed(lean_object* v_str_199_, lean_object* v_env_200_, lean_object* v_name_201_, lean_object* v_as_202_, lean_object* v_i_203_, lean_object* v_stop_204_){
_start:
{
size_t v_i_boxed_205_; size_t v_stop_boxed_206_; uint8_t v_res_207_; lean_object* v_r_208_; 
v_i_boxed_205_ = lean_unbox_usize(v_i_203_);
lean_dec(v_i_203_);
v_stop_boxed_206_ = lean_unbox_usize(v_stop_204_);
lean_dec(v_stop_204_);
v_res_207_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(v_str_199_, v_env_200_, v_name_201_, v_as_202_, v_i_boxed_205_, v_stop_boxed_206_);
lean_dec_ref(v_as_202_);
lean_dec(v_name_201_);
lean_dec_ref(v_env_200_);
v_r_208_ = lean_box(v_res_207_);
return v_r_208_;
}
}
LEAN_EXPORT uint8_t lean_is_reserved_name(lean_object* v_env_209_, lean_object* v_name_210_){
_start:
{
if (lean_obj_tag(v_name_210_) == 1)
{
lean_object* v_str_211_; lean_object* v___x_212_; lean_object* v_asyncMode_213_; lean_object* v___x_214_; lean_object* v___x_215_; uint8_t v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v___x_220_; 
v_str_211_ = lean_ctor_get(v_name_210_, 1);
v___x_212_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt;
v_asyncMode_213_ = lean_ctor_get(v___x_212_, 2);
v___x_214_ = lean_obj_once(&l_Lean_isReservedNameCandidate___closed__0, &l_Lean_isReservedNameCandidate___closed__0_once, _init_l_Lean_isReservedNameCandidate___closed__0);
v___x_215_ = lean_box(0);
v___x_216_ = 0;
v___x_217_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_214_, v___x_212_, v_env_209_, v_asyncMode_213_, v___x_215_, v___x_216_);
v___x_218_ = lean_unsigned_to_nat(0u);
v___x_219_ = lean_array_get_size(v___x_217_);
v___x_220_ = lean_nat_dec_lt(v___x_218_, v___x_219_);
if (v___x_220_ == 0)
{
lean_dec(v___x_217_);
return v___x_220_;
}
else
{
if (v___x_220_ == 0)
{
lean_dec(v___x_217_);
return v___x_220_;
}
else
{
size_t v___x_221_; size_t v___x_222_; uint8_t v___x_223_; 
v___x_221_ = ((size_t)0ULL);
v___x_222_ = lean_usize_of_nat(v___x_219_);
lean_inc_ref(v_str_211_);
v___x_223_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(v_str_211_, v_env_209_, v_name_210_, v___x_217_, v___x_221_, v___x_222_);
lean_dec(v___x_217_);
return v___x_223_;
}
}
}
else
{
uint8_t v___x_224_; 
v___x_224_ = 0;
return v___x_224_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReservedName___boxed(lean_object* v_env_225_, lean_object* v_name_226_){
_start:
{
uint8_t v_res_227_; lean_object* v_r_228_; 
v_res_227_ = lean_is_reserved_name(v_env_225_, v_name_226_);
lean_dec(v_name_226_);
lean_dec_ref(v_env_225_);
v_r_228_ = lean_box(v_res_227_);
return v_r_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(lean_object* v_x_229_, lean_object* v_x_230_, lean_object* v_x_231_, lean_object* v_x_232_){
_start:
{
lean_object* v_ks_233_; lean_object* v_vs_234_; lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_258_; 
v_ks_233_ = lean_ctor_get(v_x_229_, 0);
v_vs_234_ = lean_ctor_get(v_x_229_, 1);
v_isSharedCheck_258_ = !lean_is_exclusive(v_x_229_);
if (v_isSharedCheck_258_ == 0)
{
v___x_236_ = v_x_229_;
v_isShared_237_ = v_isSharedCheck_258_;
goto v_resetjp_235_;
}
else
{
lean_inc(v_vs_234_);
lean_inc(v_ks_233_);
lean_dec(v_x_229_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_258_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_238_ = lean_array_get_size(v_ks_233_);
v___x_239_ = lean_nat_dec_lt(v_x_230_, v___x_238_);
if (v___x_239_ == 0)
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_243_; 
lean_dec(v_x_230_);
v___x_240_ = lean_array_push(v_ks_233_, v_x_231_);
v___x_241_ = lean_array_push(v_vs_234_, v_x_232_);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 1, v___x_241_);
lean_ctor_set(v___x_236_, 0, v___x_240_);
v___x_243_ = v___x_236_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v___x_240_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v___x_241_);
v___x_243_ = v_reuseFailAlloc_244_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
return v___x_243_;
}
}
else
{
lean_object* v_k_x27_245_; uint8_t v___x_246_; 
v_k_x27_245_ = lean_array_fget_borrowed(v_ks_233_, v_x_230_);
v___x_246_ = lean_name_eq(v_x_231_, v_k_x27_245_);
if (v___x_246_ == 0)
{
lean_object* v___x_248_; 
if (v_isShared_237_ == 0)
{
v___x_248_ = v___x_236_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_ks_233_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_vs_234_);
v___x_248_ = v_reuseFailAlloc_252_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = lean_unsigned_to_nat(1u);
v___x_250_ = lean_nat_add(v_x_230_, v___x_249_);
lean_dec(v_x_230_);
v_x_229_ = v___x_248_;
v_x_230_ = v___x_250_;
goto _start;
}
}
else
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_256_; 
v___x_253_ = lean_array_fset(v_ks_233_, v_x_230_, v_x_231_);
v___x_254_ = lean_array_fset(v_vs_234_, v_x_230_, v_x_232_);
lean_dec(v_x_230_);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 1, v___x_254_);
lean_ctor_set(v___x_236_, 0, v___x_253_);
v___x_256_ = v___x_236_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v___x_253_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v___x_254_);
v___x_256_ = v_reuseFailAlloc_257_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
return v___x_256_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(lean_object* v_n_259_, lean_object* v_k_260_, lean_object* v_v_261_){
_start:
{
lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_262_ = lean_unsigned_to_nat(0u);
v___x_263_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(v_n_259_, v___x_262_, v_k_260_, v_v_261_);
return v___x_263_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_264_; 
v___x_264_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(lean_object* v_x_265_, size_t v_x_266_, size_t v_x_267_, lean_object* v_x_268_, lean_object* v_x_269_){
_start:
{
if (lean_ptr_tag(v_x_265_) == 0)
{
lean_object* v_es_270_; size_t v___x_271_; size_t v___x_272_; lean_object* v_j_273_; lean_object* v___x_274_; uint8_t v___x_275_; 
v_es_270_ = lean_ctor_get(v_x_265_, 0);
v___x_271_ = ((size_t)31ULL);
v___x_272_ = lean_usize_land(v_x_266_, v___x_271_);
v_j_273_ = lean_usize_to_nat(v___x_272_);
v___x_274_ = lean_array_get_size(v_es_270_);
v___x_275_ = lean_nat_dec_lt(v_j_273_, v___x_274_);
if (v___x_275_ == 0)
{
lean_dec(v_j_273_);
lean_dec(v_x_269_);
lean_dec(v_x_268_);
return v_x_265_;
}
else
{
lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_315_; 
lean_inc_ref(v_es_270_);
v_isSharedCheck_315_ = !lean_is_exclusive(v_x_265_);
if (v_isSharedCheck_315_ == 0)
{
lean_object* v_unused_316_; 
v_unused_316_ = lean_ctor_get(v_x_265_, 0);
lean_dec(v_unused_316_);
v___x_277_ = v_x_265_;
v_isShared_278_ = v_isSharedCheck_315_;
goto v_resetjp_276_;
}
else
{
lean_dec(v_x_265_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_315_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v_xs_279_; lean_object* v_v_280_; lean_object* v___x_281_; lean_object* v_xs_x27_282_; lean_object* v___y_284_; 
v_xs_279_ = lean_ensure_exclusive_array(v_es_270_);
v_v_280_ = lean_array_fget_borrowed(v_xs_279_, v_j_273_);
v___x_281_ = lean_box(0);
v_xs_x27_282_ = lean_array_fset_exclusive_no_dec(v_xs_279_, v_j_273_, v___x_281_);
switch(lean_obj_tag(v_v_280_))
{
case 0:
{
lean_object* v_key_289_; lean_object* v_val_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_300_; 
v_key_289_ = lean_ctor_get(v_v_280_, 0);
v_val_290_ = lean_ctor_get(v_v_280_, 1);
v_isSharedCheck_300_ = !lean_is_exclusive(v_v_280_);
if (v_isSharedCheck_300_ == 0)
{
v___x_292_ = v_v_280_;
v_isShared_293_ = v_isSharedCheck_300_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_val_290_);
lean_inc(v_key_289_);
lean_dec(v_v_280_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_300_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
uint8_t v___x_294_; 
v___x_294_ = lean_name_eq(v_x_268_, v_key_289_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; lean_object* v___x_296_; 
lean_del_object(v___x_292_);
v___x_295_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_289_, v_val_290_, v_x_268_, v_x_269_);
v___x_296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
v___y_284_ = v___x_296_;
goto v___jp_283_;
}
else
{
lean_object* v___x_298_; 
lean_dec(v_val_290_);
lean_dec(v_key_289_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 1, v_x_269_);
lean_ctor_set(v___x_292_, 0, v_x_268_);
v___x_298_ = v___x_292_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_x_268_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_x_269_);
v___x_298_ = v_reuseFailAlloc_299_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
v___y_284_ = v___x_298_;
goto v___jp_283_;
}
}
}
}
case 1:
{
lean_object* v_node_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_313_; 
v_node_301_ = lean_ctor_get(v_v_280_, 0);
v_isSharedCheck_313_ = !lean_is_exclusive(v_v_280_);
if (v_isSharedCheck_313_ == 0)
{
v___x_303_ = v_v_280_;
v_isShared_304_ = v_isSharedCheck_313_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_node_301_);
lean_dec(v_v_280_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_313_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
size_t v___x_305_; size_t v___x_306_; size_t v___x_307_; size_t v___x_308_; lean_object* v___x_309_; lean_object* v___x_311_; 
v___x_305_ = ((size_t)5ULL);
v___x_306_ = lean_usize_shift_right(v_x_266_, v___x_305_);
v___x_307_ = ((size_t)1ULL);
v___x_308_ = lean_usize_add(v_x_267_, v___x_307_);
v___x_309_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_node_301_, v___x_306_, v___x_308_, v_x_268_, v_x_269_);
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 0, v___x_309_);
v___x_311_ = v___x_303_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v___x_309_);
v___x_311_ = v_reuseFailAlloc_312_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
v___y_284_ = v___x_311_;
goto v___jp_283_;
}
}
}
case 2:
{
lean_object* v___x_314_; 
v___x_314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_314_, 0, v_x_268_);
lean_ctor_set(v___x_314_, 1, v_x_269_);
v___y_284_ = v___x_314_;
goto v___jp_283_;
}
default: LEAN_UNREACHABLE();
}
v___jp_283_:
{
lean_object* v___x_285_; lean_object* v___x_287_; 
v___x_285_ = lean_array_fset(v_xs_x27_282_, v_j_273_, v___y_284_);
lean_dec(v_j_273_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 0, v___x_285_);
v___x_287_ = v___x_277_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v___x_285_);
v___x_287_ = v_reuseFailAlloc_288_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
return v___x_287_;
}
}
}
}
}
else
{
lean_object* v_ks_317_; lean_object* v_vs_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_336_; 
v_ks_317_ = lean_ctor_get(v_x_265_, 0);
v_vs_318_ = lean_ctor_get(v_x_265_, 1);
v_isSharedCheck_336_ = !lean_is_exclusive(v_x_265_);
if (v_isSharedCheck_336_ == 0)
{
v___x_320_ = v_x_265_;
v_isShared_321_ = v_isSharedCheck_336_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_vs_318_);
lean_inc(v_ks_317_);
lean_dec(v_x_265_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_336_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_323_; 
if (v_isShared_321_ == 0)
{
v___x_323_ = v___x_320_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_ks_317_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_vs_318_);
v___x_323_ = v_reuseFailAlloc_335_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
lean_object* v_newNode_324_; size_t v___x_325_; uint8_t v___x_326_; 
v_newNode_324_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(v___x_323_, v_x_268_, v_x_269_);
v___x_325_ = ((size_t)7ULL);
v___x_326_ = lean_usize_dec_le(v___x_325_, v_x_267_);
if (v___x_326_ == 0)
{
lean_object* v___x_327_; lean_object* v___x_328_; uint8_t v___x_329_; 
v___x_327_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_324_);
v___x_328_ = lean_unsigned_to_nat(4u);
v___x_329_ = lean_nat_dec_lt(v___x_327_, v___x_328_);
lean_dec(v___x_327_);
if (v___x_329_ == 0)
{
lean_object* v_ks_330_; lean_object* v_vs_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v_ks_330_ = lean_ctor_get(v_newNode_324_, 0);
lean_inc_ref(v_ks_330_);
v_vs_331_ = lean_ctor_get(v_newNode_324_, 1);
lean_inc_ref(v_vs_331_);
lean_dec_ref(v_newNode_324_);
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0);
v___x_334_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_x_267_, v_ks_330_, v_vs_331_, v___x_332_, v___x_333_);
lean_dec_ref(v_vs_331_);
lean_dec_ref(v_ks_330_);
return v___x_334_;
}
else
{
return v_newNode_324_;
}
}
else
{
return v_newNode_324_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(size_t v_depth_337_, lean_object* v_keys_338_, lean_object* v_vals_339_, lean_object* v_i_340_, lean_object* v_entries_341_){
_start:
{
lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_342_ = lean_array_get_size(v_keys_338_);
v___x_343_ = lean_nat_dec_lt(v_i_340_, v___x_342_);
if (v___x_343_ == 0)
{
lean_dec(v_i_340_);
return v_entries_341_;
}
else
{
lean_object* v_k_344_; lean_object* v_v_345_; uint64_t v___y_347_; 
v_k_344_ = lean_array_fget_borrowed(v_keys_338_, v_i_340_);
v_v_345_ = lean_array_fget_borrowed(v_vals_339_, v_i_340_);
if (lean_obj_tag(v_k_344_) == 0)
{
uint64_t v___x_358_; 
v___x_358_ = 1723ULL;
v___y_347_ = v___x_358_;
goto v___jp_346_;
}
else
{
uint64_t v_hash_359_; 
v_hash_359_ = lean_ctor_get_uint64(v_k_344_, sizeof(void*)*2);
v___y_347_ = v_hash_359_;
goto v___jp_346_;
}
v___jp_346_:
{
size_t v_h_348_; size_t v___x_349_; lean_object* v___x_350_; size_t v___x_351_; size_t v___x_352_; size_t v___x_353_; size_t v_h_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v_h_348_ = lean_uint64_to_usize(v___y_347_);
v___x_349_ = ((size_t)5ULL);
v___x_350_ = lean_unsigned_to_nat(1u);
v___x_351_ = ((size_t)1ULL);
v___x_352_ = lean_usize_sub(v_depth_337_, v___x_351_);
v___x_353_ = lean_usize_mul(v___x_349_, v___x_352_);
v_h_354_ = lean_usize_shift_right(v_h_348_, v___x_353_);
v___x_355_ = lean_nat_add(v_i_340_, v___x_350_);
lean_dec(v_i_340_);
lean_inc(v_v_345_);
lean_inc(v_k_344_);
v___x_356_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_entries_341_, v_h_354_, v_depth_337_, v_k_344_, v_v_345_);
v_i_340_ = v___x_355_;
v_entries_341_ = v___x_356_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_depth_360_, lean_object* v_keys_361_, lean_object* v_vals_362_, lean_object* v_i_363_, lean_object* v_entries_364_){
_start:
{
size_t v_depth_boxed_365_; lean_object* v_res_366_; 
v_depth_boxed_365_ = lean_unbox_usize(v_depth_360_);
lean_dec(v_depth_360_);
v_res_366_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_depth_boxed_365_, v_keys_361_, v_vals_362_, v_i_363_, v_entries_364_);
lean_dec_ref(v_vals_362_);
lean_dec_ref(v_keys_361_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_x_367_, lean_object* v_x_368_, lean_object* v_x_369_, lean_object* v_x_370_, lean_object* v_x_371_){
_start:
{
size_t v_x_1033__boxed_372_; size_t v_x_1034__boxed_373_; lean_object* v_res_374_; 
v_x_1033__boxed_372_ = lean_unbox_usize(v_x_368_);
lean_dec(v_x_368_);
v_x_1034__boxed_373_ = lean_unbox_usize(v_x_369_);
lean_dec(v_x_369_);
v_res_374_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_367_, v_x_1033__boxed_372_, v_x_1034__boxed_373_, v_x_370_, v_x_371_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(lean_object* v_x_375_, lean_object* v_x_376_, lean_object* v_x_377_){
_start:
{
uint64_t v___y_379_; 
if (lean_obj_tag(v_x_376_) == 0)
{
uint64_t v___x_383_; 
v___x_383_ = 1723ULL;
v___y_379_ = v___x_383_;
goto v___jp_378_;
}
else
{
uint64_t v_hash_384_; 
v_hash_384_ = lean_ctor_get_uint64(v_x_376_, sizeof(void*)*2);
v___y_379_ = v_hash_384_;
goto v___jp_378_;
}
v___jp_378_:
{
size_t v___x_380_; size_t v___x_381_; lean_object* v___x_382_; 
v___x_380_ = lean_uint64_to_usize(v___y_379_);
v___x_381_ = ((size_t)1ULL);
v___x_382_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_375_, v___x_380_, v___x_381_, v_x_376_, v_x_377_);
return v___x_382_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(lean_object* v_x_385_, lean_object* v_x_386_){
_start:
{
if (!lean_is_scalar(v_x_386_))
{
lean_object* v_key_387_; lean_object* v_value_388_; lean_object* v_tail_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_415_; 
v_key_387_ = lean_ctor_get(v_x_386_, 0);
v_value_388_ = lean_ctor_get(v_x_386_, 1);
v_tail_389_ = lean_ctor_get(v_x_386_, 2);
v_isSharedCheck_415_ = !lean_is_exclusive(v_x_386_);
if (v_isSharedCheck_415_ == 0)
{
v___x_391_ = v_x_386_;
v_isShared_392_ = v_isSharedCheck_415_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_tail_389_);
lean_inc(v_value_388_);
lean_inc(v_key_387_);
lean_dec(v_x_386_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_415_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_393_; uint64_t v___y_395_; 
v___x_393_ = lean_array_get_size(v_x_385_);
if (lean_obj_tag(v_key_387_) == 0)
{
uint64_t v___x_413_; 
v___x_413_ = 1723ULL;
v___y_395_ = v___x_413_;
goto v___jp_394_;
}
else
{
uint64_t v_hash_414_; 
v_hash_414_ = lean_ctor_get_uint64(v_key_387_, sizeof(void*)*2);
v___y_395_ = v_hash_414_;
goto v___jp_394_;
}
v___jp_394_:
{
uint64_t v___x_396_; uint64_t v___x_397_; uint64_t v_fold_398_; uint64_t v___x_399_; uint64_t v___x_400_; uint64_t v___x_401_; size_t v___x_402_; size_t v___x_403_; size_t v___x_404_; size_t v___x_405_; size_t v___x_406_; lean_object* v___x_407_; lean_object* v___x_409_; 
v___x_396_ = 32ULL;
v___x_397_ = lean_uint64_shift_right(v___y_395_, v___x_396_);
v_fold_398_ = lean_uint64_xor(v___y_395_, v___x_397_);
v___x_399_ = 16ULL;
v___x_400_ = lean_uint64_shift_right(v_fold_398_, v___x_399_);
v___x_401_ = lean_uint64_xor(v_fold_398_, v___x_400_);
v___x_402_ = lean_uint64_to_usize(v___x_401_);
v___x_403_ = lean_usize_of_nat(v___x_393_);
v___x_404_ = ((size_t)1ULL);
v___x_405_ = lean_usize_sub(v___x_403_, v___x_404_);
v___x_406_ = lean_usize_land(v___x_402_, v___x_405_);
v___x_407_ = lean_array_uget_borrowed(v_x_385_, v___x_406_);
lean_inc(v___x_407_);
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 2, v___x_407_);
v___x_409_ = v___x_391_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v_key_387_);
lean_ctor_set(v_reuseFailAlloc_412_, 1, v_value_388_);
lean_ctor_set(v_reuseFailAlloc_412_, 2, v___x_407_);
v___x_409_ = v_reuseFailAlloc_412_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
lean_object* v___x_410_; 
v___x_410_ = lean_array_uset(v_x_385_, v___x_406_, v___x_409_);
v_x_385_ = v___x_410_;
v_x_386_ = v_tail_389_;
goto _start;
}
}
}
}
else
{
return v_x_385_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(lean_object* v_i_416_, lean_object* v_source_417_, lean_object* v_target_418_){
_start:
{
lean_object* v___x_419_; uint8_t v___x_420_; 
v___x_419_ = lean_array_get_size(v_source_417_);
v___x_420_ = lean_nat_dec_lt(v_i_416_, v___x_419_);
if (v___x_420_ == 0)
{
lean_dec_ref(v_source_417_);
lean_dec(v_i_416_);
return v_target_418_;
}
else
{
lean_object* v_xs_421_; lean_object* v_es_422_; lean_object* v___x_423_; lean_object* v_source_424_; lean_object* v_target_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
v_xs_421_ = lean_ensure_exclusive_array(v_source_417_);
v_es_422_ = lean_array_fget_borrowed(v_xs_421_, v_i_416_);
v___x_423_ = lean_box(0);
v_source_424_ = lean_array_fset_exclusive_no_dec(v_xs_421_, v_i_416_, v___x_423_);
v_target_425_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(v_target_418_, v_es_422_);
v___x_426_ = lean_unsigned_to_nat(1u);
v___x_427_ = lean_nat_add(v_i_416_, v___x_426_);
lean_dec(v_i_416_);
v_i_416_ = v___x_427_;
v_source_417_ = v_source_424_;
v_target_418_ = v_target_425_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(lean_object* v_data_429_){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v_nbuckets_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_430_ = lean_array_get_size(v_data_429_);
v___x_431_ = lean_unsigned_to_nat(2u);
v_nbuckets_432_ = lean_nat_mul(v___x_430_, v___x_431_);
v___x_433_ = lean_unsigned_to_nat(0u);
v___x_434_ = lean_box(0);
v___x_435_ = lean_mk_array(v_nbuckets_432_, v___x_434_);
v___x_436_ = lean_array_propagate_mark(v_data_429_, v___x_435_);
v___x_437_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(v___x_433_, v_data_429_, v___x_436_);
return v___x_437_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(lean_object* v_a_438_, lean_object* v_x_439_){
_start:
{
if (!lean_is_scalar(v_x_439_))
{
lean_object* v_key_441_; lean_object* v_tail_442_; uint8_t v___x_443_; 
v_key_441_ = lean_ctor_get(v_x_439_, 0);
v_tail_442_ = lean_ctor_get(v_x_439_, 2);
v___x_443_ = lean_name_eq(v_key_441_, v_a_438_);
if (v___x_443_ == 0)
{
v_x_439_ = v_tail_442_;
goto _start;
}
else
{
return v___x_443_;
}
}
else
{
uint8_t v___x_440_; 
v___x_440_ = 0;
return v___x_440_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg___boxed(lean_object* v_a_445_, lean_object* v_x_446_){
_start:
{
uint8_t v_res_447_; lean_object* v_r_448_; 
v_res_447_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_445_, v_x_446_);
lean_dec(v_x_446_);
lean_dec(v_a_445_);
v_r_448_ = lean_box(v_res_447_);
return v_r_448_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(lean_object* v_a_449_, lean_object* v_b_450_, lean_object* v_x_451_){
_start:
{
if (!lean_is_scalar(v_x_451_))
{
lean_object* v_key_452_; lean_object* v_value_453_; lean_object* v_tail_454_; lean_object* v___x_456_; uint8_t v_isShared_457_; uint8_t v_isSharedCheck_466_; 
v_key_452_ = lean_ctor_get(v_x_451_, 0);
v_value_453_ = lean_ctor_get(v_x_451_, 1);
v_tail_454_ = lean_ctor_get(v_x_451_, 2);
v_isSharedCheck_466_ = !lean_is_exclusive(v_x_451_);
if (v_isSharedCheck_466_ == 0)
{
v___x_456_ = v_x_451_;
v_isShared_457_ = v_isSharedCheck_466_;
goto v_resetjp_455_;
}
else
{
lean_inc(v_tail_454_);
lean_inc(v_value_453_);
lean_inc(v_key_452_);
lean_dec(v_x_451_);
v___x_456_ = lean_box(0);
v_isShared_457_ = v_isSharedCheck_466_;
goto v_resetjp_455_;
}
v_resetjp_455_:
{
uint8_t v___x_458_; 
v___x_458_ = lean_name_eq(v_key_452_, v_a_449_);
if (v___x_458_ == 0)
{
lean_object* v___x_459_; lean_object* v___x_461_; 
v___x_459_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_449_, v_b_450_, v_tail_454_);
if (v_isShared_457_ == 0)
{
lean_ctor_set(v___x_456_, 2, v___x_459_);
v___x_461_ = v___x_456_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_key_452_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v_value_453_);
lean_ctor_set(v_reuseFailAlloc_462_, 2, v___x_459_);
v___x_461_ = v_reuseFailAlloc_462_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
return v___x_461_;
}
}
else
{
lean_object* v___x_464_; 
lean_dec(v_value_453_);
lean_dec(v_key_452_);
if (v_isShared_457_ == 0)
{
lean_ctor_set(v___x_456_, 1, v_b_450_);
lean_ctor_set(v___x_456_, 0, v_a_449_);
v___x_464_ = v___x_456_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v_a_449_);
lean_ctor_set(v_reuseFailAlloc_465_, 1, v_b_450_);
lean_ctor_set(v_reuseFailAlloc_465_, 2, v_tail_454_);
v___x_464_ = v_reuseFailAlloc_465_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
return v___x_464_;
}
}
}
}
else
{
lean_dec(v_b_450_);
lean_dec(v_a_449_);
return v_x_451_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(lean_object* v_m_467_, lean_object* v_a_468_, lean_object* v_b_469_){
_start:
{
lean_object* v_size_470_; lean_object* v_buckets_471_; lean_object* v___x_473_; uint8_t v_isShared_474_; uint8_t v_isSharedCheck_517_; 
v_size_470_ = lean_ctor_get(v_m_467_, 0);
v_buckets_471_ = lean_ctor_get(v_m_467_, 1);
v_isSharedCheck_517_ = !lean_is_exclusive(v_m_467_);
if (v_isSharedCheck_517_ == 0)
{
v___x_473_ = v_m_467_;
v_isShared_474_ = v_isSharedCheck_517_;
goto v_resetjp_472_;
}
else
{
lean_inc(v_buckets_471_);
lean_inc(v_size_470_);
lean_dec(v_m_467_);
v___x_473_ = lean_box(0);
v_isShared_474_ = v_isSharedCheck_517_;
goto v_resetjp_472_;
}
v_resetjp_472_:
{
lean_object* v___x_475_; uint64_t v___y_477_; 
v___x_475_ = lean_array_get_size(v_buckets_471_);
if (lean_obj_tag(v_a_468_) == 0)
{
uint64_t v___x_515_; 
v___x_515_ = 1723ULL;
v___y_477_ = v___x_515_;
goto v___jp_476_;
}
else
{
uint64_t v_hash_516_; 
v_hash_516_ = lean_ctor_get_uint64(v_a_468_, sizeof(void*)*2);
v___y_477_ = v_hash_516_;
goto v___jp_476_;
}
v___jp_476_:
{
uint64_t v___x_478_; uint64_t v___x_479_; uint64_t v_fold_480_; uint64_t v___x_481_; uint64_t v___x_482_; uint64_t v___x_483_; size_t v___x_484_; size_t v___x_485_; size_t v___x_486_; size_t v___x_487_; size_t v___x_488_; lean_object* v_bkt_489_; uint8_t v___x_490_; 
v___x_478_ = 32ULL;
v___x_479_ = lean_uint64_shift_right(v___y_477_, v___x_478_);
v_fold_480_ = lean_uint64_xor(v___y_477_, v___x_479_);
v___x_481_ = 16ULL;
v___x_482_ = lean_uint64_shift_right(v_fold_480_, v___x_481_);
v___x_483_ = lean_uint64_xor(v_fold_480_, v___x_482_);
v___x_484_ = lean_uint64_to_usize(v___x_483_);
v___x_485_ = lean_usize_of_nat(v___x_475_);
v___x_486_ = ((size_t)1ULL);
v___x_487_ = lean_usize_sub(v___x_485_, v___x_486_);
v___x_488_ = lean_usize_land(v___x_484_, v___x_487_);
v_bkt_489_ = lean_array_uget_borrowed(v_buckets_471_, v___x_488_);
v___x_490_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_468_, v_bkt_489_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; lean_object* v_size_x27_492_; lean_object* v___x_493_; lean_object* v_buckets_x27_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; 
v___x_491_ = lean_unsigned_to_nat(1u);
v_size_x27_492_ = lean_nat_add(v_size_470_, v___x_491_);
lean_dec(v_size_470_);
lean_inc(v_bkt_489_);
v___x_493_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_493_, 0, v_a_468_);
lean_ctor_set(v___x_493_, 1, v_b_469_);
lean_ctor_set(v___x_493_, 2, v_bkt_489_);
v_buckets_x27_494_ = lean_array_uset(v_buckets_471_, v___x_488_, v___x_493_);
v___x_495_ = lean_unsigned_to_nat(4u);
v___x_496_ = lean_nat_mul(v_size_x27_492_, v___x_495_);
v___x_497_ = lean_unsigned_to_nat(3u);
v___x_498_ = lean_nat_div(v___x_496_, v___x_497_);
lean_dec(v___x_496_);
v___x_499_ = lean_array_get_size(v_buckets_x27_494_);
v___x_500_ = lean_nat_dec_le(v___x_498_, v___x_499_);
lean_dec(v___x_498_);
if (v___x_500_ == 0)
{
lean_object* v_val_501_; lean_object* v___x_503_; 
v_val_501_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(v_buckets_x27_494_);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 1, v_val_501_);
lean_ctor_set(v___x_473_, 0, v_size_x27_492_);
v___x_503_ = v___x_473_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_size_x27_492_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v_val_501_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
else
{
lean_object* v___x_506_; 
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 1, v_buckets_x27_494_);
lean_ctor_set(v___x_473_, 0, v_size_x27_492_);
v___x_506_ = v___x_473_;
goto v_reusejp_505_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_size_x27_492_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v_buckets_x27_494_);
v___x_506_ = v_reuseFailAlloc_507_;
goto v_reusejp_505_;
}
v_reusejp_505_:
{
return v___x_506_;
}
}
}
else
{
lean_object* v___x_508_; lean_object* v_buckets_x27_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_513_; 
lean_inc(v_bkt_489_);
v___x_508_ = lean_box(0);
v_buckets_x27_509_ = lean_array_uset(v_buckets_471_, v___x_488_, v___x_508_);
v___x_510_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_468_, v_b_469_, v_bkt_489_);
v___x_511_ = lean_array_uset(v_buckets_x27_509_, v___x_488_, v___x_510_);
if (v_isShared_474_ == 0)
{
lean_ctor_set(v___x_473_, 1, v___x_511_);
v___x_513_ = v___x_473_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v_size_470_);
lean_ctor_set(v_reuseFailAlloc_514_, 1, v___x_511_);
v___x_513_ = v_reuseFailAlloc_514_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
return v___x_513_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(lean_object* v_x_518_, lean_object* v_x_519_, lean_object* v_x_520_){
_start:
{
uint8_t v_stage_u2081_521_; 
v_stage_u2081_521_ = lean_ctor_get_uint8(v_x_518_, sizeof(void*)*2);
if (v_stage_u2081_521_ == 0)
{
lean_object* v_map_u2081_522_; lean_object* v_map_u2082_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_531_; 
v_map_u2081_522_ = lean_ctor_get(v_x_518_, 0);
v_map_u2082_523_ = lean_ctor_get(v_x_518_, 1);
v_isSharedCheck_531_ = !lean_is_exclusive(v_x_518_);
if (v_isSharedCheck_531_ == 0)
{
v___x_525_ = v_x_518_;
v_isShared_526_ = v_isSharedCheck_531_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_map_u2082_523_);
lean_inc(v_map_u2081_522_);
lean_dec(v_x_518_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_531_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
lean_object* v___x_527_; lean_object* v___x_529_; 
v___x_527_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(v_map_u2082_523_, v_x_519_, v_x_520_);
if (v_isShared_526_ == 0)
{
lean_ctor_set(v___x_525_, 1, v___x_527_);
v___x_529_ = v___x_525_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_map_u2081_522_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v___x_527_);
lean_ctor_set_uint8(v_reuseFailAlloc_530_, sizeof(void*)*2, v_stage_u2081_521_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
else
{
lean_object* v_map_u2081_532_; lean_object* v_map_u2082_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_541_; 
v_map_u2081_532_ = lean_ctor_get(v_x_518_, 0);
v_map_u2082_533_ = lean_ctor_get(v_x_518_, 1);
v_isSharedCheck_541_ = !lean_is_exclusive(v_x_518_);
if (v_isSharedCheck_541_ == 0)
{
v___x_535_ = v_x_518_;
v_isShared_536_ = v_isSharedCheck_541_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_map_u2082_533_);
lean_inc(v_map_u2081_532_);
lean_dec(v_x_518_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_541_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___x_537_; lean_object* v___x_539_; 
v___x_537_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(v_map_u2081_532_, v_x_519_, v_x_520_);
if (v_isShared_536_ == 0)
{
lean_ctor_set(v___x_535_, 0, v___x_537_);
v___x_539_ = v___x_535_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___x_537_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v_map_u2082_533_);
lean_ctor_set_uint8(v_reuseFailAlloc_540_, sizeof(void*)*2, v_stage_u2081_521_);
v___x_539_ = v_reuseFailAlloc_540_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
return v___x_539_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(lean_object* v_a_542_, lean_object* v_x_543_){
_start:
{
if (!lean_is_scalar(v_x_543_))
{
lean_object* v_key_545_; lean_object* v_value_546_; lean_object* v_tail_547_; uint8_t v___x_548_; 
v_key_545_ = lean_ctor_get(v_x_543_, 0);
v_value_546_ = lean_ctor_get(v_x_543_, 1);
v_tail_547_ = lean_ctor_get(v_x_543_, 2);
v___x_548_ = lean_name_eq(v_key_545_, v_a_542_);
if (v___x_548_ == 0)
{
v_x_543_ = v_tail_547_;
goto _start;
}
else
{
lean_object* v___x_550_; 
lean_inc(v_value_546_);
v___x_550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_550_, 0, v_value_546_);
return v___x_550_;
}
}
else
{
lean_object* v___x_544_; 
v___x_544_ = lean_box(0);
return v___x_544_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_a_551_, lean_object* v_x_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_551_, v_x_552_);
lean_dec(v_x_552_);
lean_dec(v_a_551_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(lean_object* v_m_554_, lean_object* v_a_555_){
_start:
{
lean_object* v_buckets_556_; lean_object* v___x_557_; uint64_t v___y_559_; 
v_buckets_556_ = lean_ctor_get(v_m_554_, 1);
v___x_557_ = lean_array_get_size(v_buckets_556_);
if (lean_obj_tag(v_a_555_) == 0)
{
uint64_t v___x_573_; 
v___x_573_ = 1723ULL;
v___y_559_ = v___x_573_;
goto v___jp_558_;
}
else
{
uint64_t v_hash_574_; 
v_hash_574_ = lean_ctor_get_uint64(v_a_555_, sizeof(void*)*2);
v___y_559_ = v_hash_574_;
goto v___jp_558_;
}
v___jp_558_:
{
uint64_t v___x_560_; uint64_t v___x_561_; uint64_t v_fold_562_; uint64_t v___x_563_; uint64_t v___x_564_; uint64_t v___x_565_; size_t v___x_566_; size_t v___x_567_; size_t v___x_568_; size_t v___x_569_; size_t v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_560_ = 32ULL;
v___x_561_ = lean_uint64_shift_right(v___y_559_, v___x_560_);
v_fold_562_ = lean_uint64_xor(v___y_559_, v___x_561_);
v___x_563_ = 16ULL;
v___x_564_ = lean_uint64_shift_right(v_fold_562_, v___x_563_);
v___x_565_ = lean_uint64_xor(v_fold_562_, v___x_564_);
v___x_566_ = lean_uint64_to_usize(v___x_565_);
v___x_567_ = lean_usize_of_nat(v___x_557_);
v___x_568_ = ((size_t)1ULL);
v___x_569_ = lean_usize_sub(v___x_567_, v___x_568_);
v___x_570_ = lean_usize_land(v___x_566_, v___x_569_);
v___x_571_ = lean_array_uget_borrowed(v_buckets_556_, v___x_570_);
v___x_572_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_555_, v___x_571_);
return v___x_572_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg___boxed(lean_object* v_m_575_, lean_object* v_a_576_){
_start:
{
lean_object* v_res_577_; 
v_res_577_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_m_575_, v_a_576_);
lean_dec(v_a_576_);
lean_dec_ref(v_m_575_);
return v_res_577_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_keys_578_, lean_object* v_vals_579_, lean_object* v_k_580_, lean_object* v_miss_581_, size_t v_i_582_){
_start:
{
size_t v___x_583_; uint8_t v___x_584_; 
v___x_583_ = lean_array_size(v_keys_578_);
v___x_584_ = lean_usize_dec_lt(v_i_582_, v___x_583_);
if (v___x_584_ == 0)
{
lean_inc(v_miss_581_);
return v_miss_581_;
}
else
{
lean_object* v_key_585_; uint8_t v___x_586_; 
v_key_585_ = lean_array_uget_borrowed(v_keys_578_, v_i_582_);
v___x_586_ = lean_name_eq(v_k_580_, v_key_585_);
if (v___x_586_ == 0)
{
size_t v___x_587_; size_t v___x_588_; 
v___x_587_ = ((size_t)1ULL);
v___x_588_ = lean_usize_add(v_i_582_, v___x_587_);
v_i_582_ = v___x_588_;
goto _start;
}
else
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = lean_array_uget_borrowed(v_vals_579_, v_i_582_);
lean_inc(v___x_590_);
v___x_591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
return v___x_591_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_keys_592_, lean_object* v_vals_593_, lean_object* v_k_594_, lean_object* v_miss_595_, lean_object* v_i_596_){
_start:
{
size_t v_i_boxed_597_; lean_object* v_res_598_; 
v_i_boxed_597_ = lean_unbox_usize(v_i_596_);
lean_dec(v_i_596_);
v_res_598_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_592_, v_vals_593_, v_k_594_, v_miss_595_, v_i_boxed_597_);
lean_dec(v_miss_595_);
lean_dec(v_k_594_);
lean_dec_ref(v_vals_593_);
lean_dec_ref(v_keys_592_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(lean_object* v_x_599_, size_t v_x_600_, lean_object* v_x_601_){
_start:
{
if (lean_ptr_tag(v_x_599_) == 0)
{
lean_object* v_es_602_; lean_object* v___x_603_; size_t v___x_604_; size_t v___x_605_; lean_object* v_j_606_; lean_object* v___x_607_; 
v_es_602_ = lean_ctor_get(v_x_599_, 0);
v___x_603_ = lean_box(2);
v___x_604_ = ((size_t)31ULL);
v___x_605_ = lean_usize_land(v_x_600_, v___x_604_);
v_j_606_ = lean_usize_to_nat(v___x_605_);
v___x_607_ = lean_array_get_borrowed(v___x_603_, v_es_602_, v_j_606_);
lean_dec(v_j_606_);
switch(lean_obj_tag(v___x_607_))
{
case 0:
{
lean_object* v_key_608_; lean_object* v_val_609_; uint8_t v___x_610_; 
v_key_608_ = lean_ctor_get(v___x_607_, 0);
v_val_609_ = lean_ctor_get(v___x_607_, 1);
v___x_610_ = lean_name_eq(v_x_601_, v_key_608_);
if (v___x_610_ == 0)
{
lean_object* v___x_611_; 
v___x_611_ = lean_box(0);
return v___x_611_;
}
else
{
lean_object* v___x_612_; 
lean_inc(v_val_609_);
v___x_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_612_, 0, v_val_609_);
return v___x_612_;
}
}
case 1:
{
lean_object* v_node_613_; size_t v___x_614_; size_t v___x_615_; 
v_node_613_ = lean_ctor_get(v___x_607_, 0);
v___x_614_ = ((size_t)5ULL);
v___x_615_ = lean_usize_shift_right(v_x_600_, v___x_614_);
v_x_599_ = v_node_613_;
v_x_600_ = v___x_615_;
goto _start;
}
case 2:
{
lean_object* v___x_617_; 
v___x_617_ = lean_box(0);
return v___x_617_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_618_; lean_object* v_vs_619_; lean_object* v___x_620_; size_t v_i_621_; lean_object* v___x_622_; 
v_ks_618_ = lean_ctor_get(v_x_599_, 0);
v_vs_619_ = lean_ctor_get(v_x_599_, 1);
v___x_620_ = lean_box(0);
v_i_621_ = ((size_t)0ULL);
v___x_622_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_ks_618_, v_vs_619_, v_x_601_, v___x_620_, v_i_621_);
return v___x_622_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_623_, lean_object* v_x_624_, lean_object* v_x_625_){
_start:
{
size_t v_x_1539__boxed_626_; lean_object* v_res_627_; 
v_x_1539__boxed_626_ = lean_unbox_usize(v_x_624_);
lean_dec(v_x_624_);
v_res_627_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_623_, v_x_1539__boxed_626_, v_x_625_);
lean_dec(v_x_625_);
lean_dec_ref(v_x_623_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(lean_object* v_x_628_, lean_object* v_x_629_){
_start:
{
uint64_t v___y_631_; 
if (lean_obj_tag(v_x_629_) == 0)
{
uint64_t v___x_634_; 
v___x_634_ = 1723ULL;
v___y_631_ = v___x_634_;
goto v___jp_630_;
}
else
{
uint64_t v_hash_635_; 
v_hash_635_ = lean_ctor_get_uint64(v_x_629_, sizeof(void*)*2);
v___y_631_ = v_hash_635_;
goto v___jp_630_;
}
v___jp_630_:
{
size_t v___x_632_; lean_object* v___x_633_; 
v___x_632_ = lean_uint64_to_usize(v___y_631_);
v___x_633_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_628_, v___x_632_, v_x_629_);
return v___x_633_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg___boxed(lean_object* v_x_636_, lean_object* v_x_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_x_636_, v_x_637_);
lean_dec(v_x_637_);
lean_dec_ref(v_x_636_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(lean_object* v_x_639_, lean_object* v_x_640_){
_start:
{
uint8_t v_stage_u2081_641_; 
v_stage_u2081_641_ = lean_ctor_get_uint8(v_x_639_, sizeof(void*)*2);
if (v_stage_u2081_641_ == 0)
{
lean_object* v_map_u2081_642_; lean_object* v_map_u2082_643_; lean_object* v___x_644_; 
v_map_u2081_642_ = lean_ctor_get(v_x_639_, 0);
v_map_u2082_643_ = lean_ctor_get(v_x_639_, 1);
v___x_644_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_map_u2082_643_, v_x_640_);
if (!lean_is_scalar(v___x_644_))
{
return v___x_644_;
}
else
{
lean_object* v___x_645_; 
v___x_645_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_map_u2081_642_, v_x_640_);
return v___x_645_;
}
}
else
{
lean_object* v_map_u2081_646_; lean_object* v___x_647_; 
v_map_u2081_646_ = lean_ctor_get(v_x_639_, 0);
v___x_647_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_map_u2081_646_, v_x_640_);
return v___x_647_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg___boxed(lean_object* v_x_648_, lean_object* v_x_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_x_648_, v_x_649_);
lean_dec(v_x_649_);
lean_dec_ref(v_x_648_);
return v_res_650_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_addAliasEntry_spec__2(lean_object* v_a_651_, lean_object* v_x_652_){
_start:
{
if (!lean_is_scalar(v_x_652_))
{
lean_object* v_head_654_; lean_object* v_tail_655_; uint8_t v___x_656_; 
v_head_654_ = lean_ctor_get(v_x_652_, 0);
v_tail_655_ = lean_ctor_get(v_x_652_, 1);
v___x_656_ = lean_name_eq(v_a_651_, v_head_654_);
if (v___x_656_ == 0)
{
v_x_652_ = v_tail_655_;
goto _start;
}
else
{
return v___x_656_;
}
}
else
{
uint8_t v___x_653_; 
v___x_653_ = 0;
return v___x_653_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_addAliasEntry_spec__2___boxed(lean_object* v_a_658_, lean_object* v_x_659_){
_start:
{
uint8_t v_res_660_; lean_object* v_r_661_; 
v_res_660_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_a_658_, v_x_659_);
lean_dec(v_x_659_);
lean_dec(v_a_658_);
v_r_661_ = lean_box(v_res_660_);
return v_r_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAliasEntry(lean_object* v_s_662_, lean_object* v_e_663_){
_start:
{
lean_object* v_fst_664_; lean_object* v_snd_665_; lean_object* v___x_667_; uint8_t v_isShared_668_; uint8_t v_isSharedCheck_681_; 
v_fst_664_ = lean_ctor_get(v_e_663_, 0);
v_snd_665_ = lean_ctor_get(v_e_663_, 1);
v_isSharedCheck_681_ = !lean_is_exclusive(v_e_663_);
if (v_isSharedCheck_681_ == 0)
{
v___x_667_ = v_e_663_;
v_isShared_668_ = v_isSharedCheck_681_;
goto v_resetjp_666_;
}
else
{
lean_inc(v_snd_665_);
lean_inc(v_fst_664_);
lean_dec(v_e_663_);
v___x_667_ = lean_box(0);
v_isShared_668_ = v_isSharedCheck_681_;
goto v_resetjp_666_;
}
v_resetjp_666_:
{
lean_object* v___x_669_; 
v___x_669_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_s_662_, v_fst_664_);
if (!lean_is_scalar(v___x_669_))
{
lean_object* v_val_675_; uint8_t v___x_676_; 
v_val_675_ = lean_ctor_get(v___x_669_, 0);
lean_inc(v_val_675_);
lean_dec_ref_known(v___x_669_, 1);
v___x_676_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_snd_665_, v_val_675_);
if (v___x_676_ == 0)
{
lean_object* v___x_678_; 
if (v_isShared_668_ == 0)
{
lean_ctor_set_tag(v___x_667_, 1);
lean_ctor_set(v___x_667_, 1, v_val_675_);
lean_ctor_set(v___x_667_, 0, v_snd_665_);
v___x_678_ = v___x_667_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_snd_665_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_val_675_);
v___x_678_ = v_reuseFailAlloc_680_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
lean_object* v___x_679_; 
v___x_679_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_s_662_, v_fst_664_, v___x_678_);
return v___x_679_;
}
}
else
{
lean_dec(v_val_675_);
lean_del_object(v___x_667_);
lean_dec(v_snd_665_);
lean_dec(v_fst_664_);
return v_s_662_;
}
}
else
{
lean_object* v___x_670_; lean_object* v___x_672_; 
v___x_670_ = lean_box(0);
if (v_isShared_668_ == 0)
{
lean_ctor_set_tag(v___x_667_, 1);
lean_ctor_set(v___x_667_, 1, v___x_670_);
lean_ctor_set(v___x_667_, 0, v_snd_665_);
v___x_672_ = v___x_667_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_snd_665_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v___x_670_);
v___x_672_ = v_reuseFailAlloc_674_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
lean_object* v___x_673_; 
v___x_673_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_s_662_, v_fst_664_, v___x_672_);
return v___x_673_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0(lean_object* v_00_u03b2_682_, lean_object* v_x_683_, lean_object* v_x_684_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_x_683_, v_x_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___boxed(lean_object* v_00_u03b2_686_, lean_object* v_x_687_, lean_object* v_x_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0(v_00_u03b2_686_, v_x_687_, v_x_688_);
lean_dec(v_x_688_);
lean_dec_ref(v_x_687_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1(lean_object* v_00_u03b2_690_, lean_object* v_x_691_, lean_object* v_x_692_, lean_object* v_x_693_){
_start:
{
lean_object* v___x_694_; 
v___x_694_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_x_691_, v_x_692_, v_x_693_);
return v___x_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0(lean_object* v_00_u03b2_695_, lean_object* v_x_696_, lean_object* v_x_697_){
_start:
{
lean_object* v___x_698_; 
v___x_698_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_x_696_, v_x_697_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___boxed(lean_object* v_00_u03b2_699_, lean_object* v_x_700_, lean_object* v_x_701_){
_start:
{
lean_object* v_res_702_; 
v_res_702_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0(v_00_u03b2_699_, v_x_700_, v_x_701_);
lean_dec(v_x_701_);
lean_dec_ref(v_x_700_);
return v_res_702_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1(lean_object* v_00_u03b2_703_, lean_object* v_m_704_, lean_object* v_a_705_){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_m_704_, v_a_705_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___boxed(lean_object* v_00_u03b2_707_, lean_object* v_m_708_, lean_object* v_a_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1(v_00_u03b2_707_, v_m_708_, v_a_709_);
lean_dec(v_a_709_);
lean_dec_ref(v_m_708_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3(lean_object* v_00_u03b2_711_, lean_object* v_x_712_, lean_object* v_x_713_, lean_object* v_x_714_){
_start:
{
lean_object* v___x_715_; 
v___x_715_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(v_x_712_, v_x_713_, v_x_714_);
return v___x_715_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4(lean_object* v_00_u03b2_716_, lean_object* v_m_717_, lean_object* v_a_718_, lean_object* v_b_719_){
_start:
{
lean_object* v___x_720_; 
v___x_720_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(v_m_717_, v_a_718_, v_b_719_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_721_, lean_object* v_x_722_, size_t v_x_723_, lean_object* v_x_724_){
_start:
{
lean_object* v___x_725_; 
v___x_725_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_722_, v_x_723_, v_x_724_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_726_, lean_object* v_x_727_, lean_object* v_x_728_, lean_object* v_x_729_){
_start:
{
size_t v_x_1704__boxed_730_; lean_object* v_res_731_; 
v_x_1704__boxed_730_ = lean_unbox_usize(v_x_728_);
lean_dec(v_x_728_);
v_res_731_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1(v_00_u03b2_726_, v_x_727_, v_x_1704__boxed_730_, v_x_729_);
lean_dec(v_x_729_);
lean_dec_ref(v_x_727_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_732_, lean_object* v_a_733_, lean_object* v_x_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_733_, v_x_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_736_, lean_object* v_a_737_, lean_object* v_x_738_){
_start:
{
lean_object* v_res_739_; 
v_res_739_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3(v_00_u03b2_736_, v_a_737_, v_x_738_);
lean_dec(v_x_738_);
lean_dec(v_a_737_);
return v_res_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_740_, lean_object* v_x_741_, size_t v_x_742_, size_t v_x_743_, lean_object* v_x_744_, lean_object* v_x_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_741_, v_x_742_, v_x_743_, v_x_744_, v_x_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_747_, lean_object* v_x_748_, lean_object* v_x_749_, lean_object* v_x_750_, lean_object* v_x_751_, lean_object* v_x_752_){
_start:
{
size_t v_x_1720__boxed_753_; size_t v_x_1721__boxed_754_; lean_object* v_res_755_; 
v_x_1720__boxed_753_ = lean_unbox_usize(v_x_749_);
lean_dec(v_x_749_);
v_x_1721__boxed_754_ = lean_unbox_usize(v_x_750_);
lean_dec(v_x_750_);
v_res_755_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6(v_00_u03b2_747_, v_x_748_, v_x_1720__boxed_753_, v_x_1721__boxed_754_, v_x_751_, v_x_752_);
return v_res_755_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8(lean_object* v_00_u03b2_756_, lean_object* v_a_757_, lean_object* v_x_758_){
_start:
{
uint8_t v___x_759_; 
v___x_759_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_757_, v_x_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___boxed(lean_object* v_00_u03b2_760_, lean_object* v_a_761_, lean_object* v_x_762_){
_start:
{
uint8_t v_res_763_; lean_object* v_r_764_; 
v_res_763_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8(v_00_u03b2_760_, v_a_761_, v_x_762_);
lean_dec(v_x_762_);
lean_dec(v_a_761_);
v_r_764_ = lean_box(v_res_763_);
return v_r_764_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9(lean_object* v_00_u03b2_765_, lean_object* v_data_766_){
_start:
{
lean_object* v___x_767_; 
v___x_767_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(v_data_766_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10(lean_object* v_00_u03b2_768_, lean_object* v_a_769_, lean_object* v_b_770_, lean_object* v_x_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_769_, v_b_770_, v_x_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_773_, lean_object* v_keys_774_, lean_object* v_vals_775_, lean_object* v_heq_776_, lean_object* v_k_777_, lean_object* v_miss_778_, size_t v_i_779_){
_start:
{
lean_object* v___x_780_; 
v___x_780_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_774_, v_vals_775_, v_k_777_, v_miss_778_, v_i_779_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b2_781_, lean_object* v_keys_782_, lean_object* v_vals_783_, lean_object* v_heq_784_, lean_object* v_k_785_, lean_object* v_miss_786_, lean_object* v_i_787_){
_start:
{
size_t v_i_boxed_788_; lean_object* v_res_789_; 
v_i_boxed_788_ = lean_unbox_usize(v_i_787_);
lean_dec(v_i_787_);
v_res_789_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(v_00_u03b2_781_, v_keys_782_, v_vals_783_, v_heq_784_, v_k_785_, v_miss_786_, v_i_boxed_788_);
lean_dec(v_miss_786_);
lean_dec(v_k_785_);
lean_dec_ref(v_vals_783_);
lean_dec_ref(v_keys_782_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9(lean_object* v_00_u03b2_790_, lean_object* v_n_791_, lean_object* v_k_792_, lean_object* v_v_793_){
_start:
{
lean_object* v___x_794_; 
v___x_794_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(v_n_791_, v_k_792_, v_v_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_795_, size_t v_depth_796_, lean_object* v_keys_797_, lean_object* v_vals_798_, lean_object* v_heq_799_, lean_object* v_i_800_, lean_object* v_entries_801_){
_start:
{
lean_object* v___x_802_; 
v___x_802_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_depth_796_, v_keys_797_, v_vals_798_, v_i_800_, v_entries_801_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_803_, lean_object* v_depth_804_, lean_object* v_keys_805_, lean_object* v_vals_806_, lean_object* v_heq_807_, lean_object* v_i_808_, lean_object* v_entries_809_){
_start:
{
size_t v_depth_boxed_810_; lean_object* v_res_811_; 
v_depth_boxed_810_ = lean_unbox_usize(v_depth_804_);
lean_dec(v_depth_804_);
v_res_811_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10(v_00_u03b2_803_, v_depth_boxed_810_, v_keys_805_, v_vals_806_, v_heq_807_, v_i_808_, v_entries_809_);
lean_dec_ref(v_vals_806_);
lean_dec_ref(v_keys_805_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14(lean_object* v_00_u03b2_812_, lean_object* v_i_813_, lean_object* v_source_814_, lean_object* v_target_815_){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(v_i_813_, v_source_814_, v_target_815_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_817_, lean_object* v_x_818_, lean_object* v_x_819_, lean_object* v_x_820_, lean_object* v_x_821_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(v_x_818_, v_x_819_, v_x_820_, v_x_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16(lean_object* v_00_u03b2_823_, lean_object* v_x_824_, lean_object* v_x_825_){
_start:
{
lean_object* v___x_826_; 
v___x_826_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(v_x_824_, v_x_825_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(lean_object* v_m_827_){
_start:
{
uint8_t v_stage_u2081_828_; 
v_stage_u2081_828_ = lean_ctor_get_uint8(v_m_827_, sizeof(void*)*2);
if (v_stage_u2081_828_ == 0)
{
return v_m_827_;
}
else
{
lean_object* v_map_u2081_829_; lean_object* v_map_u2082_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_838_; 
v_map_u2081_829_ = lean_ctor_get(v_m_827_, 0);
v_map_u2082_830_ = lean_ctor_get(v_m_827_, 1);
v_isSharedCheck_838_ = !lean_is_exclusive(v_m_827_);
if (v_isSharedCheck_838_ == 0)
{
v___x_832_ = v_m_827_;
v_isShared_833_ = v_isSharedCheck_838_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_map_u2082_830_);
lean_inc(v_map_u2081_829_);
lean_dec(v_m_827_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_838_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
uint8_t v___x_834_; lean_object* v___x_836_; 
v___x_834_ = 0;
if (v_isShared_833_ == 0)
{
v___x_836_ = v___x_832_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v_map_u2081_829_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_map_u2082_830_);
v___x_836_ = v_reuseFailAlloc_837_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
lean_ctor_set_uint8(v___x_836_, sizeof(void*)*2, v___x_834_);
return v___x_836_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b2_839_, lean_object* v_m_840_){
_start:
{
lean_object* v___x_841_; 
v___x_841_ = l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(v_m_840_);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object* v_es_842_){
_start:
{
lean_object* v___x_843_; 
v___x_843_ = lean_array_mk(v_es_842_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_as_844_, size_t v_i_845_, size_t v_stop_846_, lean_object* v_b_847_){
_start:
{
uint8_t v___x_848_; 
v___x_848_ = lean_usize_dec_eq(v_i_845_, v_stop_846_);
if (v___x_848_ == 0)
{
lean_object* v___x_849_; lean_object* v___x_850_; size_t v___x_851_; size_t v___x_852_; 
v___x_849_ = lean_array_uget_borrowed(v_as_844_, v_i_845_);
lean_inc(v___x_849_);
v___x_850_ = l_Lean_addAliasEntry(v_b_847_, v___x_849_);
v___x_851_ = ((size_t)1ULL);
v___x_852_ = lean_usize_add(v_i_845_, v___x_851_);
v_i_845_ = v___x_852_;
v_b_847_ = v___x_850_;
goto _start;
}
else
{
return v_b_847_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_as_854_, lean_object* v_i_855_, lean_object* v_stop_856_, lean_object* v_b_857_){
_start:
{
size_t v_i_boxed_858_; size_t v_stop_boxed_859_; lean_object* v_res_860_; 
v_i_boxed_858_ = lean_unbox_usize(v_i_855_);
lean_dec(v_i_855_);
v_stop_boxed_859_ = lean_unbox_usize(v_stop_856_);
lean_dec(v_stop_856_);
v_res_860_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(v_as_854_, v_i_boxed_858_, v_stop_boxed_859_, v_b_857_);
lean_dec_ref(v_as_854_);
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(lean_object* v_as_861_, size_t v_i_862_, size_t v_stop_863_, lean_object* v_b_864_){
_start:
{
lean_object* v___y_866_; uint8_t v___x_870_; 
v___x_870_ = lean_usize_dec_eq(v_i_862_, v_stop_863_);
if (v___x_870_ == 0)
{
lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; uint8_t v___x_874_; 
v___x_871_ = lean_array_uget_borrowed(v_as_861_, v_i_862_);
v___x_872_ = lean_unsigned_to_nat(0u);
v___x_873_ = lean_array_get_size(v___x_871_);
v___x_874_ = lean_nat_dec_lt(v___x_872_, v___x_873_);
if (v___x_874_ == 0)
{
v___y_866_ = v_b_864_;
goto v___jp_865_;
}
else
{
size_t v___x_875_; size_t v___x_876_; lean_object* v___x_877_; 
v___x_875_ = ((size_t)0ULL);
v___x_876_ = lean_usize_of_nat(v___x_873_);
v___x_877_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(v___x_871_, v___x_875_, v___x_876_, v_b_864_);
v___y_866_ = v___x_877_;
goto v___jp_865_;
}
}
else
{
return v_b_864_;
}
v___jp_865_:
{
size_t v___x_867_; size_t v___x_868_; 
v___x_867_ = ((size_t)1ULL);
v___x_868_ = lean_usize_add(v_i_862_, v___x_867_);
v_i_862_ = v___x_868_;
v_b_864_ = v___y_866_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object* v_as_878_, lean_object* v_i_879_, lean_object* v_stop_880_, lean_object* v_b_881_){
_start:
{
size_t v_i_boxed_882_; size_t v_stop_boxed_883_; lean_object* v_res_884_; 
v_i_boxed_882_ = lean_unbox_usize(v_i_879_);
lean_dec(v_i_879_);
v_stop_boxed_883_ = lean_unbox_usize(v_stop_880_);
lean_dec(v_stop_880_);
v_res_884_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(v_as_878_, v_i_boxed_882_, v_stop_boxed_883_, v_b_881_);
lean_dec_ref(v_as_878_);
return v_res_884_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(lean_object* v_initState_885_, lean_object* v_as_886_){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v___x_889_; 
v___x_887_ = lean_unsigned_to_nat(0u);
v___x_888_ = lean_array_get_size(v_as_886_);
v___x_889_ = lean_nat_dec_lt(v___x_887_, v___x_888_);
if (v___x_889_ == 0)
{
return v_initState_885_;
}
else
{
size_t v___x_890_; size_t v___x_891_; lean_object* v___x_892_; 
v___x_890_ = ((size_t)0ULL);
v___x_891_ = lean_usize_of_nat(v___x_888_);
v___x_892_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(v_as_886_, v___x_890_, v___x_891_, v_initState_885_);
return v___x_892_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0___boxed(lean_object* v_initState_893_, lean_object* v_as_894_){
_start:
{
lean_object* v_res_895_; 
v_res_895_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(v_initState_893_, v_as_894_);
lean_dec_ref(v_as_894_);
return v_res_895_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; 
v___x_896_ = lean_box(0);
v___x_897_ = lean_unsigned_to_nat(16u);
v___x_898_ = lean_mk_array(v___x_897_, v___x_896_);
return v___x_898_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; 
v___x_899_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_900_ = lean_unsigned_to_nat(0u);
v___x_901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_901_, 0, v___x_900_);
lean_ctor_set(v___x_901_, 1, v___x_899_);
return v___x_901_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_902_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; 
v___x_903_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_904_, 0, v___x_903_);
return v___x_904_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_905_; lean_object* v___x_906_; uint8_t v___x_907_; lean_object* v___x_908_; 
v___x_905_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_906_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_907_ = 1;
v___x_908_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_908_, 0, v___x_906_);
lean_ctor_set(v___x_908_, 1, v___x_905_);
lean_ctor_set_uint8(v___x_908_, sizeof(void*)*2, v___x_907_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object* v_es_909_){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; 
v___x_910_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_911_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(v___x_910_, v_es_909_);
v___x_912_ = l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(v___x_911_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object* v_es_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(v_es_913_);
lean_dec_ref(v_es_913_);
return v_res_914_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_931_; 
v___x_931_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_));
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_931_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object* v_a_934_){
_start:
{
lean_object* v_res_935_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_();
v_res_935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_935_, 0, _res.v0);
}
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAlias___lam__0(lean_object* v_addEntryFn_936_, lean_object* v___x_937_, lean_object* v_s_938_){
_start:
{
lean_object* v_importedEntries_939_; lean_object* v_state_940_; lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_948_; 
v_importedEntries_939_ = lean_ctor_get(v_s_938_, 0);
v_state_940_ = lean_ctor_get(v_s_938_, 1);
v_isSharedCheck_948_ = !lean_is_exclusive(v_s_938_);
if (v_isSharedCheck_948_ == 0)
{
v___x_942_ = v_s_938_;
v_isShared_943_ = v_isSharedCheck_948_;
goto v_resetjp_941_;
}
else
{
lean_inc(v_state_940_);
lean_inc(v_importedEntries_939_);
lean_dec(v_s_938_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_948_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v_state_944_; lean_object* v___x_946_; 
v_state_944_ = lean_apply_2(v_addEntryFn_936_, v_state_940_, v___x_937_);
if (v_isShared_943_ == 0)
{
lean_ctor_set(v___x_942_, 1, v_state_944_);
v___x_946_ = v___x_942_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v_importedEntries_939_);
lean_ctor_set(v_reuseFailAlloc_947_, 1, v_state_944_);
v___x_946_ = v_reuseFailAlloc_947_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
return v___x_946_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addAlias(lean_object* v_env_949_, lean_object* v_a_950_, lean_object* v_e_951_){
_start:
{
lean_object* v___x_952_; lean_object* v_toEnvExtension_953_; lean_object* v_addEntryFn_954_; lean_object* v_asyncMode_955_; uint8_t v_logWrites_956_; lean_object* v___x_957_; lean_object* v___f_958_; lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_952_ = l_Lean_aliasExtension;
v_toEnvExtension_953_ = lean_ctor_get(v___x_952_, 0);
v_addEntryFn_954_ = lean_ctor_get(v___x_952_, 3);
v_asyncMode_955_ = lean_ctor_get(v_toEnvExtension_953_, 2);
v_logWrites_956_ = lean_ctor_get_uint8(v_toEnvExtension_953_, sizeof(void*)*6);
v___x_957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_957_, 0, v_a_950_);
lean_ctor_set(v___x_957_, 1, v_e_951_);
lean_inc(v_addEntryFn_954_);
v___f_958_ = lean_alloc_closure((void*)(l_Lean_addAlias___lam__0), 3, 2);
lean_closure_set(v___f_958_, 0, v_addEntryFn_954_);
lean_closure_set(v___f_958_, 1, v___x_957_);
v___x_959_ = lean_box(0);
v___x_960_ = 1;
if (v_logWrites_956_ == 0)
{
lean_object* v___x_961_; 
lean_inc_ref(v_toEnvExtension_953_);
v___x_961_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_953_, v_env_949_, v___f_958_, v_asyncMode_955_, v___x_959_, v___x_960_);
return v___x_961_;
}
else
{
lean_object* v___x_962_; lean_object* v___x_963_; 
lean_inc_ref_n(v_toEnvExtension_953_, 2);
v___x_962_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_953_, v_env_949_);
lean_dec_ref(v_env_949_);
v___x_963_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_953_, v___x_962_, v___f_958_, v_asyncMode_955_, v___x_959_, v___x_960_);
return v___x_963_;
}
}
}
static lean_object* _init_l_Lean_getAliasState___closed__0(void){
_start:
{
lean_object* v___x_964_; 
v___x_964_ = l_Lean_SMap_instInhabited___redArg();
return v___x_964_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__1(void){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; 
v___x_965_ = lean_obj_once(&l_Lean_getAliasState___closed__0, &l_Lean_getAliasState___closed__0_once, _init_l_Lean_getAliasState___closed__0);
v___x_966_ = lean_thunk_pure(v___x_965_);
return v___x_966_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__2(void){
_start:
{
lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_967_ = lean_obj_once(&l_Lean_getAliasState___closed__1, &l_Lean_getAliasState___closed__1_once, _init_l_Lean_getAliasState___closed__1);
v___x_968_ = lean_box(0);
v___x_969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_969_, 0, v___x_968_);
lean_ctor_set(v___x_969_, 1, v___x_967_);
return v___x_969_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__3(void){
_start:
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = lean_obj_once(&l_Lean_getAliasState___closed__2, &l_Lean_getAliasState___closed__2_once, _init_l_Lean_getAliasState___closed__2);
v___x_971_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliasState(lean_object* v_env_972_){
_start:
{
lean_object* v___x_973_; lean_object* v_toEnvExtension_974_; lean_object* v_asyncMode_975_; lean_object* v___x_976_; uint8_t v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v_state_980_; lean_object* v_snd_981_; lean_object* v___x_982_; 
v___x_973_ = l_Lean_aliasExtension;
v_toEnvExtension_974_ = lean_ctor_get(v___x_973_, 0);
v_asyncMode_975_ = lean_ctor_get(v_toEnvExtension_974_, 2);
v___x_976_ = lean_box(0);
v___x_977_ = 0;
v___x_978_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_979_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_978_, v_toEnvExtension_974_, v_env_972_, v_asyncMode_975_, v___x_976_, v___x_977_);
v_state_980_ = lean_ctor_get(v___x_979_, 1);
lean_inc(v_state_980_);
lean_dec(v___x_979_);
v_snd_981_ = lean_ctor_get(v_state_980_, 1);
lean_inc(v_snd_981_);
lean_dec(v_state_980_);
v___x_982_ = lean_thunk_get_own(v_snd_981_);
lean_dec(v_snd_981_);
return v___x_982_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliasState___boxed(lean_object* v_env_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l_Lean_getAliasState(v_env_983_);
lean_dec_ref(v_env_983_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0(lean_object* v_env_985_, uint8_t v_skipProtected_986_, lean_object* v_a_987_, lean_object* v_a_988_){
_start:
{
if (!lean_is_scalar(v_a_987_))
{
lean_object* v_head_990_; lean_object* v_tail_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1002_; 
v_head_990_ = lean_ctor_get(v_a_987_, 0);
v_tail_991_ = lean_ctor_get(v_a_987_, 1);
v_isSharedCheck_1002_ = !lean_is_exclusive(v_a_987_);
if (v_isSharedCheck_1002_ == 0)
{
v___x_993_ = v_a_987_;
v_isShared_994_ = v_isSharedCheck_1002_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_tail_991_);
lean_inc(v_head_990_);
lean_dec(v_a_987_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1002_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
uint8_t v___x_995_; 
lean_inc(v_head_990_);
v___x_995_ = l_Lean_isProtected(v_env_985_, v_head_990_);
if (v___x_995_ == 0)
{
if (v_skipProtected_986_ == 0)
{
lean_del_object(v___x_993_);
lean_dec(v_head_990_);
v_a_987_ = v_tail_991_;
goto _start;
}
else
{
lean_object* v___x_998_; 
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v_a_988_);
v___x_998_ = v___x_993_;
goto v_reusejp_997_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v_head_990_);
lean_ctor_set(v_reuseFailAlloc_1000_, 1, v_a_988_);
v___x_998_ = v_reuseFailAlloc_1000_;
goto v_reusejp_997_;
}
v_reusejp_997_:
{
v_a_987_ = v_tail_991_;
v_a_988_ = v___x_998_;
goto _start;
}
}
}
else
{
lean_del_object(v___x_993_);
lean_dec(v_head_990_);
v_a_987_ = v_tail_991_;
goto _start;
}
}
}
else
{
lean_object* v___x_989_; 
v___x_989_ = l_List_reverse___redArg(v_a_988_);
return v___x_989_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0___boxed(lean_object* v_env_1003_, lean_object* v_skipProtected_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_){
_start:
{
uint8_t v_skipProtected_boxed_1007_; lean_object* v_res_1008_; 
v_skipProtected_boxed_1007_ = lean_unbox(v_skipProtected_1004_);
v_res_1008_ = l_List_filterTR_loop___at___00Lean_getAliases_spec__0(v_env_1003_, v_skipProtected_boxed_1007_, v_a_1005_, v_a_1006_);
lean_dec_ref(v_env_1003_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliases(lean_object* v_env_1009_, lean_object* v_a_1010_, uint8_t v_skipProtected_1011_){
_start:
{
lean_object* v___x_1012_; lean_object* v_toEnvExtension_1013_; lean_object* v_asyncMode_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; uint8_t v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v_state_1020_; lean_object* v_snd_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1012_ = l_Lean_aliasExtension;
v_toEnvExtension_1013_ = lean_ctor_get(v___x_1012_, 0);
v_asyncMode_1014_ = lean_ctor_get(v_toEnvExtension_1013_, 2);
v___x_1015_ = lean_box(0);
v___x_1016_ = lean_box(0);
v___x_1017_ = 0;
v___x_1018_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_1019_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1018_, v_toEnvExtension_1013_, v_env_1009_, v_asyncMode_1014_, v___x_1015_, v___x_1017_);
v_state_1020_ = lean_ctor_get(v___x_1019_, 1);
lean_inc(v_state_1020_);
lean_dec(v___x_1019_);
v_snd_1021_ = lean_ctor_get(v_state_1020_, 1);
lean_inc(v_snd_1021_);
lean_dec(v_state_1020_);
v___x_1022_ = lean_thunk_get_own(v_snd_1021_);
lean_dec(v_snd_1021_);
v___x_1023_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v___x_1022_, v_a_1010_);
lean_dec(v___x_1022_);
if (!lean_is_scalar(v___x_1023_))
{
if (v_skipProtected_1011_ == 0)
{
lean_object* v_val_1024_; 
v_val_1024_ = lean_ctor_get(v___x_1023_, 0);
lean_inc(v_val_1024_);
lean_dec_ref_known(v___x_1023_, 1);
return v_val_1024_;
}
else
{
lean_object* v_val_1025_; lean_object* v___x_1026_; 
v_val_1025_ = lean_ctor_get(v___x_1023_, 0);
lean_inc(v_val_1025_);
lean_dec_ref_known(v___x_1023_, 1);
v___x_1026_ = l_List_filterTR_loop___at___00Lean_getAliases_spec__0(v_env_1009_, v_skipProtected_1011_, v_val_1025_, v___x_1016_);
return v___x_1026_;
}
}
else
{
return v___x_1016_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAliases___boxed(lean_object* v_env_1027_, lean_object* v_a_1028_, lean_object* v_skipProtected_1029_){
_start:
{
uint8_t v_skipProtected_boxed_1030_; lean_object* v_res_1031_; 
v_skipProtected_boxed_1030_ = lean_unbox(v_skipProtected_1029_);
v_res_1031_ = l_Lean_getAliases(v_env_1027_, v_a_1028_, v_skipProtected_boxed_1030_);
lean_dec(v_a_1028_);
lean_dec_ref(v_env_1027_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0(lean_object* v_e_1032_, lean_object* v_as_1033_, lean_object* v_a_1034_, lean_object* v_es_1035_){
_start:
{
uint8_t v___x_1036_; 
v___x_1036_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_e_1032_, v_es_1035_);
if (v___x_1036_ == 0)
{
lean_dec(v_a_1034_);
return v_as_1033_;
}
else
{
lean_object* v___x_1037_; 
v___x_1037_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1037_, 0, v_a_1034_);
lean_ctor_set(v___x_1037_, 1, v_as_1033_);
return v___x_1037_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0___boxed(lean_object* v_e_1038_, lean_object* v_as_1039_, lean_object* v_a_1040_, lean_object* v_es_1041_){
_start:
{
lean_object* v_res_1042_; 
v_res_1042_ = l_Lean_getRevAliases___lam__0(v_e_1038_, v_as_1039_, v_a_1040_, v_es_1041_);
lean_dec(v_es_1041_);
lean_dec(v_e_1038_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(lean_object* v_f_1043_, lean_object* v_keys_1044_, lean_object* v_vals_1045_, lean_object* v_i_1046_, lean_object* v_acc_1047_){
_start:
{
lean_object* v___x_1048_; uint8_t v___x_1049_; 
v___x_1048_ = lean_array_get_size(v_keys_1044_);
v___x_1049_ = lean_nat_dec_lt(v_i_1046_, v___x_1048_);
if (v___x_1049_ == 0)
{
lean_dec(v_i_1046_);
lean_dec(v_f_1043_);
return v_acc_1047_;
}
else
{
lean_object* v_k_1050_; lean_object* v_v_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; 
v_k_1050_ = lean_array_fget_borrowed(v_keys_1044_, v_i_1046_);
v_v_1051_ = lean_array_fget_borrowed(v_vals_1045_, v_i_1046_);
lean_inc(v_f_1043_);
lean_inc(v_v_1051_);
lean_inc(v_k_1050_);
v___x_1052_ = lean_apply_3(v_f_1043_, v_acc_1047_, v_k_1050_, v_v_1051_);
v___x_1053_ = lean_unsigned_to_nat(1u);
v___x_1054_ = lean_nat_add(v_i_1046_, v___x_1053_);
lean_dec(v_i_1046_);
v_i_1046_ = v___x_1054_;
v_acc_1047_ = v___x_1052_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_f_1056_, lean_object* v_keys_1057_, lean_object* v_vals_1058_, lean_object* v_i_1059_, lean_object* v_acc_1060_){
_start:
{
lean_object* v_res_1061_; 
v_res_1061_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1056_, v_keys_1057_, v_vals_1058_, v_i_1059_, v_acc_1060_);
lean_dec_ref(v_vals_1058_);
lean_dec_ref(v_keys_1057_);
return v_res_1061_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_f_1062_, lean_object* v_as_1063_, size_t v_i_1064_, size_t v_stop_1065_, lean_object* v_b_1066_){
_start:
{
lean_object* v___y_1068_; uint8_t v___x_1072_; 
v___x_1072_ = lean_usize_dec_eq(v_i_1064_, v_stop_1065_);
if (v___x_1072_ == 0)
{
lean_object* v___x_1073_; 
v___x_1073_ = lean_array_uget_borrowed(v_as_1063_, v_i_1064_);
switch(lean_obj_tag(v___x_1073_))
{
case 0:
{
lean_object* v_key_1074_; lean_object* v_val_1075_; lean_object* v___x_1076_; 
v_key_1074_ = lean_ctor_get(v___x_1073_, 0);
v_val_1075_ = lean_ctor_get(v___x_1073_, 1);
lean_inc(v_f_1062_);
lean_inc(v_val_1075_);
lean_inc(v_key_1074_);
v___x_1076_ = lean_apply_3(v_f_1062_, v_b_1066_, v_key_1074_, v_val_1075_);
v___y_1068_ = v___x_1076_;
goto v___jp_1067_;
}
case 1:
{
lean_object* v_node_1077_; lean_object* v___x_1078_; 
v_node_1077_ = lean_ctor_get(v___x_1073_, 0);
lean_inc(v_f_1062_);
v___x_1078_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1062_, v_node_1077_, v_b_1066_);
v___y_1068_ = v___x_1078_;
goto v___jp_1067_;
}
case 2:
{
v___y_1068_ = v_b_1066_;
goto v___jp_1067_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_1062_);
return v_b_1066_;
}
v___jp_1067_:
{
size_t v___x_1069_; size_t v___x_1070_; 
v___x_1069_ = ((size_t)1ULL);
v___x_1070_ = lean_usize_add(v_i_1064_, v___x_1069_);
v_i_1064_ = v___x_1070_;
v_b_1066_ = v___y_1068_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_f_1079_, lean_object* v_x_1080_, lean_object* v_x_1081_){
_start:
{
if (lean_ptr_tag(v_x_1080_) == 0)
{
lean_object* v_es_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; uint8_t v___x_1085_; 
v_es_1082_ = lean_ctor_get(v_x_1080_, 0);
v___x_1083_ = lean_unsigned_to_nat(0u);
v___x_1084_ = lean_array_get_size(v_es_1082_);
v___x_1085_ = lean_nat_dec_lt(v___x_1083_, v___x_1084_);
if (v___x_1085_ == 0)
{
lean_dec(v_f_1079_);
return v_x_1081_;
}
else
{
size_t v___x_1086_; size_t v___x_1087_; lean_object* v___x_1088_; 
v___x_1086_ = ((size_t)0ULL);
v___x_1087_ = lean_usize_of_nat(v___x_1084_);
v___x_1088_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1079_, v_es_1082_, v___x_1086_, v___x_1087_, v_x_1081_);
return v___x_1088_;
}
}
else
{
lean_object* v_ks_1089_; lean_object* v_vs_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v_ks_1089_ = lean_ctor_get(v_x_1080_, 0);
v_vs_1090_ = lean_ctor_get(v_x_1080_, 1);
v___x_1091_ = lean_unsigned_to_nat(0u);
v___x_1092_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1079_, v_ks_1089_, v_vs_1090_, v___x_1091_, v_x_1081_);
return v___x_1092_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_f_1093_, lean_object* v_x_1094_, lean_object* v_x_1095_){
_start:
{
lean_object* v_res_1096_; 
v_res_1096_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1093_, v_x_1094_, v_x_1095_);
lean_dec_ref(v_x_1094_);
return v_res_1096_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_f_1097_, lean_object* v_as_1098_, lean_object* v_i_1099_, lean_object* v_stop_1100_, lean_object* v_b_1101_){
_start:
{
size_t v_i_boxed_1102_; size_t v_stop_boxed_1103_; lean_object* v_res_1104_; 
v_i_boxed_1102_ = lean_unbox_usize(v_i_1099_);
lean_dec(v_i_1099_);
v_stop_boxed_1103_ = lean_unbox_usize(v_stop_1100_);
lean_dec(v_stop_1100_);
v_res_1104_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1097_, v_as_1098_, v_i_boxed_1102_, v_stop_boxed_1103_, v_b_1101_);
lean_dec_ref(v_as_1098_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___lam__0(lean_object* v_f_1105_, lean_object* v_x1_1106_, lean_object* v_x2_1107_, lean_object* v_x3_1108_){
_start:
{
lean_object* v___x_1109_; 
v___x_1109_ = lean_apply_3(v_f_1105_, v_x1_1106_, v_x2_1107_, v_x3_1108_);
return v___x_1109_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(lean_object* v_map_1110_, lean_object* v_f_1111_, lean_object* v_init_1112_){
_start:
{
lean_object* v___f_1113_; lean_object* v___x_1114_; 
v___f_1113_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1113_, 0, v_f_1111_);
v___x_1114_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v___f_1113_, v_map_1110_, v_init_1112_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___boxed(lean_object* v_map_1115_, lean_object* v_f_1116_, lean_object* v_init_1117_){
_start:
{
lean_object* v_res_1118_; 
v_res_1118_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_1115_, v_f_1116_, v_init_1117_);
lean_dec_ref(v_map_1115_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(lean_object* v_f_1119_, lean_object* v_x_1120_, lean_object* v_x_1121_){
_start:
{
if (!lean_is_scalar(v_x_1121_))
{
lean_object* v_key_1122_; lean_object* v_value_1123_; lean_object* v_tail_1124_; lean_object* v___x_1125_; 
v_key_1122_ = lean_ctor_get(v_x_1121_, 0);
lean_inc(v_key_1122_);
v_value_1123_ = lean_ctor_get(v_x_1121_, 1);
lean_inc(v_value_1123_);
v_tail_1124_ = lean_ctor_get(v_x_1121_, 2);
lean_inc(v_tail_1124_);
lean_dec_ref_known(v_x_1121_, 3);
lean_inc(v_f_1119_);
v___x_1125_ = lean_apply_3(v_f_1119_, v_x_1120_, v_key_1122_, v_value_1123_);
v_x_1120_ = v___x_1125_;
v_x_1121_ = v_tail_1124_;
goto _start;
}
else
{
lean_dec(v_f_1119_);
return v_x_1120_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(lean_object* v_f_1127_, lean_object* v_as_1128_, size_t v_i_1129_, size_t v_stop_1130_, lean_object* v_b_1131_){
_start:
{
uint8_t v___x_1132_; 
v___x_1132_ = lean_usize_dec_eq(v_i_1129_, v_stop_1130_);
if (v___x_1132_ == 0)
{
lean_object* v___x_1133_; lean_object* v___x_1134_; size_t v___x_1135_; size_t v___x_1136_; 
v___x_1133_ = lean_array_uget_borrowed(v_as_1128_, v_i_1129_);
lean_inc(v___x_1133_);
lean_inc(v_f_1127_);
v___x_1134_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(v_f_1127_, v_b_1131_, v___x_1133_);
v___x_1135_ = ((size_t)1ULL);
v___x_1136_ = lean_usize_add(v_i_1129_, v___x_1135_);
v_i_1129_ = v___x_1136_;
v_b_1131_ = v___x_1134_;
goto _start;
}
else
{
lean_dec(v_f_1127_);
return v_b_1131_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg___boxed(lean_object* v_f_1138_, lean_object* v_as_1139_, lean_object* v_i_1140_, lean_object* v_stop_1141_, lean_object* v_b_1142_){
_start:
{
size_t v_i_boxed_1143_; size_t v_stop_boxed_1144_; lean_object* v_res_1145_; 
v_i_boxed_1143_ = lean_unbox_usize(v_i_1140_);
lean_dec(v_i_1140_);
v_stop_boxed_1144_ = lean_unbox_usize(v_stop_1141_);
lean_dec(v_stop_1141_);
v_res_1145_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1138_, v_as_1139_, v_i_boxed_1143_, v_stop_boxed_1144_, v_b_1142_);
lean_dec_ref(v_as_1139_);
return v_res_1145_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(lean_object* v_f_1146_, lean_object* v_init_1147_, lean_object* v_m_1148_){
_start:
{
lean_object* v_map_u2081_1149_; lean_object* v_map_u2082_1150_; lean_object* v_buckets_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; uint8_t v___x_1154_; 
v_map_u2081_1149_ = lean_ctor_get(v_m_1148_, 0);
v_map_u2082_1150_ = lean_ctor_get(v_m_1148_, 1);
v_buckets_1151_ = lean_ctor_get(v_map_u2081_1149_, 1);
v___x_1152_ = lean_unsigned_to_nat(0u);
v___x_1153_ = lean_array_get_size(v_buckets_1151_);
v___x_1154_ = lean_nat_dec_lt(v___x_1152_, v___x_1153_);
if (v___x_1154_ == 0)
{
lean_object* v___x_1155_; 
v___x_1155_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_u2082_1150_, v_f_1146_, v_init_1147_);
return v___x_1155_;
}
else
{
size_t v___x_1156_; size_t v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; 
v___x_1156_ = ((size_t)0ULL);
v___x_1157_ = lean_usize_of_nat(v___x_1153_);
lean_inc(v_f_1146_);
v___x_1158_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1146_, v_buckets_1151_, v___x_1156_, v___x_1157_, v_init_1147_);
v___x_1159_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_u2082_1150_, v_f_1146_, v___x_1158_);
return v___x_1159_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg___boxed(lean_object* v_f_1160_, lean_object* v_init_1161_, lean_object* v_m_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v_f_1160_, v_init_1161_, v_m_1162_);
lean_dec_ref(v_m_1162_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases(lean_object* v_env_1164_, lean_object* v_e_1165_){
_start:
{
lean_object* v___x_1166_; lean_object* v_toEnvExtension_1167_; lean_object* v_asyncMode_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; uint8_t v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v_state_1174_; lean_object* v_snd_1175_; lean_object* v___f_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1166_ = l_Lean_aliasExtension;
v_toEnvExtension_1167_ = lean_ctor_get(v___x_1166_, 0);
v_asyncMode_1168_ = lean_ctor_get(v_toEnvExtension_1167_, 2);
v___x_1169_ = lean_box(0);
v___x_1170_ = lean_box(0);
v___x_1171_ = 0;
v___x_1172_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_1173_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1172_, v_toEnvExtension_1167_, v_env_1164_, v_asyncMode_1168_, v___x_1169_, v___x_1171_);
v_state_1174_ = lean_ctor_get(v___x_1173_, 1);
lean_inc(v_state_1174_);
lean_dec(v___x_1173_);
v_snd_1175_ = lean_ctor_get(v_state_1174_, 1);
lean_inc(v_snd_1175_);
lean_dec(v_state_1174_);
v___f_1176_ = lean_alloc_closure((void*)(l_Lean_getRevAliases___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1176_, 0, v_e_1165_);
v___x_1177_ = lean_thunk_get_own(v_snd_1175_);
lean_dec(v_snd_1175_);
v___x_1178_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v___f_1176_, v___x_1170_, v___x_1177_);
lean_dec(v___x_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___boxed(lean_object* v_env_1179_, lean_object* v_e_1180_){
_start:
{
lean_object* v_res_1181_; 
v_res_1181_ = l_Lean_getRevAliases(v_env_1179_, v_e_1180_);
lean_dec_ref(v_env_1179_);
return v_res_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0(lean_object* v_00_u03b2_1182_, lean_object* v_00_u03c3_1183_, lean_object* v_f_1184_, lean_object* v_init_1185_, lean_object* v_m_1186_){
_start:
{
lean_object* v___x_1187_; 
v___x_1187_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v_f_1184_, v_init_1185_, v_m_1186_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___boxed(lean_object* v_00_u03b2_1188_, lean_object* v_00_u03c3_1189_, lean_object* v_f_1190_, lean_object* v_init_1191_, lean_object* v_m_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0(v_00_u03b2_1188_, v_00_u03c3_1189_, v_f_1190_, v_init_1191_, v_m_1192_);
lean_dec_ref(v_m_1192_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0(lean_object* v_00_u03b2_1194_, lean_object* v_00_u03c3_1195_, lean_object* v_f_1196_, lean_object* v_x_1197_, lean_object* v_x_1198_){
_start:
{
lean_object* v___x_1199_; 
v___x_1199_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(v_f_1196_, v_x_1197_, v_x_1198_);
return v___x_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1(lean_object* v_00_u03c3_1200_, lean_object* v_00_u03b2_1201_, lean_object* v_map_1202_, lean_object* v_f_1203_, lean_object* v_init_1204_){
_start:
{
lean_object* v___x_1205_; 
v___x_1205_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_1202_, v_f_1203_, v_init_1204_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___boxed(lean_object* v_00_u03c3_1206_, lean_object* v_00_u03b2_1207_, lean_object* v_map_1208_, lean_object* v_f_1209_, lean_object* v_init_1210_){
_start:
{
lean_object* v_res_1211_; 
v_res_1211_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1(v_00_u03c3_1206_, v_00_u03b2_1207_, v_map_1208_, v_f_1209_, v_init_1210_);
lean_dec_ref(v_map_1208_);
return v_res_1211_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2(lean_object* v_00_u03b2_1212_, lean_object* v_00_u03c3_1213_, lean_object* v_f_1214_, lean_object* v_as_1215_, size_t v_i_1216_, size_t v_stop_1217_, lean_object* v_b_1218_){
_start:
{
lean_object* v___x_1219_; 
v___x_1219_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1214_, v_as_1215_, v_i_1216_, v_stop_1217_, v_b_1218_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1220_, lean_object* v_00_u03c3_1221_, lean_object* v_f_1222_, lean_object* v_as_1223_, lean_object* v_i_1224_, lean_object* v_stop_1225_, lean_object* v_b_1226_){
_start:
{
size_t v_i_boxed_1227_; size_t v_stop_boxed_1228_; lean_object* v_res_1229_; 
v_i_boxed_1227_ = lean_unbox_usize(v_i_1224_);
lean_dec(v_i_1224_);
v_stop_boxed_1228_ = lean_unbox_usize(v_stop_1225_);
lean_dec(v_stop_1225_);
v_res_1229_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2(v_00_u03b2_1220_, v_00_u03c3_1221_, v_f_1222_, v_as_1223_, v_i_boxed_1227_, v_stop_boxed_1228_, v_b_1226_);
lean_dec_ref(v_as_1223_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg(lean_object* v_map_1230_, lean_object* v_f_1231_, lean_object* v_init_1232_){
_start:
{
lean_object* v___x_1233_; 
v___x_1233_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1231_, v_map_1230_, v_init_1232_);
return v___x_1233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_map_1234_, lean_object* v_f_1235_, lean_object* v_init_1236_){
_start:
{
lean_object* v_res_1237_; 
v_res_1237_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg(v_map_1234_, v_f_1235_, v_init_1236_);
lean_dec_ref(v_map_1234_);
return v_res_1237_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2(lean_object* v_00_u03c3_1238_, lean_object* v_00_u03b2_1239_, lean_object* v_map_1240_, lean_object* v_f_1241_, lean_object* v_init_1242_){
_start:
{
lean_object* v___x_1243_; 
v___x_1243_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1241_, v_map_1240_, v_init_1242_);
return v___x_1243_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03c3_1244_, lean_object* v_00_u03b2_1245_, lean_object* v_map_1246_, lean_object* v_f_1247_, lean_object* v_init_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2(v_00_u03c3_1244_, v_00_u03b2_1245_, v_map_1246_, v_f_1247_, v_init_1248_);
lean_dec_ref(v_map_1246_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03c3_1250_, lean_object* v_00_u03b1_1251_, lean_object* v_00_u03b2_1252_, lean_object* v_f_1253_, lean_object* v_x_1254_, lean_object* v_x_1255_){
_start:
{
lean_object* v___x_1256_; 
v___x_1256_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1253_, v_x_1254_, v_x_1255_);
return v___x_1256_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03c3_1257_, lean_object* v_00_u03b1_1258_, lean_object* v_00_u03b2_1259_, lean_object* v_f_1260_, lean_object* v_x_1261_, lean_object* v_x_1262_){
_start:
{
lean_object* v_res_1263_; 
v_res_1263_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3(v_00_u03c3_1257_, v_00_u03b1_1258_, v_00_u03b2_1259_, v_f_1260_, v_x_1261_, v_x_1262_);
lean_dec_ref(v_x_1261_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b1_1264_, lean_object* v_00_u03b2_1265_, lean_object* v_00_u03c3_1266_, lean_object* v_f_1267_, lean_object* v_as_1268_, size_t v_i_1269_, size_t v_stop_1270_, lean_object* v_b_1271_){
_start:
{
lean_object* v___x_1272_; 
v___x_1272_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1267_, v_as_1268_, v_i_1269_, v_stop_1270_, v_b_1271_);
return v___x_1272_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1273_, lean_object* v_00_u03b2_1274_, lean_object* v_00_u03c3_1275_, lean_object* v_f_1276_, lean_object* v_as_1277_, lean_object* v_i_1278_, lean_object* v_stop_1279_, lean_object* v_b_1280_){
_start:
{
size_t v_i_boxed_1281_; size_t v_stop_boxed_1282_; lean_object* v_res_1283_; 
v_i_boxed_1281_ = lean_unbox_usize(v_i_1278_);
lean_dec(v_i_1278_);
v_stop_boxed_1282_ = lean_unbox_usize(v_stop_1279_);
lean_dec(v_stop_1279_);
v_res_1283_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5(v_00_u03b1_1273_, v_00_u03b2_1274_, v_00_u03c3_1275_, v_f_1276_, v_as_1277_, v_i_boxed_1281_, v_stop_boxed_1282_, v_b_1280_);
lean_dec_ref(v_as_1277_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6(lean_object* v_00_u03c3_1284_, lean_object* v_00_u03b1_1285_, lean_object* v_00_u03b2_1286_, lean_object* v_f_1287_, lean_object* v_keys_1288_, lean_object* v_vals_1289_, lean_object* v_heq_1290_, lean_object* v_i_1291_, lean_object* v_acc_1292_){
_start:
{
lean_object* v___x_1293_; 
v___x_1293_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1287_, v_keys_1288_, v_vals_1289_, v_i_1291_, v_acc_1292_);
return v___x_1293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03c3_1294_, lean_object* v_00_u03b1_1295_, lean_object* v_00_u03b2_1296_, lean_object* v_f_1297_, lean_object* v_keys_1298_, lean_object* v_vals_1299_, lean_object* v_heq_1300_, lean_object* v_i_1301_, lean_object* v_acc_1302_){
_start:
{
lean_object* v_res_1303_; 
v_res_1303_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6(v_00_u03c3_1294_, v_00_u03b1_1295_, v_00_u03b2_1296_, v_f_1297_, v_keys_1298_, v_vals_1299_, v_heq_1300_, v_i_1301_, v_acc_1302_);
lean_dec_ref(v_vals_1299_);
lean_dec_ref(v_keys_1298_);
return v_res_1303_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(lean_object* v_env_1304_, uint8_t v_mayBeReserved_1305_, lean_object* v_declName_1306_){
_start:
{
uint8_t v___x_1310_; 
v___x_1310_ = l_Lean_Environment_containsOnBranch(v_env_1304_, v_declName_1306_);
if (v___x_1310_ == 0)
{
if (v_mayBeReserved_1305_ == 0)
{
goto v___jp_1307_;
}
else
{
uint8_t v___x_1311_; 
v___x_1311_ = lean_is_reserved_name(v_env_1304_, v_declName_1306_);
if (v___x_1311_ == 0)
{
goto v___jp_1307_;
}
else
{
return v___x_1311_;
}
}
}
else
{
return v___x_1310_;
}
v___jp_1307_:
{
uint8_t v___x_1308_; uint8_t v___x_1309_; 
v___x_1308_ = 1;
v___x_1309_ = l_Lean_Environment_contains(v_env_1304_, v_declName_1306_, v___x_1308_);
return v___x_1309_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved___boxed(lean_object* v_env_1312_, lean_object* v_mayBeReserved_1313_, lean_object* v_declName_1314_){
_start:
{
uint8_t v_mayBeReserved_boxed_1315_; uint8_t v_res_1316_; lean_object* v_r_1317_; 
v_mayBeReserved_boxed_1315_ = lean_unbox(v_mayBeReserved_1313_);
v_res_1316_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1312_, v_mayBeReserved_boxed_1315_, v_declName_1314_);
lean_dec(v_declName_1314_);
lean_dec_ref(v_env_1312_);
v_r_1317_ = lean_box(v_res_1316_);
return v_r_1317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(lean_object* v_name_1318_, lean_object* v_decl_1319_, lean_object* v_ref_1320_){
_start:
{
lean_object* v_defValue_1322_; lean_object* v_descr_1323_; lean_object* v_deprecation_x3f_1324_; lean_object* v___x_1325_; uint8_t v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v_defValue_1322_ = lean_ctor_get(v_decl_1319_, 0);
v_descr_1323_ = lean_ctor_get(v_decl_1319_, 1);
v_deprecation_x3f_1324_ = lean_ctor_get(v_decl_1319_, 2);
v___x_1325_ = lean_alloc_ctor(1, 0, 1);
v___x_1326_ = lean_unbox(v_defValue_1322_);
lean_ctor_set_uint8(v___x_1325_, 0, v___x_1326_);
lean_inc(v_deprecation_x3f_1324_);
lean_inc_ref(v_descr_1323_);
lean_inc_n(v_name_1318_, 2);
v___x_1327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1327_, 0, v_name_1318_);
lean_ctor_set(v___x_1327_, 1, v_ref_1320_);
lean_ctor_set(v___x_1327_, 2, v___x_1325_);
lean_ctor_set(v___x_1327_, 3, v_descr_1323_);
lean_ctor_set(v___x_1327_, 4, v_deprecation_x3f_1324_);
v___x_1328_ = lean_register_option(v_name_1318_, v___x_1327_);
if (lean_ptr_tag(v___x_1328_) == 0)
{
lean_object* v___x_1329_; uint8_t v_tag_1330_; 
lean_dec_ref_known(v___x_1328_, 1);
lean_inc(v_defValue_1322_);
v___x_1329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1329_, 0, v_name_1318_);
lean_ctor_set(v___x_1329_, 1, v_defValue_1322_);
v_tag_1330_ = 0;
struct lean_results_1 _res = {v___x_1329_, v_tag_1330_};
return _res;
}
else
{
lean_object* v_a_1331_; uint8_t v_tag_1332_; 
lean_dec(v_name_1318_);
v_a_1331_ = lean_ctor_get(v___x_1328_, 0);
lean_inc(v_a_1331_);
lean_dec_ref_known(v___x_1328_, 1);
v_tag_1332_ = 1;
struct lean_results_1 _res = {v_a_1331_, v_tag_1332_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_1333_, lean_object* v_decl_1334_, lean_object* v_ref_1335_, lean_object* v_a_1336_){
_start:
{
lean_object* v_res_1337_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v_name_1333_, v_decl_1334_, v_ref_1335_);
v_res_1337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1337_, 0, _res.v0);
}
lean_dec_ref(v_decl_1334_);
return v_res_1337_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1355_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1356_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1357_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v___x_1355_, v___x_1356_, v___x_1357_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4____boxed(lean_object* v_a_1360_){
_start:
{
lean_object* v_res_1361_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_();
v_res_1361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1361_, 0, _res.v0);
}
return v_res_1361_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v___x_1380_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1381_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1382_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v___x_1380_, v___x_1381_, v___x_1382_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4____boxed(lean_object* v_a_1385_){
_start:
{
lean_object* v_res_1386_; 
{
struct lean_results_1 _res = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_();
v_res_1386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1386_, 0, _res.v0);
}
return v_res_1386_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(lean_object* v_opts_1387_, lean_object* v_opt_1388_){
_start:
{
lean_object* v_name_1389_; lean_object* v_defValue_1390_; lean_object* v_map_1391_; lean_object* v___x_1392_; 
v_name_1389_ = lean_ctor_get(v_opt_1388_, 0);
v_defValue_1390_ = lean_ctor_get(v_opt_1388_, 1);
v_map_1391_ = lean_ctor_get(v_opts_1387_, 0);
v___x_1392_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1391_, v_name_1389_);
if (!lean_is_scalar(v___x_1392_))
{
lean_object* v_val_1394_; 
v_val_1394_ = lean_ctor_get(v___x_1392_, 0);
lean_inc(v_val_1394_);
lean_dec_ref_known(v___x_1392_, 1);
if (lean_obj_tag(v_val_1394_) == 1)
{
uint8_t v_v_1395_; 
v_v_1395_ = lean_ctor_get_uint8(v_val_1394_, 0);
lean_dec_ref_known(v_val_1394_, 0);
return v_v_1395_;
}
else
{
uint8_t v___x_1396_; 
lean_dec(v_val_1394_);
v___x_1396_ = lean_unbox(v_defValue_1390_);
return v___x_1396_;
}
}
else
{
uint8_t v___x_1393_; 
v___x_1393_ = lean_unbox(v_defValue_1390_);
return v___x_1393_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1___boxed(lean_object* v_opts_1397_, lean_object* v_opt_1398_){
_start:
{
uint8_t v_res_1399_; lean_object* v_r_1400_; 
v_res_1399_ = l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(v_opts_1397_, v_opt_1398_);
lean_dec_ref(v_opt_1398_);
lean_dec_ref(v_opts_1397_);
v_r_1400_ = lean_box(v_res_1399_);
return v_r_1400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(lean_object* v_declName_1404_, lean_object* v_env_1405_, uint8_t v_mayBeReserved_1406_, lean_object* v_as_1407_, size_t v_sz_1408_, size_t v_i_1409_, lean_object* v_b_1410_){
_start:
{
uint8_t v___x_1411_; 
v___x_1411_ = lean_usize_dec_lt(v_i_1409_, v_sz_1408_);
if (v___x_1411_ == 0)
{
lean_dec(v_declName_1404_);
lean_inc_ref(v_b_1410_);
return v_b_1410_;
}
else
{
lean_object* v_a_1412_; lean_object* v_toImport_1413_; lean_object* v_module_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; uint8_t v___x_1417_; 
v_a_1412_ = lean_array_uget_borrowed(v_as_1407_, v_i_1409_);
v_toImport_1413_ = lean_ctor_get(v_a_1412_, 0);
v_module_1414_ = lean_ctor_get(v_toImport_1413_, 0);
v___x_1415_ = lean_box(0);
lean_inc(v_declName_1404_);
lean_inc(v_module_1414_);
v___x_1416_ = l_Lean_mkPrivateNameCore(v_module_1414_, v_declName_1404_);
v___x_1417_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1405_, v_mayBeReserved_1406_, v___x_1416_);
if (v___x_1417_ == 0)
{
lean_object* v___x_1418_; size_t v___x_1419_; size_t v___x_1420_; 
lean_dec(v___x_1416_);
v___x_1418_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0));
v___x_1419_ = ((size_t)1ULL);
v___x_1420_ = lean_usize_add(v_i_1409_, v___x_1419_);
v_i_1409_ = v___x_1420_;
v_b_1410_ = v___x_1418_;
goto _start;
}
else
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
lean_dec(v_declName_1404_);
v___x_1422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1416_);
v___x_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1422_);
v___x_1424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
lean_ctor_set(v___x_1424_, 1, v___x_1415_);
return v___x_1424_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___boxed(lean_object* v_declName_1425_, lean_object* v_env_1426_, lean_object* v_mayBeReserved_1427_, lean_object* v_as_1428_, lean_object* v_sz_1429_, lean_object* v_i_1430_, lean_object* v_b_1431_){
_start:
{
uint8_t v_mayBeReserved_boxed_1432_; size_t v_sz_boxed_1433_; size_t v_i_boxed_1434_; lean_object* v_res_1435_; 
v_mayBeReserved_boxed_1432_ = lean_unbox(v_mayBeReserved_1427_);
v_sz_boxed_1433_ = lean_unbox_usize(v_sz_1429_);
lean_dec(v_sz_1429_);
v_i_boxed_1434_ = lean_unbox_usize(v_i_1430_);
lean_dec(v_i_1430_);
v_res_1435_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(v_declName_1425_, v_env_1426_, v_mayBeReserved_boxed_1432_, v_as_1428_, v_sz_boxed_1433_, v_i_boxed_1434_, v_b_1431_);
lean_dec_ref(v_b_1431_);
lean_dec_ref(v_as_1428_);
lean_dec_ref(v_env_1426_);
return v_res_1435_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(lean_object* v_env_1436_, lean_object* v_opts_1437_, uint8_t v_mayBeReserved_1438_, lean_object* v_declName_1439_){
_start:
{
uint8_t v_isExporting_1455_; 
v_isExporting_1455_ = lean_ctor_get_uint8(v_env_1436_, sizeof(void*)*13);
if (v_isExporting_1455_ == 0)
{
goto v___jp_1440_;
}
else
{
lean_object* v___x_1456_; uint8_t v___x_1457_; 
v___x_1456_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_1457_ = l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(v_opts_1437_, v___x_1456_);
if (v___x_1457_ == 0)
{
lean_object* v___x_1458_; 
lean_dec(v_declName_1439_);
v___x_1458_ = lean_box(0);
return v___x_1458_;
}
else
{
goto v___jp_1440_;
}
}
v___jp_1440_:
{
lean_object* v___x_1441_; uint8_t v___x_1442_; 
lean_inc(v_declName_1439_);
v___x_1441_ = l_Lean_mkPrivateName(v_env_1436_, v_declName_1439_);
v___x_1442_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1436_, v_mayBeReserved_1438_, v___x_1441_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1443_; uint8_t v_isModule_1444_; 
lean_dec(v___x_1441_);
v___x_1443_ = l_Lean_Environment_header(v_env_1436_);
v_isModule_1444_ = lean_ctor_get_uint8(v___x_1443_, sizeof(void*)*8 + 4);
if (v_isModule_1444_ == 0)
{
lean_object* v___x_1445_; 
lean_dec_ref(v___x_1443_);
lean_dec(v_declName_1439_);
v___x_1445_ = lean_box(0);
return v___x_1445_;
}
else
{
lean_object* v_importAllModules_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; size_t v_sz_1449_; size_t v___x_1450_; lean_object* v___x_1451_; lean_object* v_fst_1452_; 
v_importAllModules_1446_ = lean_ctor_get(v___x_1443_, 6);
lean_inc_ref(v_importAllModules_1446_);
lean_dec_ref(v___x_1443_);
v___x_1447_ = lean_box(0);
v___x_1448_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0));
v_sz_1449_ = lean_array_size(v_importAllModules_1446_);
v___x_1450_ = ((size_t)0ULL);
v___x_1451_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(v_declName_1439_, v_env_1436_, v_mayBeReserved_1438_, v_importAllModules_1446_, v_sz_1449_, v___x_1450_, v___x_1448_);
lean_dec_ref(v_importAllModules_1446_);
v_fst_1452_ = lean_ctor_get(v___x_1451_, 0);
lean_inc(v_fst_1452_);
lean_dec_ref(v___x_1451_);
if (!lean_is_scalar(v_fst_1452_))
{
lean_object* v_val_1453_; 
v_val_1453_ = lean_ctor_get(v_fst_1452_, 0);
lean_inc(v_val_1453_);
lean_dec_ref_known(v_fst_1452_, 1);
return v_val_1453_;
}
else
{
return v___x_1447_;
}
}
}
else
{
lean_object* v___x_1454_; 
lean_dec(v_declName_1439_);
v___x_1454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1454_, 0, v___x_1441_);
return v___x_1454_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName___boxed(lean_object* v_env_1459_, lean_object* v_opts_1460_, lean_object* v_mayBeReserved_1461_, lean_object* v_declName_1462_){
_start:
{
uint8_t v_mayBeReserved_boxed_1463_; lean_object* v_res_1464_; 
v_mayBeReserved_boxed_1463_ = lean_unbox(v_mayBeReserved_1461_);
v_res_1464_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1459_, v_opts_1460_, v_mayBeReserved_boxed_1463_, v_declName_1462_);
lean_dec_ref(v_opts_1460_);
lean_dec_ref(v_env_1459_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(lean_object* v_env_1465_, lean_object* v_opts_1466_, uint8_t v_mayBeReserved_1467_, lean_object* v_ns_1468_, lean_object* v_id_1469_){
_start:
{
lean_object* v_resolvedId_1470_; uint8_t v___x_1471_; lean_object* v_resolvedIds_1472_; 
lean_inc(v_id_1469_);
v_resolvedId_1470_ = l_Lean_Name_append(v_ns_1468_, v_id_1469_);
v___x_1471_ = l_Lean_Name_isAtomic(v_id_1469_);
lean_dec(v_id_1469_);
v_resolvedIds_1472_ = l_Lean_getAliases(v_env_1465_, v_resolvedId_1470_, v___x_1471_);
if (v___x_1471_ == 0)
{
goto v___jp_1473_;
}
else
{
uint8_t v___x_1479_; 
lean_inc(v_resolvedId_1470_);
v___x_1479_ = l_Lean_isProtected(v_env_1465_, v_resolvedId_1470_);
if (v___x_1479_ == 0)
{
goto v___jp_1473_;
}
else
{
lean_dec(v_resolvedId_1470_);
return v_resolvedIds_1472_;
}
}
v___jp_1473_:
{
uint8_t v___x_1474_; 
v___x_1474_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1465_, v_mayBeReserved_1467_, v_resolvedId_1470_);
if (v___x_1474_ == 0)
{
lean_object* v___x_1475_; 
v___x_1475_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1465_, v_opts_1466_, v_mayBeReserved_1467_, v_resolvedId_1470_);
if (lean_obj_tag(v___x_1475_) == 1)
{
lean_object* v_val_1476_; lean_object* v___x_1477_; 
v_val_1476_ = lean_ctor_get(v___x_1475_, 0);
lean_inc(v_val_1476_);
lean_dec_ref_known(v___x_1475_, 1);
v___x_1477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1477_, 0, v_val_1476_);
lean_ctor_set(v___x_1477_, 1, v_resolvedIds_1472_);
return v___x_1477_;
}
else
{
lean_dec(v___x_1475_);
return v_resolvedIds_1472_;
}
}
else
{
lean_object* v___x_1478_; 
v___x_1478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1478_, 0, v_resolvedId_1470_);
lean_ctor_set(v___x_1478_, 1, v_resolvedIds_1472_);
return v___x_1478_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName___boxed(lean_object* v_env_1480_, lean_object* v_opts_1481_, lean_object* v_mayBeReserved_1482_, lean_object* v_ns_1483_, lean_object* v_id_1484_){
_start:
{
uint8_t v_mayBeReserved_boxed_1485_; lean_object* v_res_1486_; 
v_mayBeReserved_boxed_1485_ = lean_unbox(v_mayBeReserved_1482_);
v_res_1486_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1480_, v_opts_1481_, v_mayBeReserved_boxed_1485_, v_ns_1483_, v_id_1484_);
lean_dec_ref(v_opts_1481_);
lean_dec_ref(v_env_1480_);
return v_res_1486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(lean_object* v_env_1487_, lean_object* v_opts_1488_, uint8_t v_mayBeReserved_1489_, lean_object* v_id_1490_, lean_object* v_x_1491_){
_start:
{
if (lean_obj_tag(v_x_1491_) == 1)
{
lean_object* v_pre_1492_; lean_object* v___x_1493_; 
v_pre_1492_ = lean_ctor_get(v_x_1491_, 0);
lean_inc(v_pre_1492_);
lean_inc(v_id_1490_);
v___x_1493_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1487_, v_opts_1488_, v_mayBeReserved_1489_, v_x_1491_, v_id_1490_);
if (lean_obj_tag(v___x_1493_) == 0)
{
v_x_1491_ = v_pre_1492_;
goto _start;
}
else
{
lean_dec(v_pre_1492_);
lean_dec(v_id_1490_);
return v___x_1493_;
}
}
else
{
lean_object* v___x_1495_; 
lean_dec(v_x_1491_);
lean_dec(v_id_1490_);
v___x_1495_ = lean_box(0);
return v___x_1495_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace___boxed(lean_object* v_env_1496_, lean_object* v_opts_1497_, lean_object* v_mayBeReserved_1498_, lean_object* v_id_1499_, lean_object* v_x_1500_){
_start:
{
uint8_t v_mayBeReserved_boxed_1501_; lean_object* v_res_1502_; 
v_mayBeReserved_boxed_1501_ = lean_unbox(v_mayBeReserved_1498_);
v_res_1502_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(v_env_1496_, v_opts_1497_, v_mayBeReserved_boxed_1501_, v_id_1499_, v_x_1500_);
lean_dec_ref(v_opts_1497_);
lean_dec_ref(v_env_1496_);
return v_res_1502_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(lean_object* v_env_1503_, lean_object* v_opts_1504_, uint8_t v_mayBeReserved_1505_, lean_object* v_id_1506_){
_start:
{
uint8_t v___x_1507_; 
v___x_1507_ = l_Lean_Name_isAtomic(v_id_1506_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v_resolvedId_1510_; uint8_t v___x_1511_; 
v___x_1508_ = l_Lean_rootNamespace;
v___x_1509_ = lean_box(0);
v_resolvedId_1510_ = l_Lean_Name_replacePrefix(v_id_1506_, v___x_1508_, v___x_1509_);
v___x_1511_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1503_, v_mayBeReserved_1505_, v_resolvedId_1510_);
if (v___x_1511_ == 0)
{
lean_object* v___x_1512_; 
v___x_1512_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1503_, v_opts_1504_, v_mayBeReserved_1505_, v_resolvedId_1510_);
return v___x_1512_;
}
else
{
lean_object* v___x_1513_; 
v___x_1513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1513_, 0, v_resolvedId_1510_);
return v___x_1513_;
}
}
else
{
lean_object* v___x_1514_; 
lean_dec(v_id_1506_);
v___x_1514_ = lean_box(0);
return v___x_1514_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact___boxed(lean_object* v_env_1515_, lean_object* v_opts_1516_, lean_object* v_mayBeReserved_1517_, lean_object* v_id_1518_){
_start:
{
uint8_t v_mayBeReserved_boxed_1519_; lean_object* v_res_1520_; 
v_mayBeReserved_boxed_1519_ = lean_unbox(v_mayBeReserved_1517_);
v_res_1520_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(v_env_1515_, v_opts_1516_, v_mayBeReserved_boxed_1519_, v_id_1518_);
lean_dec_ref(v_opts_1516_);
lean_dec_ref(v_env_1515_);
return v_res_1520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(lean_object* v_env_1521_, lean_object* v_opts_1522_, uint8_t v_mayBeReserved_1523_, lean_object* v_id_1524_, lean_object* v_x_1525_, lean_object* v_x_1526_){
_start:
{
if (!lean_is_scalar(v_x_1525_))
{
lean_object* v_head_1527_; 
v_head_1527_ = lean_ctor_get(v_x_1525_, 0);
lean_inc(v_head_1527_);
if (lean_obj_tag(v_head_1527_) == 0)
{
lean_object* v_tail_1528_; lean_object* v_ns_1529_; lean_object* v_except_1530_; uint8_t v___x_1531_; 
v_tail_1528_ = lean_ctor_get(v_x_1525_, 1);
lean_inc(v_tail_1528_);
lean_dec_ref_known(v_x_1525_, 2);
v_ns_1529_ = lean_ctor_get(v_head_1527_, 0);
lean_inc(v_ns_1529_);
v_except_1530_ = lean_ctor_get(v_head_1527_, 1);
lean_inc(v_except_1530_);
lean_dec_ref_known(v_head_1527_, 2);
v___x_1531_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_id_1524_, v_except_1530_);
lean_dec(v_except_1530_);
if (v___x_1531_ == 0)
{
lean_object* v_newResolvedIds_1532_; lean_object* v___x_1533_; 
lean_inc(v_id_1524_);
v_newResolvedIds_1532_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1521_, v_opts_1522_, v_mayBeReserved_1523_, v_ns_1529_, v_id_1524_);
v___x_1533_ = l_List_appendTR___redArg(v_newResolvedIds_1532_, v_x_1526_);
v_x_1525_ = v_tail_1528_;
v_x_1526_ = v___x_1533_;
goto _start;
}
else
{
lean_dec(v_ns_1529_);
v_x_1525_ = v_tail_1528_;
goto _start;
}
}
else
{
lean_object* v_tail_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1556_; 
v_tail_1536_ = lean_ctor_get(v_x_1525_, 1);
v_isSharedCheck_1556_ = !lean_is_exclusive(v_x_1525_);
if (v_isSharedCheck_1556_ == 0)
{
lean_object* v_unused_1557_; 
v_unused_1557_ = lean_ctor_get(v_x_1525_, 0);
lean_dec(v_unused_1557_);
v___x_1538_ = v_x_1525_;
v_isShared_1539_ = v_isSharedCheck_1556_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_tail_1536_);
lean_dec(v_x_1525_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1556_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v_id_1540_; lean_object* v_declName_1541_; uint8_t v___x_1542_; 
v_id_1540_ = lean_ctor_get(v_head_1527_, 0);
lean_inc(v_id_1540_);
v_declName_1541_ = lean_ctor_get(v_head_1527_, 1);
lean_inc(v_declName_1541_);
lean_dec_ref_known(v_head_1527_, 2);
v___x_1542_ = lean_name_eq(v_id_1540_, v_id_1524_);
if (v___x_1542_ == 0)
{
uint8_t v___x_1543_; 
v___x_1543_ = l_Lean_Name_isPrefixOf(v_id_1540_, v_id_1524_);
if (v___x_1543_ == 0)
{
lean_dec(v_declName_1541_);
lean_dec(v_id_1540_);
lean_del_object(v___x_1538_);
v_x_1525_ = v_tail_1536_;
goto _start;
}
else
{
lean_object* v_candidate_1545_; uint8_t v___x_1546_; 
lean_inc(v_id_1524_);
v_candidate_1545_ = l_Lean_Name_replacePrefix(v_id_1524_, v_id_1540_, v_declName_1541_);
lean_dec(v_declName_1541_);
lean_dec(v_id_1540_);
v___x_1546_ = l_Lean_Environment_contains(v_env_1521_, v_candidate_1545_, v___x_1543_);
if (v___x_1546_ == 0)
{
lean_dec(v_candidate_1545_);
lean_del_object(v___x_1538_);
v_x_1525_ = v_tail_1536_;
goto _start;
}
else
{
lean_object* v___x_1549_; 
if (v_isShared_1539_ == 0)
{
lean_ctor_set(v___x_1538_, 1, v_x_1526_);
lean_ctor_set(v___x_1538_, 0, v_candidate_1545_);
v___x_1549_ = v___x_1538_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v_candidate_1545_);
lean_ctor_set(v_reuseFailAlloc_1551_, 1, v_x_1526_);
v___x_1549_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
v_x_1525_ = v_tail_1536_;
v_x_1526_ = v___x_1549_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1553_; 
lean_dec(v_id_1540_);
if (v_isShared_1539_ == 0)
{
lean_ctor_set(v___x_1538_, 1, v_x_1526_);
lean_ctor_set(v___x_1538_, 0, v_declName_1541_);
v___x_1553_ = v___x_1538_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v_declName_1541_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_x_1526_);
v___x_1553_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
v_x_1525_ = v_tail_1536_;
v_x_1526_ = v___x_1553_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_id_1524_);
return v_x_1526_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls___boxed(lean_object* v_env_1558_, lean_object* v_opts_1559_, lean_object* v_mayBeReserved_1560_, lean_object* v_id_1561_, lean_object* v_x_1562_, lean_object* v_x_1563_){
_start:
{
uint8_t v_mayBeReserved_boxed_1564_; lean_object* v_res_1565_; 
v_mayBeReserved_boxed_1564_ = lean_unbox(v_mayBeReserved_1560_);
v_res_1565_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(v_env_1558_, v_opts_1559_, v_mayBeReserved_boxed_1564_, v_id_1561_, v_x_1562_, v_x_1563_);
lean_dec_ref(v_opts_1559_);
lean_dec_ref(v_env_1558_);
return v_res_1565_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(lean_object* v_as_1567_){
_start:
{
lean_object* v___f_1568_; lean_object* v___x_1569_; 
v___f_1568_ = ((lean_object*)(l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0___closed__0));
v___x_1569_ = l_List_eraseDupsBy___redArg(v___f_1568_, v_as_1567_);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(lean_object* v_projs_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_){
_start:
{
if (!lean_is_scalar(v_a_1571_))
{
lean_object* v_head_1574_; lean_object* v_tail_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1584_; 
v_head_1574_ = lean_ctor_get(v_a_1571_, 0);
v_tail_1575_ = lean_ctor_get(v_a_1571_, 1);
v_isSharedCheck_1584_ = !lean_is_exclusive(v_a_1571_);
if (v_isSharedCheck_1584_ == 0)
{
v___x_1577_ = v_a_1571_;
v_isShared_1578_ = v_isSharedCheck_1584_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_tail_1575_);
lean_inc(v_head_1574_);
lean_dec(v_a_1571_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1584_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v___x_1579_; lean_object* v___x_1581_; 
lean_inc(v_projs_1570_);
v___x_1579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1579_, 0, v_head_1574_);
lean_ctor_set(v___x_1579_, 1, v_projs_1570_);
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 1, v_a_1572_);
lean_ctor_set(v___x_1577_, 0, v___x_1579_);
v___x_1581_ = v___x_1577_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v___x_1579_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v_a_1572_);
v___x_1581_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
v_a_1571_ = v_tail_1575_;
v_a_1572_ = v___x_1581_;
goto _start;
}
}
}
else
{
lean_object* v___x_1573_; 
lean_dec(v_projs_1570_);
v___x_1573_ = l_List_reverse___redArg(v_a_1572_);
return v___x_1573_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(lean_object* v_env_1585_, lean_object* v_opts_1586_, lean_object* v_ns_1587_, lean_object* v_openDecls_1588_, lean_object* v_extractionResult_1589_, lean_object* v_id_1590_, lean_object* v_projs_1591_){
_start:
{
if (lean_obj_tag(v_id_1590_) == 1)
{
lean_object* v_pre_1592_; lean_object* v_str_1593_; lean_object* v_imported_1594_; lean_object* v_ctx_1595_; lean_object* v_scopes_1596_; lean_object* v___x_1597_; lean_object* v_id_1598_; uint8_t v___y_1600_; lean_object* v___y_1601_; uint8_t v___y_1612_; lean_object* v___y_1613_; lean_object* v___y_1614_; uint8_t v___y_1620_; 
v_pre_1592_ = lean_ctor_get(v_id_1590_, 0);
lean_inc(v_pre_1592_);
v_str_1593_ = lean_ctor_get(v_id_1590_, 1);
lean_inc_ref(v_str_1593_);
v_imported_1594_ = lean_ctor_get(v_extractionResult_1589_, 1);
v_ctx_1595_ = lean_ctor_get(v_extractionResult_1589_, 2);
v_scopes_1596_ = lean_ctor_get(v_extractionResult_1589_, 3);
lean_inc(v_scopes_1596_);
lean_inc(v_ctx_1595_);
lean_inc(v_imported_1594_);
v___x_1597_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1597_, 0, v_id_1590_);
lean_ctor_set(v___x_1597_, 1, v_imported_1594_);
lean_ctor_set(v___x_1597_, 2, v_ctx_1595_);
lean_ctor_set(v___x_1597_, 3, v_scopes_1596_);
v_id_1598_ = l_Lean_MacroScopesView_review(v___x_1597_);
if (lean_obj_tag(v_id_1598_) == 1)
{
lean_object* v_str_1632_; uint8_t v___x_1633_; 
v_str_1632_ = lean_ctor_get(v_id_1598_, 1);
lean_inc_ref(v_str_1632_);
v___x_1633_ = l_Lean_isReservedNameCandidate(v_env_1585_, v_str_1632_);
v___y_1620_ = v___x_1633_;
goto v___jp_1619_;
}
else
{
uint8_t v___x_1634_; 
v___x_1634_ = 0;
v___y_1620_ = v___x_1634_;
goto v___jp_1619_;
}
v___jp_1599_:
{
lean_object* v_resolvedIds_1602_; uint8_t v___x_1603_; lean_object* v___x_1604_; lean_object* v_resolvedIds_1605_; 
lean_inc(v_openDecls_1588_);
lean_inc(v_id_1598_);
v_resolvedIds_1602_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(v_env_1585_, v_opts_1586_, v___y_1600_, v_id_1598_, v_openDecls_1588_, v___y_1601_);
v___x_1603_ = l_Lean_Name_isAtomic(v_id_1598_);
v___x_1604_ = l_Lean_getAliases(v_env_1585_, v_id_1598_, v___x_1603_);
lean_dec(v_id_1598_);
v_resolvedIds_1605_ = l_List_appendTR___redArg(v___x_1604_, v_resolvedIds_1602_);
if (!lean_is_scalar(v_resolvedIds_1605_))
{
lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; 
lean_dec_ref(v_str_1593_);
lean_dec(v_pre_1592_);
lean_dec(v_openDecls_1588_);
lean_dec(v_ns_1587_);
v___x_1608_ = l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(v_resolvedIds_1605_);
v___x_1609_ = lean_box(0);
v___x_1610_ = l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(v_projs_1591_, v___x_1608_, v___x_1609_);
return v___x_1610_;
}
else
{
lean_object* v___x_1606_; 
v___x_1606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1606_, 0, v_str_1593_);
lean_ctor_set(v___x_1606_, 1, v_projs_1591_);
v_id_1590_ = v_pre_1592_;
v_projs_1591_ = v___x_1606_;
goto _start;
}
}
v___jp_1611_:
{
lean_object* v___x_1615_; 
lean_inc(v_id_1598_);
v___x_1615_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1585_, v_opts_1586_, v___y_1612_, v_id_1598_);
if (lean_obj_tag(v___x_1615_) == 1)
{
lean_object* v_val_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; 
v_val_1616_ = lean_ctor_get(v___x_1615_, 0);
lean_inc(v_val_1616_);
lean_dec_ref_known(v___x_1615_, 1);
v___x_1617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1617_, 0, v_val_1616_);
lean_ctor_set(v___x_1617_, 1, v___y_1613_);
v___x_1618_ = l_List_appendTR___redArg(v___x_1617_, v___y_1614_);
v___y_1600_ = v___y_1612_;
v___y_1601_ = v___x_1618_;
goto v___jp_1599_;
}
else
{
lean_dec(v___x_1615_);
lean_dec(v___y_1613_);
v___y_1600_ = v___y_1612_;
v___y_1601_ = v___y_1614_;
goto v___jp_1599_;
}
}
v___jp_1619_:
{
lean_object* v___x_1621_; 
lean_inc(v_ns_1587_);
lean_inc(v_id_1598_);
v___x_1621_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(v_env_1585_, v_opts_1586_, v___y_1620_, v_id_1598_, v_ns_1587_);
if (!lean_is_scalar(v___x_1621_))
{
lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
lean_dec(v_id_1598_);
lean_dec_ref(v_str_1593_);
lean_dec(v_pre_1592_);
lean_dec(v_openDecls_1588_);
lean_dec(v_ns_1587_);
v___x_1629_ = l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(v___x_1621_);
v___x_1630_ = lean_box(0);
v___x_1631_ = l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(v_projs_1591_, v___x_1629_, v___x_1630_);
return v___x_1631_;
}
else
{
lean_object* v___x_1622_; 
lean_inc(v_id_1598_);
v___x_1622_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(v_env_1585_, v_opts_1586_, v___y_1620_, v_id_1598_);
if (!lean_is_scalar(v___x_1622_))
{
lean_object* v_val_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; 
lean_dec(v_id_1598_);
lean_dec_ref(v_str_1593_);
lean_dec(v_pre_1592_);
lean_dec(v_openDecls_1588_);
lean_dec(v_ns_1587_);
v_val_1625_ = lean_ctor_get(v___x_1622_, 0);
lean_inc(v_val_1625_);
lean_dec_ref_known(v___x_1622_, 1);
v___x_1626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1626_, 0, v_val_1625_);
lean_ctor_set(v___x_1626_, 1, v_projs_1591_);
v___x_1627_ = lean_box(0);
v___x_1628_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1628_, 0, v___x_1626_);
lean_ctor_set(v___x_1628_, 1, v___x_1627_);
return v___x_1628_;
}
else
{
uint8_t v___x_1623_; 
v___x_1623_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1585_, v___y_1620_, v_id_1598_);
if (v___x_1623_ == 0)
{
v___y_1612_ = v___y_1620_;
v___y_1613_ = v___x_1621_;
v___y_1614_ = v___x_1621_;
goto v___jp_1611_;
}
else
{
lean_object* v___x_1624_; 
lean_inc(v_id_1598_);
v___x_1624_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1624_, 0, v_id_1598_);
lean_ctor_set(v___x_1624_, 1, v___x_1621_);
v___y_1612_ = v___y_1620_;
v___y_1613_ = v___x_1621_;
v___y_1614_ = v___x_1624_;
goto v___jp_1611_;
}
}
}
}
}
else
{
lean_object* v___x_1635_; 
lean_dec(v_projs_1591_);
lean_dec(v_id_1590_);
lean_dec(v_openDecls_1588_);
lean_dec(v_ns_1587_);
v___x_1635_ = lean_box(0);
return v___x_1635_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop___boxed(lean_object* v_env_1636_, lean_object* v_opts_1637_, lean_object* v_ns_1638_, lean_object* v_openDecls_1639_, lean_object* v_extractionResult_1640_, lean_object* v_id_1641_, lean_object* v_projs_1642_){
_start:
{
lean_object* v_res_1643_; 
v_res_1643_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(v_env_1636_, v_opts_1637_, v_ns_1638_, v_openDecls_1639_, v_extractionResult_1640_, v_id_1641_, v_projs_1642_);
lean_dec_ref(v_extractionResult_1640_);
lean_dec_ref(v_opts_1637_);
lean_dec_ref(v_env_1636_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object* v_env_1644_, lean_object* v_opts_1645_, lean_object* v_ns_1646_, lean_object* v_openDecls_1647_, lean_object* v_id_1648_){
_start:
{
lean_object* v_extractionResult_1649_; lean_object* v_name_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; 
v_extractionResult_1649_ = l_Lean_extractMacroScopes(v_id_1648_);
v_name_1650_ = lean_ctor_get(v_extractionResult_1649_, 0);
lean_inc(v_name_1650_);
v___x_1651_ = lean_box(0);
v___x_1652_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(v_env_1644_, v_opts_1645_, v_ns_1646_, v_openDecls_1647_, v_extractionResult_1649_, v_name_1650_, v___x_1651_);
lean_dec_ref(v_extractionResult_1649_);
return v___x_1652_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName___boxed(lean_object* v_env_1653_, lean_object* v_opts_1654_, lean_object* v_ns_1655_, lean_object* v_openDecls_1656_, lean_object* v_id_1657_){
_start:
{
lean_object* v_res_1658_; 
v_res_1658_ = l_Lean_ResolveName_resolveGlobalName(v_env_1653_, v_opts_1654_, v_ns_1655_, v_openDecls_1656_, v_id_1657_);
lean_dec_ref(v_opts_1654_);
lean_dec_ref(v_env_1653_);
return v_res_1658_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_ResolveName_resolveNamespaceUsingScope_x3f_spec__0(lean_object* v_msg_1659_){
_start:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; 
v___x_1660_ = lean_box(0);
v___x_1661_ = lean_panic_fn_borrowed(v___x_1660_, v_msg_1659_);
return v___x_1661_;
}
}
static lean_object* _init_l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3(void){
_start:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1665_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2));
v___x_1666_ = lean_unsigned_to_nat(9u);
v___x_1667_ = lean_unsigned_to_nat(258u);
v___x_1668_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__1));
v___x_1669_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0));
v___x_1670_ = l_mkPanicMessageWithDecl(v___x_1669_, v___x_1668_, v___x_1667_, v___x_1666_, v___x_1665_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(lean_object* v_env_1671_, lean_object* v_n_1672_, lean_object* v_ns_1673_){
_start:
{
switch(lean_obj_tag(v_ns_1673_))
{
case 1:
{
lean_object* v_pre_1674_; lean_object* v___x_1675_; uint8_t v___x_1676_; 
v_pre_1674_ = lean_ctor_get(v_ns_1673_, 0);
lean_inc(v_pre_1674_);
lean_inc(v_n_1672_);
v___x_1675_ = l_Lean_Name_append(v_ns_1673_, v_n_1672_);
v___x_1676_ = l_Lean_Environment_isNamespace(v_env_1671_, v___x_1675_);
if (v___x_1676_ == 0)
{
lean_dec(v___x_1675_);
v_ns_1673_ = v_pre_1674_;
goto _start;
}
else
{
lean_object* v___x_1678_; 
lean_dec(v_pre_1674_);
lean_dec(v_n_1672_);
v___x_1678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1675_);
return v___x_1678_;
}
}
case 0:
{
lean_object* v___x_1679_; lean_object* v_n_1680_; uint8_t v___x_1681_; 
v___x_1679_ = l_Lean_rootNamespace;
v_n_1680_ = l_Lean_Name_replacePrefix(v_n_1672_, v___x_1679_, v_ns_1673_);
v___x_1681_ = l_Lean_Environment_isNamespace(v_env_1671_, v_n_1680_);
if (v___x_1681_ == 0)
{
lean_object* v___x_1682_; 
lean_dec(v_n_1680_);
v___x_1682_ = lean_box(0);
return v___x_1682_;
}
else
{
lean_object* v___x_1683_; 
v___x_1683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1683_, 0, v_n_1680_);
return v___x_1683_;
}
}
default: 
{
lean_object* v___x_1684_; lean_object* v___x_1685_; 
lean_dec(v_ns_1673_);
lean_dec(v_n_1672_);
v___x_1684_ = lean_obj_once(&l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3, &l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3_once, _init_l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3);
v___x_1685_ = l_panic___at___00Lean_ResolveName_resolveNamespaceUsingScope_x3f_spec__0(v___x_1684_);
return v___x_1685_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___boxed(lean_object* v_env_1686_, lean_object* v_n_1687_, lean_object* v_ns_1688_){
_start:
{
lean_object* v_res_1689_; 
v_res_1689_ = l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(v_env_1686_, v_n_1687_, v_ns_1688_);
lean_dec_ref(v_env_1686_);
return v_res_1689_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(lean_object* v_env_1690_, lean_object* v_n_1691_, lean_object* v_x_1692_){
_start:
{
if (!lean_is_scalar(v_x_1692_))
{
lean_object* v_head_1694_; 
v_head_1694_ = lean_ctor_get(v_x_1692_, 0);
if (lean_obj_tag(v_head_1694_) == 0)
{
lean_object* v_tail_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1710_; 
lean_inc_ref(v_head_1694_);
v_tail_1695_ = lean_ctor_get(v_x_1692_, 1);
v_isSharedCheck_1710_ = !lean_is_exclusive(v_x_1692_);
if (v_isSharedCheck_1710_ == 0)
{
lean_object* v_unused_1711_; 
v_unused_1711_ = lean_ctor_get(v_x_1692_, 0);
lean_dec(v_unused_1711_);
v___x_1697_ = v_x_1692_;
v_isShared_1698_ = v_isSharedCheck_1710_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_tail_1695_);
lean_dec(v_x_1692_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1710_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v_ns_1699_; lean_object* v_except_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; 
v_ns_1699_ = lean_ctor_get(v_head_1694_, 0);
lean_inc(v_ns_1699_);
v_except_1700_ = lean_ctor_get(v_head_1694_, 1);
lean_inc(v_except_1700_);
lean_dec_ref_known(v_head_1694_, 2);
lean_inc(v_n_1691_);
v___x_1701_ = l_Lean_Name_append(v_ns_1699_, v_n_1691_);
v___x_1702_ = l_Lean_Environment_isNamespace(v_env_1690_, v___x_1701_);
if (v___x_1702_ == 0)
{
lean_dec(v___x_1701_);
lean_dec(v_except_1700_);
lean_del_object(v___x_1697_);
v_x_1692_ = v_tail_1695_;
goto _start;
}
else
{
uint8_t v___x_1704_; 
v___x_1704_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_n_1691_, v_except_1700_);
lean_dec(v_except_1700_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; lean_object* v___x_1707_; 
v___x_1705_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1690_, v_n_1691_, v_tail_1695_);
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 1, v___x_1705_);
lean_ctor_set(v___x_1697_, 0, v___x_1701_);
v___x_1707_ = v___x_1697_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v___x_1701_);
lean_ctor_set(v_reuseFailAlloc_1708_, 1, v___x_1705_);
v___x_1707_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
return v___x_1707_;
}
}
else
{
lean_dec(v___x_1701_);
lean_del_object(v___x_1697_);
v_x_1692_ = v_tail_1695_;
goto _start;
}
}
}
}
else
{
lean_object* v_tail_1712_; 
v_tail_1712_ = lean_ctor_get(v_x_1692_, 1);
lean_inc(v_tail_1712_);
lean_dec_ref_known(v_x_1692_, 2);
v_x_1692_ = v_tail_1712_;
goto _start;
}
}
else
{
lean_object* v___x_1693_; 
lean_dec(v_n_1691_);
v___x_1693_ = lean_box(0);
return v___x_1693_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls___boxed(lean_object* v_env_1714_, lean_object* v_n_1715_, lean_object* v_x_1716_){
_start:
{
lean_object* v_res_1717_; 
v_res_1717_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1714_, v_n_1715_, v_x_1716_);
lean_dec_ref(v_env_1714_);
return v_res_1717_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace(lean_object* v_env_1718_, lean_object* v_ns_1719_, lean_object* v_openDecls_1720_, lean_object* v_id_1721_){
_start:
{
lean_object* v___x_1722_; 
lean_inc(v_id_1721_);
v___x_1722_ = l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(v_env_1718_, v_id_1721_, v_ns_1719_);
if (!lean_is_scalar(v___x_1722_))
{
lean_object* v_val_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; 
v_val_1724_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_val_1724_);
lean_dec_ref_known(v___x_1722_, 1);
v___x_1725_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1718_, v_id_1721_, v_openDecls_1720_);
v___x_1726_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1726_, 0, v_val_1724_);
lean_ctor_set(v___x_1726_, 1, v___x_1725_);
return v___x_1726_;
}
else
{
lean_object* v___x_1723_; 
v___x_1723_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1718_, v_id_1721_, v_openDecls_1720_);
return v___x_1723_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace___boxed(lean_object* v_env_1727_, lean_object* v_ns_1728_, lean_object* v_openDecls_1729_, lean_object* v_id_1730_){
_start:
{
lean_object* v_res_1731_; 
v_res_1731_ = l_Lean_ResolveName_resolveNamespace(v_env_1727_, v_ns_1728_, v_openDecls_1729_, v_id_1730_);
lean_dec_ref(v_env_1727_);
return v_res_1731_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift___redArg(lean_object* v_inst_1732_, lean_object* v_inst_1733_){
_start:
{
lean_object* v_getCurrNamespace_1734_; lean_object* v_getOpenDecls_1735_; lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1744_; 
v_getCurrNamespace_1734_ = lean_ctor_get(v_inst_1733_, 0);
v_getOpenDecls_1735_ = lean_ctor_get(v_inst_1733_, 1);
v_isSharedCheck_1744_ = !lean_is_exclusive(v_inst_1733_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1737_ = v_inst_1733_;
v_isShared_1738_ = v_isSharedCheck_1744_;
goto v_resetjp_1736_;
}
else
{
lean_inc(v_getOpenDecls_1735_);
lean_inc(v_getCurrNamespace_1734_);
lean_dec(v_inst_1733_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1744_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1742_; 
lean_inc(v_inst_1732_);
v___x_1739_ = lean_apply_2(v_inst_1732_, lean_box(0), v_getCurrNamespace_1734_);
v___x_1740_ = lean_apply_2(v_inst_1732_, lean_box(0), v_getOpenDecls_1735_);
if (v_isShared_1738_ == 0)
{
lean_ctor_set(v___x_1737_, 1, v___x_1740_);
lean_ctor_set(v___x_1737_, 0, v___x_1739_);
v___x_1742_ = v___x_1737_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v___x_1739_);
lean_ctor_set(v_reuseFailAlloc_1743_, 1, v___x_1740_);
v___x_1742_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
return v___x_1742_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift(lean_object* v_m_1745_, lean_object* v_n_1746_, lean_object* v_inst_1747_, lean_object* v_inst_1748_){
_start:
{
lean_object* v___x_1749_; 
v___x_1749_ = l_Lean_instMonadResolveNameOfMonadLift___redArg(v_inst_1747_, v_inst_1748_);
return v___x_1749_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1751_; lean_object* v___x_1752_; 
v___x_1751_ = ((lean_object*)(l_Lean_checkPrivateInPublic___redArg___lam__0___closed__0));
v___x_1752_ = l_Lean_stringToMessageData(v___x_1751_);
return v___x_1752_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1754_ = ((lean_object*)(l_Lean_checkPrivateInPublic___redArg___lam__0___closed__2));
v___x_1755_ = l_Lean_stringToMessageData(v___x_1754_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0(lean_object* v_____do__lift_1756_, lean_object* v_toPure_1757_, lean_object* v_id_1758_, lean_object* v_inst_1759_, lean_object* v_inst_1760_, lean_object* v_inst_1761_, lean_object* v_inst_1762_, uint8_t v_____do__lift_1763_){
_start:
{
uint8_t v_isExporting_1767_; 
v_isExporting_1767_ = lean_ctor_get_uint8(v_____do__lift_1756_, sizeof(void*)*13);
if (v_isExporting_1767_ == 0)
{
lean_dec_ref(v_inst_1762_);
lean_dec(v_inst_1761_);
lean_dec_ref(v_inst_1760_);
lean_dec_ref(v_inst_1759_);
lean_dec(v_id_1758_);
goto v___jp_1764_;
}
else
{
uint8_t v___x_1768_; 
v___x_1768_ = l_Lean_isPrivateName(v_id_1758_);
if (v___x_1768_ == 0)
{
lean_dec_ref(v_inst_1762_);
lean_dec(v_inst_1761_);
lean_dec_ref(v_inst_1760_);
lean_dec_ref(v_inst_1759_);
lean_dec(v_id_1758_);
goto v___jp_1764_;
}
else
{
if (v_____do__lift_1763_ == 0)
{
lean_dec_ref(v_inst_1762_);
lean_dec(v_inst_1761_);
lean_dec_ref(v_inst_1760_);
lean_dec_ref(v_inst_1759_);
lean_dec(v_id_1758_);
goto v___jp_1764_;
}
else
{
lean_object* v___x_1769_; uint8_t v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; 
lean_dec(v_toPure_1757_);
v___x_1769_ = lean_obj_once(&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1, &l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1_once, _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1);
v___x_1770_ = 0;
v___x_1771_ = l_Lean_MessageData_ofConstName(v_id_1758_, v___x_1770_);
v___x_1772_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1769_);
lean_ctor_set(v___x_1772_, 1, v___x_1771_);
v___x_1773_ = lean_obj_once(&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3, &l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3_once, _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3);
v___x_1774_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1772_);
lean_ctor_set(v___x_1774_, 1, v___x_1773_);
v___x_1775_ = l_Lean_logWarning___redArg(v_inst_1759_, v_inst_1760_, v_inst_1761_, v_inst_1762_, v___x_1774_);
return v___x_1775_;
}
}
}
v___jp_1764_:
{
lean_object* v___x_1765_; lean_object* v___x_1766_; 
v___x_1765_ = lean_box(0);
v___x_1766_ = lean_apply_2(v_toPure_1757_, lean_box(0), v___x_1765_);
return v___x_1766_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___boxed(lean_object* v_____do__lift_1776_, lean_object* v_toPure_1777_, lean_object* v_id_1778_, lean_object* v_inst_1779_, lean_object* v_inst_1780_, lean_object* v_inst_1781_, lean_object* v_inst_1782_, lean_object* v_____do__lift_1783_){
_start:
{
uint8_t v_____do__lift_199__boxed_1784_; lean_object* v_res_1785_; 
v_____do__lift_199__boxed_1784_ = lean_unbox(v_____do__lift_1783_);
v_res_1785_ = l_Lean_checkPrivateInPublic___redArg___lam__0(v_____do__lift_1776_, v_toPure_1777_, v_id_1778_, v_inst_1779_, v_inst_1780_, v_inst_1781_, v_inst_1782_, v_____do__lift_199__boxed_1784_);
lean_dec_ref(v_____do__lift_1776_);
return v_res_1785_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__1(lean_object* v_toPure_1786_, lean_object* v_id_1787_, lean_object* v_inst_1788_, lean_object* v_inst_1789_, lean_object* v_inst_1790_, lean_object* v_inst_1791_, lean_object* v___x_1792_, lean_object* v_toBind_1793_, lean_object* v_____do__lift_1794_){
_start:
{
lean_object* v___f_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; 
lean_inc_ref(v_inst_1791_);
lean_inc_ref(v_inst_1788_);
v___f_1795_ = lean_alloc_closure((void*)(l_Lean_checkPrivateInPublic___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1795_, 0, v_____do__lift_1794_);
lean_closure_set(v___f_1795_, 1, v_toPure_1786_);
lean_closure_set(v___f_1795_, 2, v_id_1787_);
lean_closure_set(v___f_1795_, 3, v_inst_1788_);
lean_closure_set(v___f_1795_, 4, v_inst_1789_);
lean_closure_set(v___f_1795_, 5, v_inst_1790_);
lean_closure_set(v___f_1795_, 6, v_inst_1791_);
v___x_1796_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1797_ = l_Lean_Option_getM___redArg(v_inst_1788_, v_inst_1791_, v___x_1792_, v___x_1796_);
v___x_1798_ = lean_apply_4(v_toBind_1793_, lean_box(0), lean_box(0), v___x_1797_, v___f_1795_);
return v___x_1798_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg(lean_object* v_inst_1799_, lean_object* v_inst_1800_, lean_object* v_inst_1801_, lean_object* v_inst_1802_, lean_object* v_inst_1803_, lean_object* v_id_1804_){
_start:
{
lean_object* v___x_1805_; lean_object* v_toApplicative_1806_; lean_object* v_toBind_1807_; lean_object* v_getEnv_1808_; lean_object* v_toPure_1809_; lean_object* v___f_1810_; lean_object* v___x_1811_; 
v___x_1805_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1806_ = lean_ctor_get(v_inst_1799_, 0);
v_toBind_1807_ = lean_ctor_get(v_inst_1799_, 1);
lean_inc_n(v_toBind_1807_, 2);
v_getEnv_1808_ = lean_ctor_get(v_inst_1800_, 0);
lean_inc(v_getEnv_1808_);
lean_dec_ref(v_inst_1800_);
v_toPure_1809_ = lean_ctor_get(v_toApplicative_1806_, 1);
lean_inc(v_toPure_1809_);
v___f_1810_ = lean_alloc_closure((void*)(l_Lean_checkPrivateInPublic___redArg___lam__1), 9, 8);
lean_closure_set(v___f_1810_, 0, v_toPure_1809_);
lean_closure_set(v___f_1810_, 1, v_id_1804_);
lean_closure_set(v___f_1810_, 2, v_inst_1799_);
lean_closure_set(v___f_1810_, 3, v_inst_1802_);
lean_closure_set(v___f_1810_, 4, v_inst_1803_);
lean_closure_set(v___f_1810_, 5, v_inst_1801_);
lean_closure_set(v___f_1810_, 6, v___x_1805_);
lean_closure_set(v___f_1810_, 7, v_toBind_1807_);
v___x_1811_ = lean_apply_4(v_toBind_1807_, lean_box(0), lean_box(0), v_getEnv_1808_, v___f_1810_);
return v___x_1811_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic(lean_object* v_m_1812_, lean_object* v_inst_1813_, lean_object* v_inst_1814_, lean_object* v_inst_1815_, lean_object* v_inst_1816_, lean_object* v_inst_1817_, lean_object* v_id_1818_){
_start:
{
lean_object* v___x_1819_; 
v___x_1819_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1813_, v_inst_1814_, v_inst_1815_, v_inst_1816_, v_inst_1817_, v_id_1818_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0(lean_object* v_env_1820_, lean_object* v_n_1821_, lean_object* v_toPure_1822_, uint8_t v___y_1823_, uint8_t v___x_1824_, lean_object* v_____r_1825_){
_start:
{
lean_object* v___x_1826_; 
v___x_1826_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1820_, v_n_1821_);
if (!lean_is_scalar(v___x_1826_))
{
lean_object* v_val_1829_; lean_object* v___x_1830_; uint8_t v_isModule_1831_; 
v_val_1829_ = lean_ctor_get(v___x_1826_, 0);
lean_inc(v_val_1829_);
lean_dec_ref_known(v___x_1826_, 1);
v___x_1830_ = l_Lean_Environment_header(v_env_1820_);
v_isModule_1831_ = lean_ctor_get_uint8(v___x_1830_, sizeof(void*)*8 + 4);
if (v_isModule_1831_ == 0)
{
lean_object* v___x_1832_; lean_object* v___x_1833_; 
lean_dec_ref(v___x_1830_);
lean_dec(v_val_1829_);
v___x_1832_ = lean_box(v___x_1824_);
v___x_1833_ = lean_apply_2(v_toPure_1822_, lean_box(0), v___x_1832_);
return v___x_1833_;
}
else
{
lean_object* v_modules_1834_; lean_object* v___x_1835_; uint8_t v___x_1836_; 
v_modules_1834_ = lean_ctor_get(v___x_1830_, 3);
lean_inc_ref(v_modules_1834_);
lean_dec_ref(v___x_1830_);
v___x_1835_ = lean_array_get_size(v_modules_1834_);
v___x_1836_ = lean_nat_dec_lt(v_val_1829_, v___x_1835_);
if (v___x_1836_ == 0)
{
lean_object* v___x_1837_; lean_object* v___x_1838_; 
lean_dec_ref(v_modules_1834_);
lean_dec(v_val_1829_);
v___x_1837_ = lean_box(v_isModule_1831_);
v___x_1838_ = lean_apply_2(v_toPure_1822_, lean_box(0), v___x_1837_);
return v___x_1838_;
}
else
{
lean_object* v___x_1839_; lean_object* v_toImport_1840_; uint8_t v_importAll_1841_; 
v___x_1839_ = lean_array_fget(v_modules_1834_, v_val_1829_);
lean_dec(v_val_1829_);
lean_dec_ref(v_modules_1834_);
v_toImport_1840_ = lean_ctor_get(v___x_1839_, 0);
lean_inc_ref(v_toImport_1840_);
lean_dec(v___x_1839_);
v_importAll_1841_ = lean_ctor_get_uint8(v_toImport_1840_, sizeof(void*)*1);
lean_dec_ref(v_toImport_1840_);
if (v_importAll_1841_ == 0)
{
lean_object* v___x_1842_; lean_object* v___x_1843_; 
v___x_1842_ = lean_box(v_isModule_1831_);
v___x_1843_ = lean_apply_2(v_toPure_1822_, lean_box(0), v___x_1842_);
return v___x_1843_;
}
else
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
v___x_1844_ = lean_box(v___y_1823_);
v___x_1845_ = lean_apply_2(v_toPure_1822_, lean_box(0), v___x_1844_);
return v___x_1845_;
}
}
}
}
else
{
lean_object* v___x_1827_; lean_object* v___x_1828_; 
v___x_1827_ = lean_box(v___y_1823_);
v___x_1828_ = lean_apply_2(v_toPure_1822_, lean_box(0), v___x_1827_);
return v___x_1828_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed(lean_object* v_env_1846_, lean_object* v_n_1847_, lean_object* v_toPure_1848_, lean_object* v___y_1849_, lean_object* v___x_1850_, lean_object* v_____r_1851_){
_start:
{
uint8_t v___y_382__boxed_1852_; uint8_t v___x_383__boxed_1853_; lean_object* v_res_1854_; 
v___y_382__boxed_1852_ = lean_unbox(v___y_1849_);
v___x_383__boxed_1853_ = lean_unbox(v___x_1850_);
v_res_1854_ = l_Lean_isInaccessiblePrivateName___redArg___lam__0(v_env_1846_, v_n_1847_, v_toPure_1848_, v___y_382__boxed_1852_, v___x_383__boxed_1853_, v_____r_1851_);
lean_dec(v_n_1847_);
lean_dec_ref(v_env_1846_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1(lean_object* v_env_1855_, lean_object* v_n_1856_, lean_object* v_toPure_1857_, uint8_t v___x_1858_, lean_object* v_inst_1859_, lean_object* v_inst_1860_, lean_object* v_inst_1861_, lean_object* v_inst_1862_, lean_object* v_inst_1863_, lean_object* v_toBind_1864_, uint8_t v___y_1865_, uint8_t v_____do__lift_1866_){
_start:
{
uint8_t v___y_1868_; uint8_t v_isExporting_1874_; 
v_isExporting_1874_ = lean_ctor_get_uint8(v_env_1855_, sizeof(void*)*13);
if (v_isExporting_1874_ == 0)
{
v___y_1868_ = v___y_1865_;
goto v___jp_1867_;
}
else
{
if (v_____do__lift_1866_ == 0)
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
lean_dec(v_toBind_1864_);
lean_dec(v_inst_1863_);
lean_dec_ref(v_inst_1862_);
lean_dec_ref(v_inst_1861_);
lean_dec_ref(v_inst_1860_);
lean_dec_ref(v_inst_1859_);
lean_dec(v_n_1856_);
lean_dec_ref(v_env_1855_);
v___x_1875_ = lean_box(v___x_1858_);
v___x_1876_ = lean_apply_2(v_toPure_1857_, lean_box(0), v___x_1875_);
return v___x_1876_;
}
else
{
v___y_1868_ = v___y_1865_;
goto v___jp_1867_;
}
}
v___jp_1867_:
{
lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___f_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1869_ = lean_box(v___y_1868_);
v___x_1870_ = lean_box(v___x_1858_);
lean_inc(v_n_1856_);
v___f_1871_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1871_, 0, v_env_1855_);
lean_closure_set(v___f_1871_, 1, v_n_1856_);
lean_closure_set(v___f_1871_, 2, v_toPure_1857_);
lean_closure_set(v___f_1871_, 3, v___x_1869_);
lean_closure_set(v___f_1871_, 4, v___x_1870_);
v___x_1872_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1859_, v_inst_1860_, v_inst_1861_, v_inst_1862_, v_inst_1863_, v_n_1856_);
v___x_1873_ = lean_apply_4(v_toBind_1864_, lean_box(0), lean_box(0), v___x_1872_, v___f_1871_);
return v___x_1873_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed(lean_object* v_env_1877_, lean_object* v_n_1878_, lean_object* v_toPure_1879_, lean_object* v___x_1880_, lean_object* v_inst_1881_, lean_object* v_inst_1882_, lean_object* v_inst_1883_, lean_object* v_inst_1884_, lean_object* v_inst_1885_, lean_object* v_toBind_1886_, lean_object* v___y_1887_, lean_object* v_____do__lift_1888_){
_start:
{
uint8_t v___x_423__boxed_1889_; uint8_t v___y_429__boxed_1890_; uint8_t v_____do__lift_430__boxed_1891_; lean_object* v_res_1892_; 
v___x_423__boxed_1889_ = lean_unbox(v___x_1880_);
v___y_429__boxed_1890_ = lean_unbox(v___y_1887_);
v_____do__lift_430__boxed_1891_ = lean_unbox(v_____do__lift_1888_);
v_res_1892_ = l_Lean_isInaccessiblePrivateName___redArg___lam__1(v_env_1877_, v_n_1878_, v_toPure_1879_, v___x_423__boxed_1889_, v_inst_1881_, v_inst_1882_, v_inst_1883_, v_inst_1884_, v_inst_1885_, v_toBind_1886_, v___y_429__boxed_1890_, v_____do__lift_430__boxed_1891_);
return v_res_1892_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2(lean_object* v_n_1893_, lean_object* v_toPure_1894_, uint8_t v___x_1895_, lean_object* v_inst_1896_, lean_object* v_inst_1897_, lean_object* v_inst_1898_, lean_object* v_inst_1899_, lean_object* v_inst_1900_, lean_object* v_toBind_1901_, uint8_t v___y_1902_, lean_object* v___x_1903_, lean_object* v_env_1904_){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___f_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1905_ = lean_box(v___x_1895_);
v___x_1906_ = lean_box(v___y_1902_);
lean_inc(v_toBind_1901_);
lean_inc_ref(v_inst_1898_);
lean_inc_ref(v_inst_1896_);
v___f_1907_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed), 12, 11);
lean_closure_set(v___f_1907_, 0, v_env_1904_);
lean_closure_set(v___f_1907_, 1, v_n_1893_);
lean_closure_set(v___f_1907_, 2, v_toPure_1894_);
lean_closure_set(v___f_1907_, 3, v___x_1905_);
lean_closure_set(v___f_1907_, 4, v_inst_1896_);
lean_closure_set(v___f_1907_, 5, v_inst_1897_);
lean_closure_set(v___f_1907_, 6, v_inst_1898_);
lean_closure_set(v___f_1907_, 7, v_inst_1899_);
lean_closure_set(v___f_1907_, 8, v_inst_1900_);
lean_closure_set(v___f_1907_, 9, v_toBind_1901_);
lean_closure_set(v___f_1907_, 10, v___x_1906_);
v___x_1908_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_1909_ = l_Lean_Option_getM___redArg(v_inst_1896_, v_inst_1898_, v___x_1903_, v___x_1908_);
v___x_1910_ = lean_apply_4(v_toBind_1901_, lean_box(0), lean_box(0), v___x_1909_, v___f_1907_);
return v___x_1910_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2___boxed(lean_object* v_n_1911_, lean_object* v_toPure_1912_, lean_object* v___x_1913_, lean_object* v_inst_1914_, lean_object* v_inst_1915_, lean_object* v_inst_1916_, lean_object* v_inst_1917_, lean_object* v_inst_1918_, lean_object* v_toBind_1919_, lean_object* v___y_1920_, lean_object* v___x_1921_, lean_object* v_env_1922_){
_start:
{
uint8_t v___x_465__boxed_1923_; uint8_t v___y_471__boxed_1924_; lean_object* v_res_1925_; 
v___x_465__boxed_1923_ = lean_unbox(v___x_1913_);
v___y_471__boxed_1924_ = lean_unbox(v___y_1920_);
v_res_1925_ = l_Lean_isInaccessiblePrivateName___redArg___lam__2(v_n_1911_, v_toPure_1912_, v___x_465__boxed_1923_, v_inst_1914_, v_inst_1915_, v_inst_1916_, v_inst_1917_, v_inst_1918_, v_toBind_1919_, v___y_471__boxed_1924_, v___x_1921_, v_env_1922_);
return v_res_1925_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg(lean_object* v_inst_1926_, lean_object* v_inst_1927_, lean_object* v_inst_1928_, lean_object* v_inst_1929_, lean_object* v_inst_1930_, lean_object* v_n_1931_){
_start:
{
lean_object* v___x_1932_; uint8_t v___y_1934_; uint8_t v___x_1949_; 
v___x_1932_ = l_Lean_KVMap_instValueBool;
v___x_1949_ = l_Lean_isPrivateName(v_n_1931_);
if (v___x_1949_ == 0)
{
uint8_t v___x_1950_; 
v___x_1950_ = 1;
v___y_1934_ = v___x_1950_;
goto v___jp_1933_;
}
else
{
uint8_t v___x_1951_; 
v___x_1951_ = 0;
v___y_1934_ = v___x_1951_;
goto v___jp_1933_;
}
v___jp_1933_:
{
if (v___y_1934_ == 0)
{
lean_object* v_toApplicative_1935_; lean_object* v_toBind_1936_; lean_object* v_toPure_1937_; lean_object* v_getEnv_1938_; uint8_t v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___f_1942_; lean_object* v___x_1943_; 
v_toApplicative_1935_ = lean_ctor_get(v_inst_1928_, 0);
v_toBind_1936_ = lean_ctor_get(v_inst_1928_, 1);
lean_inc_n(v_toBind_1936_, 2);
v_toPure_1937_ = lean_ctor_get(v_toApplicative_1935_, 1);
lean_inc(v_toPure_1937_);
v_getEnv_1938_ = lean_ctor_get(v_inst_1929_, 0);
lean_inc(v_getEnv_1938_);
v___x_1939_ = 1;
v___x_1940_ = lean_box(v___x_1939_);
v___x_1941_ = lean_box(v___y_1934_);
v___f_1942_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_1942_, 0, v_n_1931_);
lean_closure_set(v___f_1942_, 1, v_toPure_1937_);
lean_closure_set(v___f_1942_, 2, v___x_1940_);
lean_closure_set(v___f_1942_, 3, v_inst_1928_);
lean_closure_set(v___f_1942_, 4, v_inst_1929_);
lean_closure_set(v___f_1942_, 5, v_inst_1930_);
lean_closure_set(v___f_1942_, 6, v_inst_1926_);
lean_closure_set(v___f_1942_, 7, v_inst_1927_);
lean_closure_set(v___f_1942_, 8, v_toBind_1936_);
lean_closure_set(v___f_1942_, 9, v___x_1941_);
lean_closure_set(v___f_1942_, 10, v___x_1932_);
v___x_1943_ = lean_apply_4(v_toBind_1936_, lean_box(0), lean_box(0), v_getEnv_1938_, v___f_1942_);
return v___x_1943_;
}
else
{
lean_object* v_toApplicative_1944_; lean_object* v_toPure_1945_; uint8_t v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; 
v_toApplicative_1944_ = lean_ctor_get(v_inst_1928_, 0);
lean_inc_ref(v_toApplicative_1944_);
lean_dec(v_n_1931_);
lean_dec_ref(v_inst_1930_);
lean_dec_ref(v_inst_1929_);
lean_dec_ref(v_inst_1928_);
lean_dec(v_inst_1927_);
lean_dec_ref(v_inst_1926_);
v_toPure_1945_ = lean_ctor_get(v_toApplicative_1944_, 1);
lean_inc(v_toPure_1945_);
lean_dec_ref(v_toApplicative_1944_);
v___x_1946_ = 0;
v___x_1947_ = lean_box(v___x_1946_);
v___x_1948_ = lean_apply_2(v_toPure_1945_, lean_box(0), v___x_1947_);
return v___x_1948_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName(lean_object* v_m_1952_, lean_object* v_inst_1953_, lean_object* v_inst_1954_, lean_object* v_inst_1955_, lean_object* v_inst_1956_, lean_object* v_inst_1957_, lean_object* v_n_1958_){
_start:
{
lean_object* v___x_1959_; 
v___x_1959_ = l_Lean_isInaccessiblePrivateName___redArg(v_inst_1953_, v_inst_1954_, v_inst_1955_, v_inst_1956_, v_inst_1957_, v_n_1958_);
return v___x_1959_;
}
}
LEAN_EXPORT uint8_t l_Lean_resolveGlobalName___redArg___lam__0(lean_object* v_x_1960_){
_start:
{
lean_object* v_fst_1961_; uint8_t v___x_1962_; 
v_fst_1961_ = lean_ctor_get(v_x_1960_, 0);
v___x_1962_ = l_Lean_isPrivateName(v_fst_1961_);
return v___x_1962_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__0___boxed(lean_object* v_x_1963_){
_start:
{
uint8_t v_res_1964_; lean_object* v_r_1965_; 
v_res_1964_ = l_Lean_resolveGlobalName___redArg___lam__0(v_x_1963_);
lean_dec_ref(v_x_1963_);
v_r_1965_ = lean_box(v_res_1964_);
return v_r_1965_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__1(lean_object* v_toPure_1966_, lean_object* v_res_1967_, lean_object* v_____r_1968_){
_start:
{
lean_object* v___x_1969_; 
v___x_1969_ = lean_apply_2(v_toPure_1966_, lean_box(0), v_res_1967_);
return v___x_1969_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2(uint8_t v_enableLog_1970_, lean_object* v_toPure_1971_, lean_object* v_res_1972_, lean_object* v___f_1973_, lean_object* v_inst_1974_, lean_object* v_inst_1975_, lean_object* v_inst_1976_, lean_object* v_inst_1977_, lean_object* v_inst_1978_, lean_object* v_toBind_1979_, lean_object* v___f_1980_, lean_object* v_____do__lift_1981_){
_start:
{
if (v_enableLog_1970_ == 0)
{
lean_object* v___x_1982_; 
lean_dec(v___f_1980_);
lean_dec(v_toBind_1979_);
lean_dec(v_inst_1978_);
lean_dec_ref(v_inst_1977_);
lean_dec_ref(v_inst_1976_);
lean_dec_ref(v_inst_1975_);
lean_dec_ref(v_inst_1974_);
lean_dec_ref(v___f_1973_);
v___x_1982_ = lean_apply_2(v_toPure_1971_, lean_box(0), v_res_1972_);
return v___x_1982_;
}
else
{
uint8_t v_isExporting_1983_; 
v_isExporting_1983_ = lean_ctor_get_uint8(v_____do__lift_1981_, sizeof(void*)*13);
if (v_isExporting_1983_ == 0)
{
lean_object* v___x_1984_; 
lean_dec(v___f_1980_);
lean_dec(v_toBind_1979_);
lean_dec(v_inst_1978_);
lean_dec_ref(v_inst_1977_);
lean_dec_ref(v_inst_1976_);
lean_dec_ref(v_inst_1975_);
lean_dec_ref(v_inst_1974_);
lean_dec_ref(v___f_1973_);
v___x_1984_ = lean_apply_2(v_toPure_1971_, lean_box(0), v_res_1972_);
return v___x_1984_;
}
else
{
lean_object* v___x_1985_; 
lean_inc(v_res_1972_);
v___x_1985_ = l_List_find_x3f___redArg(v___f_1973_, v_res_1972_);
if (lean_obj_tag(v___x_1985_) == 1)
{
lean_object* v_val_1986_; lean_object* v_fst_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; 
lean_dec(v_res_1972_);
lean_dec(v_toPure_1971_);
v_val_1986_ = lean_ctor_get(v___x_1985_, 0);
lean_inc(v_val_1986_);
lean_dec_ref_known(v___x_1985_, 1);
v_fst_1987_ = lean_ctor_get(v_val_1986_, 0);
lean_inc(v_fst_1987_);
lean_dec(v_val_1986_);
v___x_1988_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1974_, v_inst_1975_, v_inst_1976_, v_inst_1977_, v_inst_1978_, v_fst_1987_);
v___x_1989_ = lean_apply_4(v_toBind_1979_, lean_box(0), lean_box(0), v___x_1988_, v___f_1980_);
return v___x_1989_;
}
else
{
lean_object* v___x_1990_; 
lean_dec(v___x_1985_);
lean_dec(v___f_1980_);
lean_dec(v_toBind_1979_);
lean_dec(v_inst_1978_);
lean_dec_ref(v_inst_1977_);
lean_dec_ref(v_inst_1976_);
lean_dec_ref(v_inst_1975_);
lean_dec_ref(v_inst_1974_);
v___x_1990_ = lean_apply_2(v_toPure_1971_, lean_box(0), v_res_1972_);
return v___x_1990_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2___boxed(lean_object* v_enableLog_1991_, lean_object* v_toPure_1992_, lean_object* v_res_1993_, lean_object* v___f_1994_, lean_object* v_inst_1995_, lean_object* v_inst_1996_, lean_object* v_inst_1997_, lean_object* v_inst_1998_, lean_object* v_inst_1999_, lean_object* v_toBind_2000_, lean_object* v___f_2001_, lean_object* v_____do__lift_2002_){
_start:
{
uint8_t v_enableLog_boxed_2003_; lean_object* v_res_2004_; 
v_enableLog_boxed_2003_ = lean_unbox(v_enableLog_1991_);
v_res_2004_ = l_Lean_resolveGlobalName___redArg___lam__2(v_enableLog_boxed_2003_, v_toPure_1992_, v_res_1993_, v___f_1994_, v_inst_1995_, v_inst_1996_, v_inst_1997_, v_inst_1998_, v_inst_1999_, v_toBind_2000_, v___f_2001_, v_____do__lift_2002_);
lean_dec_ref(v_____do__lift_2002_);
return v_res_2004_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3(lean_object* v_____do__lift_2005_, lean_object* v_____do__lift_2006_, lean_object* v_____do__lift_2007_, lean_object* v_id_2008_, lean_object* v_toPure_2009_, uint8_t v_enableLog_2010_, lean_object* v___f_2011_, lean_object* v_inst_2012_, lean_object* v_inst_2013_, lean_object* v_inst_2014_, lean_object* v_inst_2015_, lean_object* v_inst_2016_, lean_object* v_toBind_2017_, lean_object* v_getEnv_2018_, lean_object* v_____do__lift_2019_){
_start:
{
lean_object* v_res_2020_; lean_object* v___f_2021_; lean_object* v___x_2022_; lean_object* v___f_2023_; lean_object* v___x_2024_; 
v_res_2020_ = l_Lean_ResolveName_resolveGlobalName(v_____do__lift_2005_, v_____do__lift_2006_, v_____do__lift_2007_, v_____do__lift_2019_, v_id_2008_);
lean_inc(v_res_2020_);
lean_inc(v_toPure_2009_);
v___f_2021_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2021_, 0, v_toPure_2009_);
lean_closure_set(v___f_2021_, 1, v_res_2020_);
v___x_2022_ = lean_box(v_enableLog_2010_);
lean_inc(v_toBind_2017_);
v___f_2023_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_2023_, 0, v___x_2022_);
lean_closure_set(v___f_2023_, 1, v_toPure_2009_);
lean_closure_set(v___f_2023_, 2, v_res_2020_);
lean_closure_set(v___f_2023_, 3, v___f_2011_);
lean_closure_set(v___f_2023_, 4, v_inst_2012_);
lean_closure_set(v___f_2023_, 5, v_inst_2013_);
lean_closure_set(v___f_2023_, 6, v_inst_2014_);
lean_closure_set(v___f_2023_, 7, v_inst_2015_);
lean_closure_set(v___f_2023_, 8, v_inst_2016_);
lean_closure_set(v___f_2023_, 9, v_toBind_2017_);
lean_closure_set(v___f_2023_, 10, v___f_2021_);
v___x_2024_ = lean_apply_4(v_toBind_2017_, lean_box(0), lean_box(0), v_getEnv_2018_, v___f_2023_);
return v___x_2024_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3___boxed(lean_object* v_____do__lift_2025_, lean_object* v_____do__lift_2026_, lean_object* v_____do__lift_2027_, lean_object* v_id_2028_, lean_object* v_toPure_2029_, lean_object* v_enableLog_2030_, lean_object* v___f_2031_, lean_object* v_inst_2032_, lean_object* v_inst_2033_, lean_object* v_inst_2034_, lean_object* v_inst_2035_, lean_object* v_inst_2036_, lean_object* v_toBind_2037_, lean_object* v_getEnv_2038_, lean_object* v_____do__lift_2039_){
_start:
{
uint8_t v_enableLog_boxed_2040_; lean_object* v_res_2041_; 
v_enableLog_boxed_2040_ = lean_unbox(v_enableLog_2030_);
v_res_2041_ = l_Lean_resolveGlobalName___redArg___lam__3(v_____do__lift_2025_, v_____do__lift_2026_, v_____do__lift_2027_, v_id_2028_, v_toPure_2029_, v_enableLog_boxed_2040_, v___f_2031_, v_inst_2032_, v_inst_2033_, v_inst_2034_, v_inst_2035_, v_inst_2036_, v_toBind_2037_, v_getEnv_2038_, v_____do__lift_2039_);
lean_dec_ref(v_____do__lift_2026_);
lean_dec_ref(v_____do__lift_2025_);
return v_res_2041_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4(lean_object* v_____do__lift_2042_, lean_object* v_____do__lift_2043_, lean_object* v_id_2044_, lean_object* v_toPure_2045_, uint8_t v_enableLog_2046_, lean_object* v___f_2047_, lean_object* v_inst_2048_, lean_object* v_inst_2049_, lean_object* v_inst_2050_, lean_object* v_inst_2051_, lean_object* v_inst_2052_, lean_object* v_toBind_2053_, lean_object* v_getEnv_2054_, lean_object* v_getOpenDecls_2055_, lean_object* v_____do__lift_2056_){
_start:
{
lean_object* v___x_2057_; lean_object* v___f_2058_; lean_object* v___x_2059_; 
v___x_2057_ = lean_box(v_enableLog_2046_);
lean_inc(v_toBind_2053_);
v___f_2058_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__3___boxed), 15, 14);
lean_closure_set(v___f_2058_, 0, v_____do__lift_2042_);
lean_closure_set(v___f_2058_, 1, v_____do__lift_2043_);
lean_closure_set(v___f_2058_, 2, v_____do__lift_2056_);
lean_closure_set(v___f_2058_, 3, v_id_2044_);
lean_closure_set(v___f_2058_, 4, v_toPure_2045_);
lean_closure_set(v___f_2058_, 5, v___x_2057_);
lean_closure_set(v___f_2058_, 6, v___f_2047_);
lean_closure_set(v___f_2058_, 7, v_inst_2048_);
lean_closure_set(v___f_2058_, 8, v_inst_2049_);
lean_closure_set(v___f_2058_, 9, v_inst_2050_);
lean_closure_set(v___f_2058_, 10, v_inst_2051_);
lean_closure_set(v___f_2058_, 11, v_inst_2052_);
lean_closure_set(v___f_2058_, 12, v_toBind_2053_);
lean_closure_set(v___f_2058_, 13, v_getEnv_2054_);
v___x_2059_ = lean_apply_4(v_toBind_2053_, lean_box(0), lean_box(0), v_getOpenDecls_2055_, v___f_2058_);
return v___x_2059_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4___boxed(lean_object* v_____do__lift_2060_, lean_object* v_____do__lift_2061_, lean_object* v_id_2062_, lean_object* v_toPure_2063_, lean_object* v_enableLog_2064_, lean_object* v___f_2065_, lean_object* v_inst_2066_, lean_object* v_inst_2067_, lean_object* v_inst_2068_, lean_object* v_inst_2069_, lean_object* v_inst_2070_, lean_object* v_toBind_2071_, lean_object* v_getEnv_2072_, lean_object* v_getOpenDecls_2073_, lean_object* v_____do__lift_2074_){
_start:
{
uint8_t v_enableLog_boxed_2075_; lean_object* v_res_2076_; 
v_enableLog_boxed_2075_ = lean_unbox(v_enableLog_2064_);
v_res_2076_ = l_Lean_resolveGlobalName___redArg___lam__4(v_____do__lift_2060_, v_____do__lift_2061_, v_id_2062_, v_toPure_2063_, v_enableLog_boxed_2075_, v___f_2065_, v_inst_2066_, v_inst_2067_, v_inst_2068_, v_inst_2069_, v_inst_2070_, v_toBind_2071_, v_getEnv_2072_, v_getOpenDecls_2073_, v_____do__lift_2074_);
return v_res_2076_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5(lean_object* v_inst_2077_, lean_object* v_____do__lift_2078_, lean_object* v_id_2079_, lean_object* v_toPure_2080_, uint8_t v_enableLog_2081_, lean_object* v___f_2082_, lean_object* v_inst_2083_, lean_object* v_inst_2084_, lean_object* v_inst_2085_, lean_object* v_inst_2086_, lean_object* v_inst_2087_, lean_object* v_toBind_2088_, lean_object* v_getEnv_2089_, lean_object* v_____do__lift_2090_){
_start:
{
lean_object* v_getCurrNamespace_2091_; lean_object* v_getOpenDecls_2092_; lean_object* v___x_2093_; lean_object* v___f_2094_; lean_object* v___x_2095_; 
v_getCurrNamespace_2091_ = lean_ctor_get(v_inst_2077_, 0);
lean_inc(v_getCurrNamespace_2091_);
v_getOpenDecls_2092_ = lean_ctor_get(v_inst_2077_, 1);
lean_inc(v_getOpenDecls_2092_);
lean_dec_ref(v_inst_2077_);
v___x_2093_ = lean_box(v_enableLog_2081_);
lean_inc(v_toBind_2088_);
v___f_2094_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__4___boxed), 15, 14);
lean_closure_set(v___f_2094_, 0, v_____do__lift_2078_);
lean_closure_set(v___f_2094_, 1, v_____do__lift_2090_);
lean_closure_set(v___f_2094_, 2, v_id_2079_);
lean_closure_set(v___f_2094_, 3, v_toPure_2080_);
lean_closure_set(v___f_2094_, 4, v___x_2093_);
lean_closure_set(v___f_2094_, 5, v___f_2082_);
lean_closure_set(v___f_2094_, 6, v_inst_2083_);
lean_closure_set(v___f_2094_, 7, v_inst_2084_);
lean_closure_set(v___f_2094_, 8, v_inst_2085_);
lean_closure_set(v___f_2094_, 9, v_inst_2086_);
lean_closure_set(v___f_2094_, 10, v_inst_2087_);
lean_closure_set(v___f_2094_, 11, v_toBind_2088_);
lean_closure_set(v___f_2094_, 12, v_getEnv_2089_);
lean_closure_set(v___f_2094_, 13, v_getOpenDecls_2092_);
v___x_2095_ = lean_apply_4(v_toBind_2088_, lean_box(0), lean_box(0), v_getCurrNamespace_2091_, v___f_2094_);
return v___x_2095_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5___boxed(lean_object* v_inst_2096_, lean_object* v_____do__lift_2097_, lean_object* v_id_2098_, lean_object* v_toPure_2099_, lean_object* v_enableLog_2100_, lean_object* v___f_2101_, lean_object* v_inst_2102_, lean_object* v_inst_2103_, lean_object* v_inst_2104_, lean_object* v_inst_2105_, lean_object* v_inst_2106_, lean_object* v_toBind_2107_, lean_object* v_getEnv_2108_, lean_object* v_____do__lift_2109_){
_start:
{
uint8_t v_enableLog_boxed_2110_; lean_object* v_res_2111_; 
v_enableLog_boxed_2110_ = lean_unbox(v_enableLog_2100_);
v_res_2111_ = l_Lean_resolveGlobalName___redArg___lam__5(v_inst_2096_, v_____do__lift_2097_, v_id_2098_, v_toPure_2099_, v_enableLog_boxed_2110_, v___f_2101_, v_inst_2102_, v_inst_2103_, v_inst_2104_, v_inst_2105_, v_inst_2106_, v_toBind_2107_, v_getEnv_2108_, v_____do__lift_2109_);
return v_res_2111_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6(lean_object* v_inst_2112_, lean_object* v_inst_2113_, lean_object* v_id_2114_, lean_object* v_toPure_2115_, uint8_t v_enableLog_2116_, lean_object* v___f_2117_, lean_object* v_inst_2118_, lean_object* v_inst_2119_, lean_object* v_inst_2120_, lean_object* v_inst_2121_, lean_object* v_toBind_2122_, lean_object* v_getEnv_2123_, lean_object* v_____do__lift_2124_){
_start:
{
lean_object* v_getOptions_2125_; lean_object* v___x_2126_; lean_object* v___f_2127_; lean_object* v___x_2128_; 
v_getOptions_2125_ = lean_ctor_get(v_inst_2112_, 0);
lean_inc(v_getOptions_2125_);
v___x_2126_ = lean_box(v_enableLog_2116_);
lean_inc(v_toBind_2122_);
v___f_2127_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_2127_, 0, v_inst_2113_);
lean_closure_set(v___f_2127_, 1, v_____do__lift_2124_);
lean_closure_set(v___f_2127_, 2, v_id_2114_);
lean_closure_set(v___f_2127_, 3, v_toPure_2115_);
lean_closure_set(v___f_2127_, 4, v___x_2126_);
lean_closure_set(v___f_2127_, 5, v___f_2117_);
lean_closure_set(v___f_2127_, 6, v_inst_2118_);
lean_closure_set(v___f_2127_, 7, v_inst_2119_);
lean_closure_set(v___f_2127_, 8, v_inst_2112_);
lean_closure_set(v___f_2127_, 9, v_inst_2120_);
lean_closure_set(v___f_2127_, 10, v_inst_2121_);
lean_closure_set(v___f_2127_, 11, v_toBind_2122_);
lean_closure_set(v___f_2127_, 12, v_getEnv_2123_);
v___x_2128_ = lean_apply_4(v_toBind_2122_, lean_box(0), lean_box(0), v_getOptions_2125_, v___f_2127_);
return v___x_2128_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6___boxed(lean_object* v_inst_2129_, lean_object* v_inst_2130_, lean_object* v_id_2131_, lean_object* v_toPure_2132_, lean_object* v_enableLog_2133_, lean_object* v___f_2134_, lean_object* v_inst_2135_, lean_object* v_inst_2136_, lean_object* v_inst_2137_, lean_object* v_inst_2138_, lean_object* v_toBind_2139_, lean_object* v_getEnv_2140_, lean_object* v_____do__lift_2141_){
_start:
{
uint8_t v_enableLog_boxed_2142_; lean_object* v_res_2143_; 
v_enableLog_boxed_2142_ = lean_unbox(v_enableLog_2133_);
v_res_2143_ = l_Lean_resolveGlobalName___redArg___lam__6(v_inst_2129_, v_inst_2130_, v_id_2131_, v_toPure_2132_, v_enableLog_boxed_2142_, v___f_2134_, v_inst_2135_, v_inst_2136_, v_inst_2137_, v_inst_2138_, v_toBind_2139_, v_getEnv_2140_, v_____do__lift_2141_);
return v_res_2143_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg(lean_object* v_inst_2145_, lean_object* v_inst_2146_, lean_object* v_inst_2147_, lean_object* v_inst_2148_, lean_object* v_inst_2149_, lean_object* v_inst_2150_, lean_object* v_id_2151_, uint8_t v_enableLog_2152_){
_start:
{
lean_object* v_toApplicative_2153_; lean_object* v_toBind_2154_; lean_object* v_getEnv_2155_; lean_object* v_toPure_2156_; lean_object* v___f_2157_; lean_object* v___x_2158_; lean_object* v___f_2159_; lean_object* v___x_2160_; 
v_toApplicative_2153_ = lean_ctor_get(v_inst_2145_, 0);
v_toBind_2154_ = lean_ctor_get(v_inst_2145_, 1);
lean_inc_n(v_toBind_2154_, 2);
v_getEnv_2155_ = lean_ctor_get(v_inst_2147_, 0);
lean_inc_n(v_getEnv_2155_, 2);
v_toPure_2156_ = lean_ctor_get(v_toApplicative_2153_, 1);
lean_inc(v_toPure_2156_);
v___f_2157_ = ((lean_object*)(l_Lean_resolveGlobalName___redArg___closed__0));
v___x_2158_ = lean_box(v_enableLog_2152_);
v___f_2159_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__6___boxed), 13, 12);
lean_closure_set(v___f_2159_, 0, v_inst_2148_);
lean_closure_set(v___f_2159_, 1, v_inst_2146_);
lean_closure_set(v___f_2159_, 2, v_id_2151_);
lean_closure_set(v___f_2159_, 3, v_toPure_2156_);
lean_closure_set(v___f_2159_, 4, v___x_2158_);
lean_closure_set(v___f_2159_, 5, v___f_2157_);
lean_closure_set(v___f_2159_, 6, v_inst_2145_);
lean_closure_set(v___f_2159_, 7, v_inst_2147_);
lean_closure_set(v___f_2159_, 8, v_inst_2149_);
lean_closure_set(v___f_2159_, 9, v_inst_2150_);
lean_closure_set(v___f_2159_, 10, v_toBind_2154_);
lean_closure_set(v___f_2159_, 11, v_getEnv_2155_);
v___x_2160_ = lean_apply_4(v_toBind_2154_, lean_box(0), lean_box(0), v_getEnv_2155_, v___f_2159_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___boxed(lean_object* v_inst_2161_, lean_object* v_inst_2162_, lean_object* v_inst_2163_, lean_object* v_inst_2164_, lean_object* v_inst_2165_, lean_object* v_inst_2166_, lean_object* v_id_2167_, lean_object* v_enableLog_2168_){
_start:
{
uint8_t v_enableLog_boxed_2169_; lean_object* v_res_2170_; 
v_enableLog_boxed_2169_ = lean_unbox(v_enableLog_2168_);
v_res_2170_ = l_Lean_resolveGlobalName___redArg(v_inst_2161_, v_inst_2162_, v_inst_2163_, v_inst_2164_, v_inst_2165_, v_inst_2166_, v_id_2167_, v_enableLog_boxed_2169_);
return v_res_2170_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName(lean_object* v_m_2171_, lean_object* v_inst_2172_, lean_object* v_inst_2173_, lean_object* v_inst_2174_, lean_object* v_inst_2175_, lean_object* v_inst_2176_, lean_object* v_inst_2177_, lean_object* v_id_2178_, uint8_t v_enableLog_2179_){
_start:
{
lean_object* v___x_2180_; 
v___x_2180_ = l_Lean_resolveGlobalName___redArg(v_inst_2172_, v_inst_2173_, v_inst_2174_, v_inst_2175_, v_inst_2176_, v_inst_2177_, v_id_2178_, v_enableLog_2179_);
return v___x_2180_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___boxed(lean_object* v_m_2181_, lean_object* v_inst_2182_, lean_object* v_inst_2183_, lean_object* v_inst_2184_, lean_object* v_inst_2185_, lean_object* v_inst_2186_, lean_object* v_inst_2187_, lean_object* v_id_2188_, lean_object* v_enableLog_2189_){
_start:
{
uint8_t v_enableLog_boxed_2190_; lean_object* v_res_2191_; 
v_enableLog_boxed_2190_ = lean_unbox(v_enableLog_2189_);
v_res_2191_ = l_Lean_resolveGlobalName(v_m_2181_, v_inst_2182_, v_inst_2183_, v_inst_2184_, v_inst_2185_, v_inst_2186_, v_inst_2187_, v_id_2188_, v_enableLog_boxed_2190_);
return v_res_2191_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__0(lean_object* v_toPure_2192_, lean_object* v_nss_2193_, lean_object* v_____r_2194_){
_start:
{
lean_object* v___x_2195_; 
v___x_2195_ = lean_apply_2(v_toPure_2192_, lean_box(0), v_nss_2193_);
return v___x_2195_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1(lean_object* v_____do__lift_2198_, lean_object* v_____do__lift_2199_, lean_object* v_id_2200_, uint8_t v_allowEmpty_2201_, lean_object* v_toPure_2202_, lean_object* v_inst_2203_, lean_object* v_inst_2204_, lean_object* v_toBind_2205_, lean_object* v_____do__lift_2206_){
_start:
{
lean_object* v_nss_2207_; 
lean_inc(v_id_2200_);
v_nss_2207_ = l_Lean_ResolveName_resolveNamespace(v_____do__lift_2198_, v_____do__lift_2199_, v_____do__lift_2206_, v_id_2200_);
if (v_allowEmpty_2201_ == 0)
{
uint8_t v___x_2208_; 
v___x_2208_ = l_List_isEmpty___redArg(v_nss_2207_);
if (v___x_2208_ == 0)
{
lean_object* v___x_2209_; 
lean_dec(v_toBind_2205_);
lean_dec_ref(v_inst_2204_);
lean_dec_ref(v_inst_2203_);
lean_dec(v_id_2200_);
v___x_2209_ = lean_apply_2(v_toPure_2202_, lean_box(0), v_nss_2207_);
return v___x_2209_;
}
else
{
lean_object* v___f_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___f_2210_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2210_, 0, v_toPure_2202_);
lean_closure_set(v___f_2210_, 1, v_nss_2207_);
v___x_2211_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__0));
v___x_2212_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_id_2200_, v___x_2208_);
v___x_2213_ = lean_string_append(v___x_2211_, v___x_2212_);
lean_dec_ref(v___x_2212_);
v___x_2214_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1));
v___x_2215_ = lean_string_append(v___x_2213_, v___x_2214_);
v___x_2216_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
v___x_2217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
v___x_2218_ = l_Lean_throwError___redArg(v_inst_2203_, v_inst_2204_, v___x_2217_);
v___x_2219_ = lean_apply_4(v_toBind_2205_, lean_box(0), lean_box(0), v___x_2218_, v___f_2210_);
return v___x_2219_;
}
}
else
{
lean_object* v___x_2220_; 
lean_dec(v_toBind_2205_);
lean_dec_ref(v_inst_2204_);
lean_dec_ref(v_inst_2203_);
lean_dec(v_id_2200_);
v___x_2220_ = lean_apply_2(v_toPure_2202_, lean_box(0), v_nss_2207_);
return v___x_2220_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1___boxed(lean_object* v_____do__lift_2221_, lean_object* v_____do__lift_2222_, lean_object* v_id_2223_, lean_object* v_allowEmpty_2224_, lean_object* v_toPure_2225_, lean_object* v_inst_2226_, lean_object* v_inst_2227_, lean_object* v_toBind_2228_, lean_object* v_____do__lift_2229_){
_start:
{
uint8_t v_allowEmpty_boxed_2230_; lean_object* v_res_2231_; 
v_allowEmpty_boxed_2230_ = lean_unbox(v_allowEmpty_2224_);
v_res_2231_ = l_Lean_resolveNamespaceCore___redArg___lam__1(v_____do__lift_2221_, v_____do__lift_2222_, v_id_2223_, v_allowEmpty_boxed_2230_, v_toPure_2225_, v_inst_2226_, v_inst_2227_, v_toBind_2228_, v_____do__lift_2229_);
lean_dec_ref(v_____do__lift_2221_);
return v_res_2231_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2(lean_object* v_____do__lift_2232_, lean_object* v_id_2233_, uint8_t v_allowEmpty_2234_, lean_object* v_toPure_2235_, lean_object* v_inst_2236_, lean_object* v_inst_2237_, lean_object* v_toBind_2238_, lean_object* v_getOpenDecls_2239_, lean_object* v_____do__lift_2240_){
_start:
{
lean_object* v___x_2241_; lean_object* v___f_2242_; lean_object* v___x_2243_; 
v___x_2241_ = lean_box(v_allowEmpty_2234_);
lean_inc(v_toBind_2238_);
v___f_2242_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_2242_, 0, v_____do__lift_2232_);
lean_closure_set(v___f_2242_, 1, v_____do__lift_2240_);
lean_closure_set(v___f_2242_, 2, v_id_2233_);
lean_closure_set(v___f_2242_, 3, v___x_2241_);
lean_closure_set(v___f_2242_, 4, v_toPure_2235_);
lean_closure_set(v___f_2242_, 5, v_inst_2236_);
lean_closure_set(v___f_2242_, 6, v_inst_2237_);
lean_closure_set(v___f_2242_, 7, v_toBind_2238_);
v___x_2243_ = lean_apply_4(v_toBind_2238_, lean_box(0), lean_box(0), v_getOpenDecls_2239_, v___f_2242_);
return v___x_2243_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2___boxed(lean_object* v_____do__lift_2244_, lean_object* v_id_2245_, lean_object* v_allowEmpty_2246_, lean_object* v_toPure_2247_, lean_object* v_inst_2248_, lean_object* v_inst_2249_, lean_object* v_toBind_2250_, lean_object* v_getOpenDecls_2251_, lean_object* v_____do__lift_2252_){
_start:
{
uint8_t v_allowEmpty_boxed_2253_; lean_object* v_res_2254_; 
v_allowEmpty_boxed_2253_ = lean_unbox(v_allowEmpty_2246_);
v_res_2254_ = l_Lean_resolveNamespaceCore___redArg___lam__2(v_____do__lift_2244_, v_id_2245_, v_allowEmpty_boxed_2253_, v_toPure_2247_, v_inst_2248_, v_inst_2249_, v_toBind_2250_, v_getOpenDecls_2251_, v_____do__lift_2252_);
return v_res_2254_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3(lean_object* v_inst_2255_, lean_object* v_id_2256_, uint8_t v_allowEmpty_2257_, lean_object* v_toPure_2258_, lean_object* v_inst_2259_, lean_object* v_inst_2260_, lean_object* v_toBind_2261_, lean_object* v_____do__lift_2262_){
_start:
{
lean_object* v_getCurrNamespace_2263_; lean_object* v_getOpenDecls_2264_; lean_object* v___x_2265_; lean_object* v___f_2266_; lean_object* v___x_2267_; 
v_getCurrNamespace_2263_ = lean_ctor_get(v_inst_2255_, 0);
lean_inc(v_getCurrNamespace_2263_);
v_getOpenDecls_2264_ = lean_ctor_get(v_inst_2255_, 1);
lean_inc(v_getOpenDecls_2264_);
lean_dec_ref(v_inst_2255_);
v___x_2265_ = lean_box(v_allowEmpty_2257_);
lean_inc(v_toBind_2261_);
v___f_2266_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_2266_, 0, v_____do__lift_2262_);
lean_closure_set(v___f_2266_, 1, v_id_2256_);
lean_closure_set(v___f_2266_, 2, v___x_2265_);
lean_closure_set(v___f_2266_, 3, v_toPure_2258_);
lean_closure_set(v___f_2266_, 4, v_inst_2259_);
lean_closure_set(v___f_2266_, 5, v_inst_2260_);
lean_closure_set(v___f_2266_, 6, v_toBind_2261_);
lean_closure_set(v___f_2266_, 7, v_getOpenDecls_2264_);
v___x_2267_ = lean_apply_4(v_toBind_2261_, lean_box(0), lean_box(0), v_getCurrNamespace_2263_, v___f_2266_);
return v___x_2267_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3___boxed(lean_object* v_inst_2268_, lean_object* v_id_2269_, lean_object* v_allowEmpty_2270_, lean_object* v_toPure_2271_, lean_object* v_inst_2272_, lean_object* v_inst_2273_, lean_object* v_toBind_2274_, lean_object* v_____do__lift_2275_){
_start:
{
uint8_t v_allowEmpty_boxed_2276_; lean_object* v_res_2277_; 
v_allowEmpty_boxed_2276_ = lean_unbox(v_allowEmpty_2270_);
v_res_2277_ = l_Lean_resolveNamespaceCore___redArg___lam__3(v_inst_2268_, v_id_2269_, v_allowEmpty_boxed_2276_, v_toPure_2271_, v_inst_2272_, v_inst_2273_, v_toBind_2274_, v_____do__lift_2275_);
return v_res_2277_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg(lean_object* v_inst_2278_, lean_object* v_inst_2279_, lean_object* v_inst_2280_, lean_object* v_inst_2281_, lean_object* v_id_2282_, uint8_t v_allowEmpty_2283_){
_start:
{
lean_object* v_toApplicative_2284_; lean_object* v_toBind_2285_; lean_object* v_getEnv_2286_; lean_object* v_toPure_2287_; lean_object* v___x_2288_; lean_object* v___f_2289_; lean_object* v___x_2290_; 
v_toApplicative_2284_ = lean_ctor_get(v_inst_2278_, 0);
v_toBind_2285_ = lean_ctor_get(v_inst_2278_, 1);
lean_inc_n(v_toBind_2285_, 2);
v_getEnv_2286_ = lean_ctor_get(v_inst_2280_, 0);
lean_inc(v_getEnv_2286_);
lean_dec_ref(v_inst_2280_);
v_toPure_2287_ = lean_ctor_get(v_toApplicative_2284_, 1);
lean_inc(v_toPure_2287_);
v___x_2288_ = lean_box(v_allowEmpty_2283_);
v___f_2289_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_2289_, 0, v_inst_2279_);
lean_closure_set(v___f_2289_, 1, v_id_2282_);
lean_closure_set(v___f_2289_, 2, v___x_2288_);
lean_closure_set(v___f_2289_, 3, v_toPure_2287_);
lean_closure_set(v___f_2289_, 4, v_inst_2278_);
lean_closure_set(v___f_2289_, 5, v_inst_2281_);
lean_closure_set(v___f_2289_, 6, v_toBind_2285_);
v___x_2290_ = lean_apply_4(v_toBind_2285_, lean_box(0), lean_box(0), v_getEnv_2286_, v___f_2289_);
return v___x_2290_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___boxed(lean_object* v_inst_2291_, lean_object* v_inst_2292_, lean_object* v_inst_2293_, lean_object* v_inst_2294_, lean_object* v_id_2295_, lean_object* v_allowEmpty_2296_){
_start:
{
uint8_t v_allowEmpty_boxed_2297_; lean_object* v_res_2298_; 
v_allowEmpty_boxed_2297_ = lean_unbox(v_allowEmpty_2296_);
v_res_2298_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2291_, v_inst_2292_, v_inst_2293_, v_inst_2294_, v_id_2295_, v_allowEmpty_boxed_2297_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore(lean_object* v_m_2299_, lean_object* v_inst_2300_, lean_object* v_inst_2301_, lean_object* v_inst_2302_, lean_object* v_inst_2303_, lean_object* v_id_2304_, uint8_t v_allowEmpty_2305_){
_start:
{
lean_object* v___x_2306_; 
v___x_2306_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2300_, v_inst_2301_, v_inst_2302_, v_inst_2303_, v_id_2304_, v_allowEmpty_2305_);
return v___x_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___boxed(lean_object* v_m_2307_, lean_object* v_inst_2308_, lean_object* v_inst_2309_, lean_object* v_inst_2310_, lean_object* v_inst_2311_, lean_object* v_id_2312_, lean_object* v_allowEmpty_2313_){
_start:
{
uint8_t v_allowEmpty_boxed_2314_; lean_object* v_res_2315_; 
v_allowEmpty_boxed_2314_ = lean_unbox(v_allowEmpty_2313_);
v_res_2315_ = l_Lean_resolveNamespaceCore(v_m_2307_, v_inst_2308_, v_inst_2309_, v_inst_2310_, v_inst_2311_, v_id_2312_, v_allowEmpty_boxed_2314_);
return v_res_2315_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__0(lean_object* v_x_2316_){
_start:
{
if (lean_ptr_tag(v_x_2316_) == 0)
{
lean_object* v_ns_2317_; lean_object* v___x_2319_; uint8_t v_isShared_2320_; uint8_t v_isSharedCheck_2324_; 
v_ns_2317_ = lean_ctor_get(v_x_2316_, 0);
v_isSharedCheck_2324_ = !lean_is_exclusive(v_x_2316_);
if (v_isSharedCheck_2324_ == 0)
{
v___x_2319_ = v_x_2316_;
v_isShared_2320_ = v_isSharedCheck_2324_;
goto v_resetjp_2318_;
}
else
{
lean_inc(v_ns_2317_);
lean_dec(v_x_2316_);
v___x_2319_ = lean_box(0);
v_isShared_2320_ = v_isSharedCheck_2324_;
goto v_resetjp_2318_;
}
v_resetjp_2318_:
{
lean_object* v___x_2322_; 
if (v_isShared_2320_ == 0)
{
lean_ctor_set_tag(v___x_2319_, 1);
v___x_2322_ = v___x_2319_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v_ns_2317_);
v___x_2322_ = v_reuseFailAlloc_2323_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
return v___x_2322_;
}
}
}
else
{
lean_object* v___x_2325_; 
lean_dec_ref(v_x_2316_);
v___x_2325_ = lean_box(0);
return v___x_2325_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1(lean_object* v_x_2326_, lean_object* v_withRef_2327_, lean_object* v___x_2328_, lean_object* v_oldRef_2329_){
_start:
{
lean_object* v_ref_2330_; lean_object* v___x_2331_; 
v_ref_2330_ = l_Lean_replaceRef(v_x_2326_, v_oldRef_2329_);
v___x_2331_ = lean_apply_3(v_withRef_2327_, lean_box(0), v_ref_2330_, v___x_2328_);
return v___x_2331_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1___boxed(lean_object* v_x_2332_, lean_object* v_withRef_2333_, lean_object* v___x_2334_, lean_object* v_oldRef_2335_){
_start:
{
lean_object* v_res_2336_; 
v_res_2336_ = l_Lean_resolveNamespace___redArg___lam__1(v_x_2332_, v_withRef_2333_, v___x_2334_, v_oldRef_2335_);
lean_dec(v_oldRef_2335_);
lean_dec(v_x_2332_);
return v_res_2336_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg(lean_object* v_inst_2345_, lean_object* v_inst_2346_, lean_object* v_inst_2347_, lean_object* v_inst_2348_, lean_object* v_x_2349_){
_start:
{
if (lean_obj_tag(v_x_2349_) == 3)
{
lean_object* v_toApplicative_2350_; lean_object* v_toBind_2351_; lean_object* v_toPure_2352_; lean_object* v_toMonadRef_2353_; lean_object* v_val_2354_; lean_object* v_preresolved_2355_; lean_object* v___f_2356_; lean_object* v___x_2357_; lean_object* v_pre_2358_; uint8_t v___x_2359_; 
v_toApplicative_2350_ = lean_ctor_get(v_inst_2345_, 0);
v_toBind_2351_ = lean_ctor_get(v_inst_2345_, 1);
lean_inc(v_toBind_2351_);
v_toPure_2352_ = lean_ctor_get(v_toApplicative_2350_, 1);
v_toMonadRef_2353_ = lean_ctor_get(v_inst_2348_, 1);
v_val_2354_ = lean_ctor_get(v_x_2349_, 2);
v_preresolved_2355_ = lean_ctor_get(v_x_2349_, 3);
v___f_2356_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__0));
v___x_2357_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
lean_inc(v_preresolved_2355_);
v_pre_2358_ = l_List_filterMapTR_go___redArg(v___f_2356_, v_preresolved_2355_, v___x_2357_);
v___x_2359_ = l_List_isEmpty___redArg(v_pre_2358_);
if (v___x_2359_ == 0)
{
lean_object* v___x_2360_; 
lean_inc(v_toPure_2352_);
lean_dec(v_toBind_2351_);
lean_dec_ref_known(v_x_2349_, 4);
lean_dec_ref(v_inst_2348_);
lean_dec_ref(v_inst_2347_);
lean_dec_ref(v_inst_2346_);
lean_dec_ref(v_inst_2345_);
v___x_2360_ = lean_apply_2(v_toPure_2352_, lean_box(0), v_pre_2358_);
return v___x_2360_;
}
else
{
lean_object* v_getRef_2361_; lean_object* v_withRef_2362_; uint8_t v___x_2363_; lean_object* v___x_2364_; lean_object* v___f_2365_; lean_object* v___x_2366_; 
lean_dec(v_pre_2358_);
v_getRef_2361_ = lean_ctor_get(v_toMonadRef_2353_, 0);
lean_inc(v_getRef_2361_);
v_withRef_2362_ = lean_ctor_get(v_toMonadRef_2353_, 1);
lean_inc(v_withRef_2362_);
v___x_2363_ = 0;
lean_inc(v_val_2354_);
v___x_2364_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2345_, v_inst_2346_, v_inst_2347_, v_inst_2348_, v_val_2354_, v___x_2363_);
v___f_2365_ = lean_alloc_closure((void*)(l_Lean_resolveNamespace___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2365_, 0, v_x_2349_);
lean_closure_set(v___f_2365_, 1, v_withRef_2362_);
lean_closure_set(v___f_2365_, 2, v___x_2364_);
v___x_2366_ = lean_apply_4(v_toBind_2351_, lean_box(0), lean_box(0), v_getRef_2361_, v___f_2365_);
return v___x_2366_;
}
}
else
{
lean_object* v___x_2367_; lean_object* v___x_2368_; 
lean_dec_ref(v_inst_2347_);
lean_dec_ref(v_inst_2346_);
v___x_2367_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__4));
v___x_2368_ = l_Lean_throwErrorAt___redArg(v_inst_2345_, v_inst_2348_, v_x_2349_, v___x_2367_);
return v___x_2368_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace(lean_object* v_m_2369_, lean_object* v_inst_2370_, lean_object* v_inst_2371_, lean_object* v_inst_2372_, lean_object* v_inst_2373_, lean_object* v_x_2374_){
_start:
{
lean_object* v___x_2375_; 
v___x_2375_ = l_Lean_resolveNamespace___redArg(v_inst_2370_, v_inst_2371_, v_inst_2372_, v_inst_2373_, v_x_2374_);
return v___x_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0(lean_object* v_id_2378_, lean_object* v___f_2379_, lean_object* v_inst_2380_, lean_object* v_inst_2381_, lean_object* v_toPure_2382_, lean_object* v_____do__lift_2383_){
_start:
{
if (lean_obj_tag(v_____do__lift_2383_) == 1)
{
lean_object* v_tail_2399_; 
v_tail_2399_ = lean_ctor_get(v_____do__lift_2383_, 1);
if (lean_obj_tag(v_tail_2399_) == 0)
{
lean_object* v_head_2400_; lean_object* v___x_2401_; 
lean_dec_ref(v_inst_2381_);
lean_dec_ref(v_inst_2380_);
lean_dec_ref(v___f_2379_);
v_head_2400_ = lean_ctor_get(v_____do__lift_2383_, 0);
lean_inc(v_head_2400_);
lean_dec_ref_known(v_____do__lift_2383_, 2);
v___x_2401_ = lean_apply_2(v_toPure_2382_, lean_box(0), v_head_2400_);
return v___x_2401_;
}
else
{
lean_dec(v_toPure_2382_);
goto v___jp_2384_;
}
}
else
{
lean_dec(v_toPure_2382_);
goto v___jp_2384_;
}
v___jp_2384_:
{
lean_object* v___x_2385_; lean_object* v___x_2386_; uint8_t v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; 
v___x_2385_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__0));
v___x_2386_ = l_Lean_TSyntax_getId(v_id_2378_);
v___x_2387_ = 1;
v___x_2388_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2386_, v___x_2387_);
v___x_2389_ = lean_string_append(v___x_2385_, v___x_2388_);
lean_dec_ref(v___x_2388_);
v___x_2390_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__1));
v___x_2391_ = lean_string_append(v___x_2389_, v___x_2390_);
v___x_2392_ = l_List_toString___redArg(v___f_2379_, v_____do__lift_2383_);
v___x_2393_ = lean_string_append(v___x_2391_, v___x_2392_);
lean_dec_ref(v___x_2392_);
v___x_2394_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1));
v___x_2395_ = lean_string_append(v___x_2393_, v___x_2394_);
v___x_2396_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2395_);
v___x_2397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2397_, 0, v___x_2396_);
v___x_2398_ = l_Lean_throwError___redArg(v_inst_2380_, v_inst_2381_, v___x_2397_);
return v___x_2398_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed(lean_object* v_id_2402_, lean_object* v___f_2403_, lean_object* v_inst_2404_, lean_object* v_inst_2405_, lean_object* v_toPure_2406_, lean_object* v_____do__lift_2407_){
_start:
{
lean_object* v_res_2408_; 
v_res_2408_ = l_Lean_resolveUniqueNamespace___redArg___lam__0(v_id_2402_, v___f_2403_, v_inst_2404_, v_inst_2405_, v_toPure_2406_, v_____do__lift_2407_);
lean_dec(v_id_2402_);
return v_res_2408_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg(lean_object* v_inst_2410_, lean_object* v_inst_2411_, lean_object* v_inst_2412_, lean_object* v_inst_2413_, lean_object* v_id_2414_){
_start:
{
lean_object* v_toApplicative_2415_; lean_object* v_toBind_2416_; lean_object* v_toPure_2417_; lean_object* v___f_2418_; lean_object* v___x_2419_; lean_object* v___f_2420_; lean_object* v___x_2421_; 
v_toApplicative_2415_ = lean_ctor_get(v_inst_2410_, 0);
v_toBind_2416_ = lean_ctor_get(v_inst_2410_, 1);
lean_inc(v_toBind_2416_);
v_toPure_2417_ = lean_ctor_get(v_toApplicative_2415_, 1);
lean_inc(v_toPure_2417_);
v___f_2418_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___closed__0));
lean_inc(v_id_2414_);
lean_inc_ref(v_inst_2413_);
lean_inc_ref(v_inst_2410_);
v___x_2419_ = l_Lean_resolveNamespace___redArg(v_inst_2410_, v_inst_2411_, v_inst_2412_, v_inst_2413_, v_id_2414_);
v___f_2420_ = lean_alloc_closure((void*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2420_, 0, v_id_2414_);
lean_closure_set(v___f_2420_, 1, v___f_2418_);
lean_closure_set(v___f_2420_, 2, v_inst_2410_);
lean_closure_set(v___f_2420_, 3, v_inst_2413_);
lean_closure_set(v___f_2420_, 4, v_toPure_2417_);
v___x_2421_ = lean_apply_4(v_toBind_2416_, lean_box(0), lean_box(0), v___x_2419_, v___f_2420_);
return v___x_2421_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace(lean_object* v_m_2422_, lean_object* v_inst_2423_, lean_object* v_inst_2424_, lean_object* v_inst_2425_, lean_object* v_inst_2426_, lean_object* v_id_2427_){
_start:
{
lean_object* v___x_2428_; 
v___x_2428_ = l_Lean_resolveUniqueNamespace___redArg(v_inst_2423_, v_inst_2424_, v_inst_2425_, v_inst_2426_, v_id_2427_);
return v___x_2428_;
}
}
LEAN_EXPORT uint8_t l_Lean_filterFieldList___redArg___lam__0(lean_object* v_x_2429_){
_start:
{
lean_object* v_snd_2430_; uint8_t v___x_2431_; 
v_snd_2430_ = lean_ctor_get(v_x_2429_, 1);
v___x_2431_ = l_List_isEmpty___redArg(v_snd_2430_);
return v___x_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__0___boxed(lean_object* v_x_2432_){
_start:
{
uint8_t v_res_2433_; lean_object* v_r_2434_; 
v_res_2433_ = l_Lean_filterFieldList___redArg___lam__0(v_x_2432_);
lean_dec_ref(v_x_2432_);
v_r_2434_ = lean_box(v_res_2433_);
return v_r_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1(lean_object* v_x_2435_){
_start:
{
lean_object* v_fst_2436_; 
v_fst_2436_ = lean_ctor_get(v_x_2435_, 0);
lean_inc(v_fst_2436_);
return v_fst_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1___boxed(lean_object* v_x_2437_){
_start:
{
lean_object* v_res_2438_; 
v_res_2438_ = l_Lean_filterFieldList___redArg___lam__1(v_x_2437_);
lean_dec_ref(v_x_2437_);
return v_res_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__2(lean_object* v___f_2439_, lean_object* v_cs_2440_, lean_object* v_toPure_2441_, lean_object* v_____r_2442_){
_start:
{
lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; 
v___x_2443_ = lean_box(0);
v___x_2444_ = l_List_mapTR_loop___redArg(v___f_2439_, v_cs_2440_, v___x_2443_);
v___x_2445_ = lean_apply_2(v_toPure_2441_, lean_box(0), v___x_2444_);
return v___x_2445_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__3(lean_object* v___f_2446_, lean_object* v_____r_2447_){
_start:
{
lean_object* v___x_2448_; 
v___x_2448_ = lean_apply_1(v___f_2446_, v_____r_2447_);
return v___x_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__4(lean_object* v_inst_2449_, lean_object* v_inst_2450_, lean_object* v_inst_2451_, lean_object* v_n_2452_, lean_object* v_toBind_2453_, lean_object* v___f_2454_, lean_object* v_____do__lift_2455_){
_start:
{
lean_object* v___x_2456_; lean_object* v___x_2457_; 
v___x_2456_ = l_Lean_throwUnknownConstantAt___redArg(v_inst_2449_, v_inst_2450_, v_inst_2451_, v_____do__lift_2455_, v_n_2452_);
v___x_2457_ = lean_apply_4(v_toBind_2453_, lean_box(0), lean_box(0), v___x_2456_, v___f_2454_);
return v___x_2457_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg(lean_object* v_inst_2460_, lean_object* v_inst_2461_, lean_object* v_inst_2462_, lean_object* v_n_2463_, lean_object* v_cs_2464_){
_start:
{
lean_object* v_toApplicative_2465_; lean_object* v_toBind_2466_; lean_object* v_toPure_2467_; lean_object* v_toMonadRef_2468_; lean_object* v___f_2469_; lean_object* v___f_2470_; lean_object* v___x_2471_; lean_object* v_cs_2472_; lean_object* v___f_2473_; uint8_t v___x_2474_; 
v_toApplicative_2465_ = lean_ctor_get(v_inst_2460_, 0);
v_toBind_2466_ = lean_ctor_get(v_inst_2460_, 1);
lean_inc(v_toBind_2466_);
v_toPure_2467_ = lean_ctor_get(v_toApplicative_2465_, 1);
v_toMonadRef_2468_ = lean_ctor_get(v_inst_2462_, 1);
v___f_2469_ = ((lean_object*)(l_Lean_filterFieldList___redArg___closed__0));
v___f_2470_ = ((lean_object*)(l_Lean_filterFieldList___redArg___closed__1));
v___x_2471_ = lean_box(0);
v_cs_2472_ = l_List_filterTR_loop___redArg(v___f_2469_, v_cs_2464_, v___x_2471_);
lean_inc(v_toPure_2467_);
lean_inc(v_cs_2472_);
v___f_2473_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2473_, 0, v___f_2470_);
lean_closure_set(v___f_2473_, 1, v_cs_2472_);
lean_closure_set(v___f_2473_, 2, v_toPure_2467_);
v___x_2474_ = l_List_isEmpty___redArg(v_cs_2472_);
if (v___x_2474_ == 0)
{
lean_object* v___x_2475_; lean_object* v___x_2476_; 
lean_inc(v_toPure_2467_);
lean_dec_ref(v___f_2473_);
lean_dec(v_toBind_2466_);
lean_dec(v_n_2463_);
lean_dec_ref(v_inst_2462_);
lean_dec_ref(v_inst_2461_);
lean_dec_ref(v_inst_2460_);
v___x_2475_ = lean_box(0);
v___x_2476_ = l_Lean_filterFieldList___redArg___lam__2(v___f_2470_, v_cs_2472_, v_toPure_2467_, v___x_2475_);
return v___x_2476_;
}
else
{
lean_object* v_getRef_2477_; lean_object* v___f_2478_; lean_object* v___f_2479_; lean_object* v___x_2480_; 
lean_dec(v_cs_2472_);
v_getRef_2477_ = lean_ctor_get(v_toMonadRef_2468_, 0);
lean_inc(v_getRef_2477_);
v___f_2478_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__3), 2, 1);
lean_closure_set(v___f_2478_, 0, v___f_2473_);
lean_inc(v_toBind_2466_);
v___f_2479_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__4), 7, 6);
lean_closure_set(v___f_2479_, 0, v_inst_2460_);
lean_closure_set(v___f_2479_, 1, v_inst_2461_);
lean_closure_set(v___f_2479_, 2, v_inst_2462_);
lean_closure_set(v___f_2479_, 3, v_n_2463_);
lean_closure_set(v___f_2479_, 4, v_toBind_2466_);
lean_closure_set(v___f_2479_, 5, v___f_2478_);
v___x_2480_ = lean_apply_4(v_toBind_2466_, lean_box(0), lean_box(0), v_getRef_2477_, v___f_2479_);
return v___x_2480_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList(lean_object* v_m_2481_, lean_object* v_inst_2482_, lean_object* v_inst_2483_, lean_object* v_inst_2484_, lean_object* v_n_2485_, lean_object* v_cs_2486_){
_start:
{
lean_object* v___x_2487_; 
v___x_2487_ = l_Lean_filterFieldList___redArg(v_inst_2482_, v_inst_2483_, v_inst_2484_, v_n_2485_, v_cs_2486_);
return v___x_2487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0(lean_object* v_inst_2488_, lean_object* v_inst_2489_, lean_object* v_inst_2490_, lean_object* v_n_2491_, lean_object* v_cs_2492_){
_start:
{
lean_object* v___x_2493_; 
v___x_2493_ = l_Lean_filterFieldList___redArg(v_inst_2488_, v_inst_2489_, v_inst_2490_, v_n_2491_, v_cs_2492_);
return v___x_2493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(lean_object* v_inst_2494_, lean_object* v_inst_2495_, lean_object* v_inst_2496_, lean_object* v_inst_2497_, lean_object* v_inst_2498_, lean_object* v_inst_2499_, lean_object* v_inst_2500_, lean_object* v_n_2501_){
_start:
{
lean_object* v_toBind_2502_; lean_object* v___f_2503_; uint8_t v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; 
v_toBind_2502_ = lean_ctor_get(v_inst_2494_, 1);
lean_inc(v_toBind_2502_);
lean_inc(v_n_2501_);
lean_inc_ref(v_inst_2496_);
lean_inc_ref(v_inst_2494_);
v___f_2503_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2503_, 0, v_inst_2494_);
lean_closure_set(v___f_2503_, 1, v_inst_2496_);
lean_closure_set(v___f_2503_, 2, v_inst_2500_);
lean_closure_set(v___f_2503_, 3, v_n_2501_);
v___x_2504_ = 1;
v___x_2505_ = l_Lean_resolveGlobalName___redArg(v_inst_2494_, v_inst_2495_, v_inst_2496_, v_inst_2497_, v_inst_2498_, v_inst_2499_, v_n_2501_, v___x_2504_);
v___x_2506_ = lean_apply_4(v_toBind_2502_, lean_box(0), lean_box(0), v___x_2505_, v___f_2503_);
return v___x_2506_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore(lean_object* v_m_2507_, lean_object* v_inst_2508_, lean_object* v_inst_2509_, lean_object* v_inst_2510_, lean_object* v_inst_2511_, lean_object* v_inst_2512_, lean_object* v_inst_2513_, lean_object* v_inst_2514_, lean_object* v_n_2515_){
_start:
{
lean_object* v___x_2516_; 
v___x_2516_ = l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(v_inst_2508_, v_inst_2509_, v_inst_2510_, v_inst_2511_, v_inst_2512_, v_inst_2513_, v_inst_2514_, v_n_2515_);
return v___x_2516_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg___lam__0(lean_object* v_declName_2517_){
_start:
{
lean_object* v___x_2518_; lean_object* v___x_2519_; 
v___x_2518_ = lean_box(0);
v___x_2519_ = l_Lean_mkConst(v_declName_2517_, v___x_2518_);
return v___x_2519_;
}
}
static lean_object* _init_l_Lean_ensureNoOverload___redArg___closed__2(void){
_start:
{
lean_object* v___x_2522_; lean_object* v___x_2523_; 
v___x_2522_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__1));
v___x_2523_ = l_Lean_stringToMessageData(v___x_2522_);
return v___x_2523_;
}
}
static lean_object* _init_l_Lean_ensureNoOverload___redArg___closed__4(void){
_start:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; 
v___x_2525_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__3));
v___x_2526_ = l_Lean_stringToMessageData(v___x_2525_);
return v___x_2526_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg(lean_object* v_inst_2528_, lean_object* v_inst_2529_, lean_object* v_n_2530_, lean_object* v_cs_2531_){
_start:
{
lean_object* v_toApplicative_2532_; lean_object* v_toPure_2533_; lean_object* v___f_2534_; 
v_toApplicative_2532_ = lean_ctor_get(v_inst_2528_, 0);
v_toPure_2533_ = lean_ctor_get(v_toApplicative_2532_, 1);
v___f_2534_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__0));
if (lean_obj_tag(v_cs_2531_) == 1)
{
lean_object* v_tail_2548_; 
v_tail_2548_ = lean_ctor_get(v_cs_2531_, 1);
if (lean_obj_tag(v_tail_2548_) == 0)
{
lean_object* v_head_2549_; lean_object* v___x_2550_; 
lean_inc(v_toPure_2533_);
lean_dec(v_n_2530_);
lean_dec_ref(v_inst_2529_);
lean_dec_ref(v_inst_2528_);
v_head_2549_ = lean_ctor_get(v_cs_2531_, 0);
lean_inc(v_head_2549_);
lean_dec_ref_known(v_cs_2531_, 2);
v___x_2550_ = lean_apply_2(v_toPure_2533_, lean_box(0), v_head_2549_);
return v___x_2550_;
}
else
{
goto v___jp_2535_;
}
}
else
{
goto v___jp_2535_;
}
v___jp_2535_:
{
lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; 
v___x_2536_ = lean_obj_once(&l_Lean_ensureNoOverload___redArg___closed__2, &l_Lean_ensureNoOverload___redArg___closed__2_once, _init_l_Lean_ensureNoOverload___redArg___closed__2);
v___x_2537_ = l_Lean_MessageData_ofName(v_n_2530_);
v___x_2538_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2538_, 0, v___x_2536_);
lean_ctor_set(v___x_2538_, 1, v___x_2537_);
v___x_2539_ = lean_obj_once(&l_Lean_ensureNoOverload___redArg___closed__4, &l_Lean_ensureNoOverload___redArg___closed__4_once, _init_l_Lean_ensureNoOverload___redArg___closed__4);
v___x_2540_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2540_, 0, v___x_2538_);
lean_ctor_set(v___x_2540_, 1, v___x_2539_);
v___x_2541_ = lean_box(0);
v___x_2542_ = l_List_mapTR_loop___redArg(v___f_2534_, v_cs_2531_, v___x_2541_);
v___x_2543_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__5));
v___x_2544_ = l_List_mapTR_loop___redArg(v___x_2543_, v___x_2542_, v___x_2541_);
v___x_2545_ = l_Lean_MessageData_ofList(v___x_2544_);
v___x_2546_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2546_, 0, v___x_2540_);
lean_ctor_set(v___x_2546_, 1, v___x_2545_);
v___x_2547_ = l_Lean_throwError___redArg(v_inst_2528_, v_inst_2529_, v___x_2546_);
return v___x_2547_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload(lean_object* v_m_2551_, lean_object* v_inst_2552_, lean_object* v_inst_2553_, lean_object* v_n_2554_, lean_object* v_cs_2555_){
_start:
{
lean_object* v___x_2556_; 
v___x_2556_ = l_Lean_ensureNoOverload___redArg(v_inst_2552_, v_inst_2553_, v_n_2554_, v_cs_2555_);
return v___x_2556_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0(lean_object* v_inst_2557_, lean_object* v_inst_2558_, lean_object* v_n_2559_, lean_object* v_____do__lift_2560_){
_start:
{
lean_object* v___x_2561_; 
v___x_2561_ = l_Lean_ensureNoOverload___redArg(v_inst_2557_, v_inst_2558_, v_n_2559_, v_____do__lift_2560_);
return v___x_2561_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg(lean_object* v_inst_2562_, lean_object* v_inst_2563_, lean_object* v_inst_2564_, lean_object* v_inst_2565_, lean_object* v_inst_2566_, lean_object* v_inst_2567_, lean_object* v_inst_2568_, lean_object* v_n_2569_){
_start:
{
lean_object* v_toBind_2570_; lean_object* v___f_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; 
v_toBind_2570_ = lean_ctor_get(v_inst_2562_, 1);
lean_inc(v_toBind_2570_);
lean_inc(v_n_2569_);
lean_inc_ref(v_inst_2568_);
lean_inc_ref(v_inst_2562_);
v___f_2571_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2571_, 0, v_inst_2562_);
lean_closure_set(v___f_2571_, 1, v_inst_2568_);
lean_closure_set(v___f_2571_, 2, v_n_2569_);
v___x_2572_ = l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(v_inst_2562_, v_inst_2563_, v_inst_2564_, v_inst_2565_, v_inst_2566_, v_inst_2567_, v_inst_2568_, v_n_2569_);
v___x_2573_ = lean_apply_4(v_toBind_2570_, lean_box(0), lean_box(0), v___x_2572_, v___f_2571_);
return v___x_2573_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore(lean_object* v_m_2574_, lean_object* v_inst_2575_, lean_object* v_inst_2576_, lean_object* v_inst_2577_, lean_object* v_inst_2578_, lean_object* v_inst_2579_, lean_object* v_inst_2580_, lean_object* v_inst_2581_, lean_object* v_n_2582_){
_start:
{
lean_object* v___x_2583_; 
v___x_2583_ = l_Lean_resolveGlobalConstNoOverloadCore___redArg(v_inst_2575_, v_inst_2576_, v_inst_2577_, v_inst_2578_, v_inst_2579_, v_inst_2580_, v_inst_2581_, v_n_2582_);
return v___x_2583_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0(lean_object* v_x_2584_){
_start:
{
if (lean_ptr_tag(v_x_2584_) == 1)
{
lean_object* v_fields_2585_; 
v_fields_2585_ = lean_ctor_get(v_x_2584_, 1);
if (lean_obj_tag(v_fields_2585_) == 0)
{
lean_object* v_n_2586_; lean_object* v___x_2587_; 
v_n_2586_ = lean_ctor_get(v_x_2584_, 0);
lean_inc(v_n_2586_);
v___x_2587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2587_, 0, v_n_2586_);
return v___x_2587_;
}
else
{
lean_object* v___x_2588_; 
v___x_2588_ = lean_box(0);
return v___x_2588_;
}
}
else
{
lean_object* v___x_2589_; 
v___x_2589_ = lean_box(0);
return v___x_2589_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0___boxed(lean_object* v_x_2590_){
_start:
{
lean_object* v_res_2591_; 
v_res_2591_ = l_Lean_preprocessSyntaxAndResolve___redArg___lam__0(v_x_2590_);
lean_dec_ref(v_x_2590_);
return v_res_2591_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1(lean_object* v_stx_2592_, lean_object* v_withRef_2593_, lean_object* v___x_2594_, lean_object* v_oldRef_2595_){
_start:
{
lean_object* v_ref_2596_; lean_object* v___x_2597_; 
v_ref_2596_ = l_Lean_replaceRef(v_stx_2592_, v_oldRef_2595_);
v___x_2597_ = lean_apply_3(v_withRef_2593_, lean_box(0), v_ref_2596_, v___x_2594_);
return v___x_2597_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed(lean_object* v_stx_2598_, lean_object* v_withRef_2599_, lean_object* v___x_2600_, lean_object* v_oldRef_2601_){
_start:
{
lean_object* v_res_2602_; 
v_res_2602_ = l_Lean_preprocessSyntaxAndResolve___redArg___lam__1(v_stx_2598_, v_withRef_2599_, v___x_2600_, v_oldRef_2601_);
lean_dec(v_oldRef_2601_);
lean_dec(v_stx_2598_);
return v_res_2602_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg(lean_object* v_inst_2604_, lean_object* v_inst_2605_, lean_object* v_stx_2606_, lean_object* v_k_2607_){
_start:
{
if (lean_obj_tag(v_stx_2606_) == 3)
{
lean_object* v_toApplicative_2608_; lean_object* v_toBind_2609_; lean_object* v_toPure_2610_; lean_object* v_toMonadRef_2611_; lean_object* v_val_2612_; lean_object* v_preresolved_2613_; lean_object* v___f_2614_; lean_object* v___x_2615_; lean_object* v_pre_2616_; uint8_t v___x_2617_; 
v_toApplicative_2608_ = lean_ctor_get(v_inst_2604_, 0);
lean_inc_ref(v_toApplicative_2608_);
v_toBind_2609_ = lean_ctor_get(v_inst_2604_, 1);
lean_inc(v_toBind_2609_);
lean_dec_ref(v_inst_2604_);
v_toPure_2610_ = lean_ctor_get(v_toApplicative_2608_, 1);
lean_inc(v_toPure_2610_);
lean_dec_ref(v_toApplicative_2608_);
v_toMonadRef_2611_ = lean_ctor_get(v_inst_2605_, 1);
lean_inc_ref(v_toMonadRef_2611_);
lean_dec_ref(v_inst_2605_);
v_val_2612_ = lean_ctor_get(v_stx_2606_, 2);
v_preresolved_2613_ = lean_ctor_get(v_stx_2606_, 3);
v___f_2614_ = ((lean_object*)(l_Lean_preprocessSyntaxAndResolve___redArg___closed__0));
v___x_2615_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
lean_inc(v_preresolved_2613_);
v_pre_2616_ = l_List_filterMapTR_go___redArg(v___f_2614_, v_preresolved_2613_, v___x_2615_);
v___x_2617_ = l_List_isEmpty___redArg(v_pre_2616_);
if (v___x_2617_ == 0)
{
lean_object* v___x_2618_; 
lean_dec_ref(v_toMonadRef_2611_);
lean_dec(v_toBind_2609_);
lean_dec_ref_known(v_stx_2606_, 4);
lean_dec(v_k_2607_);
v___x_2618_ = lean_apply_2(v_toPure_2610_, lean_box(0), v_pre_2616_);
return v___x_2618_;
}
else
{
lean_object* v_getRef_2619_; lean_object* v_withRef_2620_; lean_object* v___x_2621_; lean_object* v___f_2622_; lean_object* v___x_2623_; 
lean_dec(v_pre_2616_);
lean_dec(v_toPure_2610_);
v_getRef_2619_ = lean_ctor_get(v_toMonadRef_2611_, 0);
lean_inc(v_getRef_2619_);
v_withRef_2620_ = lean_ctor_get(v_toMonadRef_2611_, 1);
lean_inc(v_withRef_2620_);
lean_dec_ref(v_toMonadRef_2611_);
lean_inc(v_val_2612_);
v___x_2621_ = lean_apply_1(v_k_2607_, v_val_2612_);
v___f_2622_ = lean_alloc_closure((void*)(l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2622_, 0, v_stx_2606_);
lean_closure_set(v___f_2622_, 1, v_withRef_2620_);
lean_closure_set(v___f_2622_, 2, v___x_2621_);
v___x_2623_ = lean_apply_4(v_toBind_2609_, lean_box(0), lean_box(0), v_getRef_2619_, v___f_2622_);
return v___x_2623_;
}
}
else
{
lean_object* v___x_2624_; lean_object* v___x_2625_; 
lean_dec(v_k_2607_);
v___x_2624_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__4));
v___x_2625_ = l_Lean_throwErrorAt___redArg(v_inst_2604_, v_inst_2605_, v_stx_2606_, v___x_2624_);
return v___x_2625_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve(lean_object* v_m_2626_, lean_object* v_inst_2627_, lean_object* v_inst_2628_, lean_object* v_stx_2629_, lean_object* v_k_2630_){
_start:
{
lean_object* v___x_2631_; 
v___x_2631_ = l_Lean_preprocessSyntaxAndResolve___redArg(v_inst_2627_, v_inst_2628_, v_stx_2629_, v_k_2630_);
return v___x_2631_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst___redArg(lean_object* v_inst_2632_, lean_object* v_inst_2633_, lean_object* v_inst_2634_, lean_object* v_inst_2635_, lean_object* v_inst_2636_, lean_object* v_inst_2637_, lean_object* v_inst_2638_, lean_object* v_stx_2639_){
_start:
{
lean_object* v___x_2640_; lean_object* v___x_2641_; 
lean_inc_ref(v_inst_2638_);
lean_inc_ref(v_inst_2632_);
v___x_2640_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore), 9, 8);
lean_closure_set(v___x_2640_, 0, lean_box(0));
lean_closure_set(v___x_2640_, 1, v_inst_2632_);
lean_closure_set(v___x_2640_, 2, v_inst_2633_);
lean_closure_set(v___x_2640_, 3, v_inst_2634_);
lean_closure_set(v___x_2640_, 4, v_inst_2635_);
lean_closure_set(v___x_2640_, 5, v_inst_2636_);
lean_closure_set(v___x_2640_, 6, v_inst_2637_);
lean_closure_set(v___x_2640_, 7, v_inst_2638_);
v___x_2641_ = l_Lean_preprocessSyntaxAndResolve___redArg(v_inst_2632_, v_inst_2638_, v_stx_2639_, v___x_2640_);
return v___x_2641_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst(lean_object* v_m_2642_, lean_object* v_inst_2643_, lean_object* v_inst_2644_, lean_object* v_inst_2645_, lean_object* v_inst_2646_, lean_object* v_inst_2647_, lean_object* v_inst_2648_, lean_object* v_inst_2649_, lean_object* v_stx_2650_){
_start:
{
lean_object* v___x_2651_; 
v___x_2651_ = l_Lean_resolveGlobalConst___redArg(v_inst_2643_, v_inst_2644_, v_inst_2645_, v_inst_2646_, v_inst_2647_, v_inst_2648_, v_inst_2649_, v_stx_2650_);
return v___x_2651_;
}
}
static lean_object* _init_l_Lean_ensureNonAmbiguous___redArg___closed__1(void){
_start:
{
lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; 
v___x_2653_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2));
v___x_2654_ = lean_unsigned_to_nat(11u);
v___x_2655_ = lean_unsigned_to_nat(457u);
v___x_2656_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__0));
v___x_2657_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0));
v___x_2658_ = l_mkPanicMessageWithDecl(v___x_2657_, v___x_2656_, v___x_2655_, v___x_2654_, v___x_2653_);
return v___x_2658_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous___redArg(lean_object* v_inst_2662_, lean_object* v_inst_2663_, lean_object* v_id_2664_, lean_object* v_cs_2665_){
_start:
{
if (!lean_is_scalar(v_cs_2665_))
{
lean_object* v_tail_2670_; 
v_tail_2670_ = lean_ctor_get(v_cs_2665_, 1);
if (lean_obj_tag(v_tail_2670_) == 0)
{
lean_object* v_toApplicative_2671_; lean_object* v_toPure_2672_; lean_object* v_head_2673_; lean_object* v___x_2674_; 
v_toApplicative_2671_ = lean_ctor_get(v_inst_2662_, 0);
lean_inc_ref(v_toApplicative_2671_);
lean_dec(v_id_2664_);
lean_dec_ref(v_inst_2663_);
lean_dec_ref(v_inst_2662_);
v_toPure_2672_ = lean_ctor_get(v_toApplicative_2671_, 1);
lean_inc(v_toPure_2672_);
lean_dec_ref(v_toApplicative_2671_);
v_head_2673_ = lean_ctor_get(v_cs_2665_, 0);
lean_inc(v_head_2673_);
lean_dec_ref_known(v_cs_2665_, 2);
v___x_2674_ = lean_apply_2(v_toPure_2672_, lean_box(0), v_head_2673_);
return v___x_2674_;
}
else
{
lean_object* v___f_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; uint8_t v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; 
v___f_2675_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__0));
v___x_2676_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__2));
v___x_2677_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__3));
v___x_2678_ = lean_box(0);
v___x_2679_ = 0;
lean_inc(v_id_2664_);
v___x_2680_ = l_Lean_Syntax_formatStx(v_id_2664_, v___x_2678_, v___x_2679_);
v___x_2681_ = l_Std_Format_defWidth;
v___x_2682_ = lean_unsigned_to_nat(0u);
v___x_2683_ = l_Std_Format_pretty(v___x_2680_, v___x_2681_, v___x_2682_, v___x_2682_);
v___x_2684_ = lean_string_append(v___x_2677_, v___x_2683_);
lean_dec_ref(v___x_2683_);
v___x_2685_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__4));
v___x_2686_ = lean_string_append(v___x_2684_, v___x_2685_);
v___x_2687_ = lean_box(0);
v___x_2688_ = l_List_mapTR_loop___redArg(v___f_2675_, v_cs_2665_, v___x_2687_);
v___x_2689_ = l_List_toString___redArg(v___x_2676_, v___x_2688_);
v___x_2690_ = lean_string_append(v___x_2686_, v___x_2689_);
lean_dec_ref(v___x_2689_);
v___x_2691_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2690_);
v___x_2692_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2692_, 0, v___x_2691_);
v___x_2693_ = l_Lean_throwErrorAt___redArg(v_inst_2662_, v_inst_2663_, v_id_2664_, v___x_2692_);
return v___x_2693_;
}
}
else
{
lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; 
lean_dec(v_id_2664_);
lean_dec_ref(v_inst_2663_);
v___x_2666_ = lean_box(0);
v___x_2667_ = l_instInhabitedOfMonad___redArg(v_inst_2662_, v___x_2666_);
v___x_2668_ = lean_obj_once(&l_Lean_ensureNonAmbiguous___redArg___closed__1, &l_Lean_ensureNonAmbiguous___redArg___closed__1_once, _init_l_Lean_ensureNonAmbiguous___redArg___closed__1);
v___x_2669_ = l_panic___redArg(v___x_2667_, v___x_2668_);
lean_dec(v___x_2667_);
return v___x_2669_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous(lean_object* v_m_2694_, lean_object* v_inst_2695_, lean_object* v_inst_2696_, lean_object* v_id_2697_, lean_object* v_cs_2698_){
_start:
{
lean_object* v___x_2699_; 
v___x_2699_ = l_Lean_ensureNonAmbiguous___redArg(v_inst_2695_, v_inst_2696_, v_id_2697_, v_cs_2698_);
return v___x_2699_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg___lam__0(lean_object* v_inst_2700_, lean_object* v_inst_2701_, lean_object* v_id_2702_, lean_object* v_____do__lift_2703_){
_start:
{
lean_object* v___x_2704_; 
v___x_2704_ = l_Lean_ensureNonAmbiguous___redArg(v_inst_2700_, v_inst_2701_, v_id_2702_, v_____do__lift_2703_);
return v___x_2704_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg(lean_object* v_inst_2705_, lean_object* v_inst_2706_, lean_object* v_inst_2707_, lean_object* v_inst_2708_, lean_object* v_inst_2709_, lean_object* v_inst_2710_, lean_object* v_inst_2711_, lean_object* v_id_2712_){
_start:
{
lean_object* v_toBind_2713_; lean_object* v___f_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v_toBind_2713_ = lean_ctor_get(v_inst_2705_, 1);
lean_inc(v_toBind_2713_);
lean_inc(v_id_2712_);
lean_inc_ref(v_inst_2711_);
lean_inc_ref(v_inst_2705_);
v___f_2714_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalConstNoOverload___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2714_, 0, v_inst_2705_);
lean_closure_set(v___f_2714_, 1, v_inst_2711_);
lean_closure_set(v___f_2714_, 2, v_id_2712_);
v___x_2715_ = l_Lean_resolveGlobalConst___redArg(v_inst_2705_, v_inst_2706_, v_inst_2707_, v_inst_2708_, v_inst_2709_, v_inst_2710_, v_inst_2711_, v_id_2712_);
v___x_2716_ = lean_apply_4(v_toBind_2713_, lean_box(0), lean_box(0), v___x_2715_, v___f_2714_);
return v___x_2716_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload(lean_object* v_m_2717_, lean_object* v_inst_2718_, lean_object* v_inst_2719_, lean_object* v_inst_2720_, lean_object* v_inst_2721_, lean_object* v_inst_2722_, lean_object* v_inst_2723_, lean_object* v_inst_2724_, lean_object* v_id_2725_){
_start:
{
lean_object* v___x_2726_; 
v___x_2726_ = l_Lean_resolveGlobalConstNoOverload___redArg(v_inst_2718_, v_inst_2719_, v_inst_2720_, v_inst_2721_, v_inst_2722_, v_inst_2723_, v_inst_2724_, v_id_2725_);
return v___x_2726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0(lean_object* v_fst_2727_, lean_object* v_snd_2728_, lean_object* v_toPure_2729_, lean_object* v_____r_2730_){
_start:
{
lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___x_2731_ = l_Lean_LocalDecl_toExpr(v_fst_2727_);
v___x_2732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2732_, 0, v___x_2731_);
lean_ctor_set(v___x_2732_, 1, v_snd_2728_);
v___x_2733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2732_);
v___x_2734_ = lean_apply_2(v_toPure_2729_, lean_box(0), v___x_2733_);
return v___x_2734_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1(lean_object* v_snd_2735_, lean_object* v_x_2736_){
_start:
{
lean_object* v_snd_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; uint8_t v___x_2740_; 
v_snd_2737_ = lean_ctor_get(v_x_2736_, 1);
v___x_2738_ = l_List_lengthTR___redArg(v_snd_2737_);
v___x_2739_ = l_List_lengthTR___redArg(v_snd_2735_);
v___x_2740_ = lean_nat_dec_lt(v___x_2738_, v___x_2739_);
lean_dec(v___x_2739_);
lean_dec(v___x_2738_);
return v___x_2740_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1___boxed(lean_object* v_snd_2741_, lean_object* v_x_2742_){
_start:
{
uint8_t v_res_2743_; lean_object* v_r_2744_; 
v_res_2743_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1(v_snd_2741_, v_x_2742_);
lean_dec_ref(v_x_2742_);
lean_dec(v_snd_2741_);
v_r_2744_ = lean_box(v_res_2743_);
return v_r_2744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__2(lean_object* v___f_2745_, lean_object* v___f_2746_, lean_object* v_toPure_2747_, lean_object* v_r_2748_){
_start:
{
uint8_t v___x_2749_; 
v___x_2749_ = l_List_any___redArg(v_r_2748_, v___f_2745_);
if (v___x_2749_ == 0)
{
lean_object* v___x_2750_; lean_object* v___x_2751_; 
lean_dec(v_toPure_2747_);
v___x_2750_ = lean_box(0);
v___x_2751_ = lean_apply_1(v___f_2746_, v___x_2750_);
return v___x_2751_;
}
else
{
lean_object* v___x_2752_; lean_object* v___x_2753_; 
lean_dec(v___f_2746_);
v___x_2752_ = lean_box(0);
v___x_2753_ = lean_apply_2(v_toPure_2747_, lean_box(0), v___x_2752_);
return v___x_2753_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(lean_object* v_inst_2754_, lean_object* v_inst_2755_, lean_object* v_inst_2756_, lean_object* v_inst_2757_, lean_object* v_inst_2758_, lean_object* v_inst_2759_, lean_object* v_view_2760_, lean_object* v_findLocalDecl_x3f_2761_, lean_object* v_n_2762_, lean_object* v_projs_2763_, lean_object* v_auxDecl_x3f_2764_){
_start:
{
lean_object* v_toApplicative_2765_; lean_object* v_toBind_2766_; lean_object* v_toPure_2767_; lean_object* v_auxDecl_x3f_2769_; lean_object* v_imported_2788_; lean_object* v_ctx_2789_; lean_object* v_scopes_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; 
v_toApplicative_2765_ = lean_ctor_get(v_inst_2754_, 0);
v_toBind_2766_ = lean_ctor_get(v_inst_2754_, 1);
v_toPure_2767_ = lean_ctor_get(v_toApplicative_2765_, 1);
v_imported_2788_ = lean_ctor_get(v_view_2760_, 1);
v_ctx_2789_ = lean_ctor_get(v_view_2760_, 2);
v_scopes_2790_ = lean_ctor_get(v_view_2760_, 3);
lean_inc(v_scopes_2790_);
lean_inc(v_ctx_2789_);
lean_inc(v_imported_2788_);
lean_inc(v_n_2762_);
v___x_2791_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2791_, 0, v_n_2762_);
lean_ctor_set(v___x_2791_, 1, v_imported_2788_);
lean_ctor_set(v___x_2791_, 2, v_ctx_2789_);
lean_ctor_set(v___x_2791_, 3, v_scopes_2790_);
lean_inc_ref(v_findLocalDecl_x3f_2761_);
v___x_2792_ = lean_apply_1(v_findLocalDecl_x3f_2761_, v___x_2791_);
if (lean_obj_tag(v___x_2792_) == 1)
{
lean_object* v_val_2793_; lean_object* v___x_2795_; uint8_t v_isShared_2796_; uint8_t v_isSharedCheck_2816_; 
v_val_2793_ = lean_ctor_get(v___x_2792_, 0);
v_isSharedCheck_2816_ = !lean_is_exclusive(v___x_2792_);
if (v_isSharedCheck_2816_ == 0)
{
v___x_2795_ = v___x_2792_;
v_isShared_2796_ = v_isSharedCheck_2816_;
goto v_resetjp_2794_;
}
else
{
lean_inc(v_val_2793_);
lean_dec(v___x_2792_);
v___x_2795_ = lean_box(0);
v_isShared_2796_ = v_isSharedCheck_2816_;
goto v_resetjp_2794_;
}
v_resetjp_2794_:
{
uint8_t v___x_2797_; 
v___x_2797_ = l_Lean_LocalDecl_isAuxDecl(v_val_2793_);
if (v___x_2797_ == 0)
{
lean_object* v___x_2799_; uint8_t v_isShared_2800_; uint8_t v_isSharedCheck_2809_; 
lean_inc(v_toPure_2767_);
lean_dec(v_auxDecl_x3f_2764_);
lean_dec(v_n_2762_);
lean_dec_ref(v_findLocalDecl_x3f_2761_);
lean_dec_ref(v_view_2760_);
lean_dec(v_inst_2759_);
lean_dec_ref(v_inst_2758_);
lean_dec_ref(v_inst_2757_);
lean_dec_ref(v_inst_2756_);
lean_dec_ref(v_inst_2755_);
v_isSharedCheck_2809_ = !lean_is_exclusive(v_inst_2754_);
if (v_isSharedCheck_2809_ == 0)
{
lean_object* v_unused_2810_; lean_object* v_unused_2811_; 
v_unused_2810_ = lean_ctor_get(v_inst_2754_, 1);
lean_dec(v_unused_2810_);
v_unused_2811_ = lean_ctor_get(v_inst_2754_, 0);
lean_dec(v_unused_2811_);
v___x_2799_ = v_inst_2754_;
v_isShared_2800_ = v_isSharedCheck_2809_;
goto v_resetjp_2798_;
}
else
{
lean_dec(v_inst_2754_);
v___x_2799_ = lean_box(0);
v_isShared_2800_ = v_isSharedCheck_2809_;
goto v_resetjp_2798_;
}
v_resetjp_2798_:
{
lean_object* v___x_2801_; lean_object* v___x_2803_; 
v___x_2801_ = l_Lean_LocalDecl_toExpr(v_val_2793_);
if (v_isShared_2800_ == 0)
{
lean_ctor_set(v___x_2799_, 1, v_projs_2763_);
lean_ctor_set(v___x_2799_, 0, v___x_2801_);
v___x_2803_ = v___x_2799_;
goto v_reusejp_2802_;
}
else
{
lean_object* v_reuseFailAlloc_2808_; 
v_reuseFailAlloc_2808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2808_, 0, v___x_2801_);
lean_ctor_set(v_reuseFailAlloc_2808_, 1, v_projs_2763_);
v___x_2803_ = v_reuseFailAlloc_2808_;
goto v_reusejp_2802_;
}
v_reusejp_2802_:
{
lean_object* v___x_2805_; 
if (v_isShared_2796_ == 0)
{
lean_ctor_set(v___x_2795_, 0, v___x_2803_);
v___x_2805_ = v___x_2795_;
goto v_reusejp_2804_;
}
else
{
lean_object* v_reuseFailAlloc_2807_; 
v_reuseFailAlloc_2807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2807_, 0, v___x_2803_);
v___x_2805_ = v_reuseFailAlloc_2807_;
goto v_reusejp_2804_;
}
v_reusejp_2804_:
{
lean_object* v___x_2806_; 
v___x_2806_ = lean_apply_2(v_toPure_2767_, lean_box(0), v___x_2805_);
return v___x_2806_;
}
}
}
}
else
{
if (!lean_is_scalar(v_auxDecl_x3f_2764_))
{
lean_del_object(v___x_2795_);
lean_dec(v_val_2793_);
v_auxDecl_x3f_2769_ = v_auxDecl_x3f_2764_;
goto v___jp_2768_;
}
else
{
lean_object* v___x_2812_; lean_object* v___x_2814_; 
lean_inc(v_projs_2763_);
v___x_2812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2812_, 0, v_val_2793_);
lean_ctor_set(v___x_2812_, 1, v_projs_2763_);
if (v_isShared_2796_ == 0)
{
lean_ctor_set(v___x_2795_, 0, v___x_2812_);
v___x_2814_ = v___x_2795_;
goto v_reusejp_2813_;
}
else
{
lean_object* v_reuseFailAlloc_2815_; 
v_reuseFailAlloc_2815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2815_, 0, v___x_2812_);
v___x_2814_ = v_reuseFailAlloc_2815_;
goto v_reusejp_2813_;
}
v_reusejp_2813_:
{
v_auxDecl_x3f_2769_ = v___x_2814_;
goto v___jp_2768_;
}
}
}
}
}
else
{
lean_dec(v___x_2792_);
v_auxDecl_x3f_2769_ = v_auxDecl_x3f_2764_;
goto v___jp_2768_;
}
v___jp_2768_:
{
if (lean_obj_tag(v_n_2762_) == 1)
{
lean_object* v_pre_2770_; lean_object* v_str_2771_; lean_object* v___x_2772_; 
v_pre_2770_ = lean_ctor_get(v_n_2762_, 0);
lean_inc(v_pre_2770_);
v_str_2771_ = lean_ctor_get(v_n_2762_, 1);
lean_inc_ref(v_str_2771_);
lean_dec_ref_known(v_n_2762_, 2);
v___x_2772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2772_, 0, v_str_2771_);
lean_ctor_set(v___x_2772_, 1, v_projs_2763_);
v_n_2762_ = v_pre_2770_;
v_projs_2763_ = v___x_2772_;
v_auxDecl_x3f_2764_ = v_auxDecl_x3f_2769_;
goto _start;
}
else
{
lean_inc(v_toBind_2766_);
lean_dec(v_projs_2763_);
lean_dec(v_n_2762_);
lean_dec_ref(v_findLocalDecl_x3f_2761_);
if (lean_obj_tag(v_auxDecl_x3f_2769_) == 1)
{
lean_object* v_val_2774_; lean_object* v_fst_2775_; lean_object* v_snd_2776_; lean_object* v___f_2777_; uint8_t v___x_2778_; 
v_val_2774_ = lean_ctor_get(v_auxDecl_x3f_2769_, 0);
lean_inc(v_val_2774_);
lean_dec_ref_known(v_auxDecl_x3f_2769_, 1);
v_fst_2775_ = lean_ctor_get(v_val_2774_, 0);
lean_inc_n(v_fst_2775_, 2);
v_snd_2776_ = lean_ctor_get(v_val_2774_, 1);
lean_inc_n(v_snd_2776_, 2);
lean_dec(v_val_2774_);
lean_inc(v_toPure_2767_);
v___f_2777_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2777_, 0, v_fst_2775_);
lean_closure_set(v___f_2777_, 1, v_snd_2776_);
lean_closure_set(v___f_2777_, 2, v_toPure_2767_);
v___x_2778_ = l_List_isEmpty___redArg(v_snd_2776_);
if (v___x_2778_ == 0)
{
lean_object* v___f_2779_; lean_object* v___f_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; 
lean_dec(v_fst_2775_);
v___f_2779_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2779_, 0, v_snd_2776_);
lean_inc(v_toPure_2767_);
v___f_2780_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2780_, 0, v___f_2779_);
lean_closure_set(v___f_2780_, 1, v___f_2777_);
lean_closure_set(v___f_2780_, 2, v_toPure_2767_);
v___x_2781_ = l_Lean_MacroScopesView_review(v_view_2760_);
v___x_2782_ = l_Lean_resolveGlobalName___redArg(v_inst_2754_, v_inst_2755_, v_inst_2756_, v_inst_2757_, v_inst_2758_, v_inst_2759_, v___x_2781_, v___x_2778_);
v___x_2783_ = lean_apply_4(v_toBind_2766_, lean_box(0), lean_box(0), v___x_2782_, v___f_2780_);
return v___x_2783_;
}
else
{
lean_object* v___x_2784_; lean_object* v___x_2785_; 
lean_inc(v_toPure_2767_);
lean_dec_ref(v___f_2777_);
lean_dec(v_toBind_2766_);
lean_dec_ref(v_view_2760_);
lean_dec(v_inst_2759_);
lean_dec_ref(v_inst_2758_);
lean_dec_ref(v_inst_2757_);
lean_dec_ref(v_inst_2756_);
lean_dec_ref(v_inst_2755_);
lean_dec_ref(v_inst_2754_);
v___x_2784_ = lean_box(0);
v___x_2785_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0(v_fst_2775_, v_snd_2776_, v_toPure_2767_, v___x_2784_);
return v___x_2785_;
}
}
else
{
lean_object* v___x_2786_; lean_object* v___x_2787_; 
lean_inc(v_toPure_2767_);
lean_dec(v_auxDecl_x3f_2769_);
lean_dec(v_toBind_2766_);
lean_dec_ref(v_view_2760_);
lean_dec(v_inst_2759_);
lean_dec_ref(v_inst_2758_);
lean_dec_ref(v_inst_2757_);
lean_dec_ref(v_inst_2756_);
lean_dec_ref(v_inst_2755_);
lean_dec_ref(v_inst_2754_);
v___x_2786_ = lean_box(0);
v___x_2787_ = lean_apply_2(v_toPure_2767_, lean_box(0), v___x_2786_);
return v___x_2787_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop(lean_object* v_m_2817_, lean_object* v_inst_2818_, lean_object* v_inst_2819_, lean_object* v_inst_2820_, lean_object* v_inst_2821_, lean_object* v_inst_2822_, lean_object* v_inst_2823_, lean_object* v_view_2824_, lean_object* v_findLocalDecl_x3f_2825_, lean_object* v_n_2826_, lean_object* v_projs_2827_, lean_object* v_auxDecl_x3f_2828_){
_start:
{
lean_object* v___x_2829_; 
v___x_2829_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(v_inst_2818_, v_inst_2819_, v_inst_2820_, v_inst_2821_, v_inst_2822_, v_inst_2823_, v_view_2824_, v_findLocalDecl_x3f_2825_, v_n_2826_, v_projs_2827_, v_auxDecl_x3f_2828_);
return v___x_2829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(lean_object* v_localDecl_2830_, lean_object* v_givenNameView_2831_, lean_object* v_fullDeclName_2832_, lean_object* v_ns_2833_){
_start:
{
lean_object* v_name_2834_; lean_object* v_imported_2835_; lean_object* v_ctx_2836_; lean_object* v_scopes_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; uint8_t v___x_2841_; 
v_name_2834_ = lean_ctor_get(v_givenNameView_2831_, 0);
v_imported_2835_ = lean_ctor_get(v_givenNameView_2831_, 1);
v_ctx_2836_ = lean_ctor_get(v_givenNameView_2831_, 2);
v_scopes_2837_ = lean_ctor_get(v_givenNameView_2831_, 3);
lean_inc(v_name_2834_);
lean_inc(v_ns_2833_);
v___x_2838_ = l_Lean_Name_append(v_ns_2833_, v_name_2834_);
lean_inc(v_scopes_2837_);
lean_inc(v_ctx_2836_);
lean_inc(v_imported_2835_);
v___x_2839_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2839_, 0, v___x_2838_);
lean_ctor_set(v___x_2839_, 1, v_imported_2835_);
lean_ctor_set(v___x_2839_, 2, v_ctx_2836_);
lean_ctor_set(v___x_2839_, 3, v_scopes_2837_);
v___x_2840_ = l_Lean_MacroScopesView_review(v___x_2839_);
v___x_2841_ = lean_name_eq(v___x_2840_, v_fullDeclName_2832_);
lean_dec(v___x_2840_);
if (v___x_2841_ == 0)
{
if (lean_obj_tag(v_ns_2833_) == 1)
{
lean_object* v_pre_2842_; 
v_pre_2842_ = lean_ctor_get(v_ns_2833_, 0);
lean_inc(v_pre_2842_);
lean_dec_ref_known(v_ns_2833_, 2);
v_ns_2833_ = v_pre_2842_;
goto _start;
}
else
{
lean_object* v___x_2844_; 
lean_dec(v_ns_2833_);
lean_dec_ref(v_givenNameView_2831_);
lean_dec_ref(v_localDecl_2830_);
v___x_2844_ = lean_box(0);
return v___x_2844_;
}
}
else
{
lean_object* v___x_2845_; 
lean_dec(v_ns_2833_);
lean_dec_ref(v_givenNameView_2831_);
v___x_2845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2845_, 0, v_localDecl_2830_);
return v___x_2845_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go___boxed(lean_object* v_localDecl_2846_, lean_object* v_givenNameView_2847_, lean_object* v_fullDeclName_2848_, lean_object* v_ns_2849_){
_start:
{
lean_object* v_res_2850_; 
v_res_2850_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_localDecl_2846_, v_givenNameView_2847_, v_fullDeclName_2848_, v_ns_2849_);
lean_dec(v_fullDeclName_2848_);
return v_res_2850_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0(lean_object* v_localDecl_2851_, lean_object* v_givenName_2852_){
_start:
{
lean_object* v___x_2853_; uint8_t v___x_2854_; 
v___x_2853_ = l_Lean_LocalDecl_userName(v_localDecl_2851_);
v___x_2854_ = lean_name_eq(v___x_2853_, v_givenName_2852_);
lean_dec(v___x_2853_);
if (v___x_2854_ == 0)
{
lean_object* v___x_2855_; 
lean_dec_ref(v_localDecl_2851_);
v___x_2855_ = lean_box(0);
return v___x_2855_;
}
else
{
lean_object* v___x_2856_; 
v___x_2856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2856_, 0, v_localDecl_2851_);
return v___x_2856_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0___boxed(lean_object* v_localDecl_2857_, lean_object* v_givenName_2858_){
_start:
{
lean_object* v_res_2859_; 
v_res_2859_ = l_Lean_resolveLocalNameCore___redArg___lam__0(v_localDecl_2857_, v_givenName_2858_);
lean_dec(v_givenName_2858_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__1(lean_object* v_matchLocalDecl_x3f_2860_, lean_object* v_givenName_2861_, lean_object* v___f_2862_, lean_object* v_auxDeclToFullName_2863_, lean_object* v_currNamespace_2864_, lean_object* v_givenNameView_2865_, lean_object* v_x_2866_){
_start:
{
if (!lean_is_scalar(v_x_2866_))
{
lean_object* v_val_2867_; uint8_t v___x_2868_; 
v_val_2867_ = lean_ctor_get(v_x_2866_, 0);
v___x_2868_ = l_Lean_LocalDecl_isAuxDecl(v_val_2867_);
if (v___x_2868_ == 0)
{
lean_object* v___x_2869_; 
lean_inc(v_val_2867_);
lean_dec_ref_known(v_x_2866_, 1);
lean_dec_ref(v_givenNameView_2865_);
lean_dec(v_currNamespace_2864_);
lean_dec(v_auxDeclToFullName_2863_);
lean_dec_ref(v___f_2862_);
v___x_2869_ = lean_apply_2(v_matchLocalDecl_x3f_2860_, v_val_2867_, v_givenName_2861_);
return v___x_2869_;
}
else
{
lean_object* v___x_2870_; lean_object* v___x_2871_; 
v___x_2870_ = l_Lean_LocalDecl_fvarId(v_val_2867_);
v___x_2871_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_2862_, v_auxDeclToFullName_2863_, v___x_2870_);
if (lean_obj_tag(v___x_2871_) == 1)
{
lean_object* v_val_2872_; lean_object* v_fullDeclView_2873_; lean_object* v_name_2874_; lean_object* v_imported_2875_; lean_object* v_ctx_2876_; lean_object* v_scopes_2877_; lean_object* v___x_2879_; uint8_t v_isShared_2880_; uint8_t v_isSharedCheck_2897_; 
lean_dec(v_givenName_2861_);
lean_dec_ref(v_matchLocalDecl_x3f_2860_);
v_val_2872_ = lean_ctor_get(v___x_2871_, 0);
lean_inc(v_val_2872_);
lean_dec_ref_known(v___x_2871_, 1);
v_fullDeclView_2873_ = l_Lean_extractMacroScopes(v_val_2872_);
v_name_2874_ = lean_ctor_get(v_fullDeclView_2873_, 0);
v_imported_2875_ = lean_ctor_get(v_fullDeclView_2873_, 1);
v_ctx_2876_ = lean_ctor_get(v_fullDeclView_2873_, 2);
v_scopes_2877_ = lean_ctor_get(v_fullDeclView_2873_, 3);
v_isSharedCheck_2897_ = !lean_is_exclusive(v_fullDeclView_2873_);
if (v_isSharedCheck_2897_ == 0)
{
v___x_2879_ = v_fullDeclView_2873_;
v_isShared_2880_ = v_isSharedCheck_2897_;
goto v_resetjp_2878_;
}
else
{
lean_inc(v_scopes_2877_);
lean_inc(v_ctx_2876_);
lean_inc(v_imported_2875_);
lean_inc(v_name_2874_);
lean_dec(v_fullDeclView_2873_);
v___x_2879_ = lean_box(0);
v_isShared_2880_ = v_isSharedCheck_2897_;
goto v_resetjp_2878_;
}
v_resetjp_2878_:
{
lean_object* v___y_2882_; lean_object* v___x_2895_; 
lean_inc(v_name_2874_);
v___x_2895_ = l_Lean_privateToUserName_x3f(v_name_2874_);
if (!lean_is_scalar(v___x_2895_))
{
lean_object* v_val_2896_; 
lean_dec(v_name_2874_);
v_val_2896_ = lean_ctor_get(v___x_2895_, 0);
lean_inc(v_val_2896_);
lean_dec_ref_known(v___x_2895_, 1);
v___y_2882_ = v_val_2896_;
goto v___jp_2881_;
}
else
{
v___y_2882_ = v_name_2874_;
goto v___jp_2881_;
}
v___jp_2881_:
{
lean_object* v_fullDeclView_2884_; 
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 0, v___y_2882_);
v_fullDeclView_2884_ = v___x_2879_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2894_; 
v_reuseFailAlloc_2894_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2894_, 0, v___y_2882_);
lean_ctor_set(v_reuseFailAlloc_2894_, 1, v_imported_2875_);
lean_ctor_set(v_reuseFailAlloc_2894_, 2, v_ctx_2876_);
lean_ctor_set(v_reuseFailAlloc_2894_, 3, v_scopes_2877_);
v_fullDeclView_2884_ = v_reuseFailAlloc_2894_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
lean_object* v_fullDeclName_2885_; uint8_t v___x_2886_; 
lean_inc_ref(v_fullDeclView_2884_);
v_fullDeclName_2885_ = l_Lean_MacroScopesView_review(v_fullDeclView_2884_);
v___x_2886_ = l_Lean_Name_isPrefixOf(v_currNamespace_2864_, v_fullDeclName_2885_);
if (v___x_2886_ == 0)
{
lean_object* v___x_2887_; 
lean_inc(v_val_2867_);
lean_dec_ref(v_fullDeclView_2884_);
lean_dec_ref_known(v_x_2866_, 1);
v___x_2887_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_val_2867_, v_givenNameView_2865_, v_fullDeclName_2885_, v_currNamespace_2864_);
lean_dec(v_fullDeclName_2885_);
return v___x_2887_;
}
else
{
lean_object* v___x_2888_; lean_object* v_localDeclNameView_2889_; uint8_t v___x_2890_; 
lean_dec(v_fullDeclName_2885_);
lean_dec(v_currNamespace_2864_);
v___x_2888_ = l_Lean_LocalDecl_userName(v_val_2867_);
v_localDeclNameView_2889_ = l_Lean_extractMacroScopes(v___x_2888_);
v___x_2890_ = l_Lean_MacroScopesView_isSuffixOf(v_localDeclNameView_2889_, v_givenNameView_2865_);
lean_dec_ref(v_localDeclNameView_2889_);
if (v___x_2890_ == 0)
{
lean_object* v___x_2891_; 
lean_dec_ref(v_fullDeclView_2884_);
lean_dec_ref_known(v_x_2866_, 1);
lean_dec_ref(v_givenNameView_2865_);
v___x_2891_ = lean_box(0);
return v___x_2891_;
}
else
{
uint8_t v___x_2892_; 
v___x_2892_ = l_Lean_MacroScopesView_isSuffixOf(v_givenNameView_2865_, v_fullDeclView_2884_);
lean_dec_ref(v_fullDeclView_2884_);
lean_dec_ref(v_givenNameView_2865_);
if (v___x_2892_ == 0)
{
lean_object* v___x_2893_; 
lean_dec_ref_known(v_x_2866_, 1);
v___x_2893_ = lean_box(0);
return v___x_2893_;
}
else
{
return v_x_2866_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2898_; 
lean_inc(v_val_2867_);
lean_dec(v___x_2871_);
lean_dec_ref_known(v_x_2866_, 1);
lean_dec_ref(v_givenNameView_2865_);
lean_dec(v_currNamespace_2864_);
v___x_2898_ = lean_apply_2(v_matchLocalDecl_x3f_2860_, v_val_2867_, v_givenName_2861_);
return v___x_2898_;
}
}
}
else
{
lean_dec_ref(v_givenNameView_2865_);
lean_dec(v_currNamespace_2864_);
lean_dec(v_auxDeclToFullName_2863_);
lean_dec_ref(v___f_2862_);
lean_dec(v_givenName_2861_);
lean_dec_ref(v_matchLocalDecl_x3f_2860_);
return v_x_2866_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2(lean_object* v_localDecl_x3f_2899_, lean_object* v_matchLocalDecl_x3f_2900_, lean_object* v_givenName_2901_, lean_object* v_x_2902_){
_start:
{
if (!lean_is_scalar(v_x_2902_))
{
lean_object* v_val_2903_; uint8_t v___x_2904_; 
v_val_2903_ = lean_ctor_get(v_x_2902_, 0);
lean_inc(v_val_2903_);
lean_dec_ref_known(v_x_2902_, 1);
v___x_2904_ = l_Lean_LocalDecl_isAuxDecl(v_val_2903_);
if (v___x_2904_ == 0)
{
lean_dec(v_val_2903_);
lean_dec(v_givenName_2901_);
lean_dec_ref(v_matchLocalDecl_x3f_2900_);
lean_inc(v_localDecl_x3f_2899_);
return v_localDecl_x3f_2899_;
}
else
{
lean_object* v___x_2905_; 
v___x_2905_ = lean_apply_2(v_matchLocalDecl_x3f_2900_, v_val_2903_, v_givenName_2901_);
return v___x_2905_;
}
}
else
{
lean_dec(v_givenName_2901_);
lean_dec_ref(v_matchLocalDecl_x3f_2900_);
return v_x_2902_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2___boxed(lean_object* v_localDecl_x3f_2906_, lean_object* v_matchLocalDecl_x3f_2907_, lean_object* v_givenName_2908_, lean_object* v_x_2909_){
_start:
{
lean_object* v_res_2910_; 
v_res_2910_ = l_Lean_resolveLocalNameCore___redArg___lam__2(v_localDecl_x3f_2906_, v_matchLocalDecl_x3f_2907_, v_givenName_2908_, v_x_2909_);
lean_dec(v_localDecl_x3f_2906_);
return v_res_2910_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3(lean_object* v_matchLocalDecl_x3f_2930_, lean_object* v___f_2931_, lean_object* v_auxDeclToFullName_2932_, lean_object* v_currNamespace_2933_, lean_object* v_decls_2934_, lean_object* v_givenNameView_2935_){
_start:
{
lean_object* v_givenName_2936_; lean_object* v___f_2937_; lean_object* v___x_2938_; lean_object* v_localDecl_x3f_2939_; 
lean_inc_ref(v_givenNameView_2935_);
v_givenName_2936_ = l_Lean_MacroScopesView_review(v_givenNameView_2935_);
lean_inc(v_givenName_2936_);
lean_inc_ref(v_matchLocalDecl_x3f_2930_);
v___f_2937_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2937_, 0, v_matchLocalDecl_x3f_2930_);
lean_closure_set(v___f_2937_, 1, v_givenName_2936_);
lean_closure_set(v___f_2937_, 2, v___f_2931_);
lean_closure_set(v___f_2937_, 3, v_auxDeclToFullName_2932_);
lean_closure_set(v___f_2937_, 4, v_currNamespace_2933_);
lean_closure_set(v___f_2937_, 5, v_givenNameView_2935_);
v___x_2938_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9));
lean_inc_ref(v_decls_2934_);
v_localDecl_x3f_2939_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2938_, v_decls_2934_, v___f_2937_);
if (!lean_is_scalar(v_localDecl_x3f_2939_))
{
lean_dec(v_givenName_2936_);
lean_dec_ref(v_decls_2934_);
lean_dec_ref(v_matchLocalDecl_x3f_2930_);
return v_localDecl_x3f_2939_;
}
else
{
lean_object* v___f_2940_; lean_object* v___x_2941_; 
v___f_2940_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2940_, 0, v_localDecl_x3f_2939_);
lean_closure_set(v___f_2940_, 1, v_matchLocalDecl_x3f_2930_);
lean_closure_set(v___f_2940_, 2, v_givenName_2936_);
v___x_2941_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2938_, v_decls_2934_, v___f_2940_);
return v___x_2941_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__4(lean_object* v_view_2942_, lean_object* v_matchLocalDecl_x3f_2943_, lean_object* v___f_2944_, lean_object* v_auxDeclToFullName_2945_, lean_object* v_decls_2946_, lean_object* v_inst_2947_, lean_object* v_inst_2948_, lean_object* v_inst_2949_, lean_object* v_inst_2950_, lean_object* v_inst_2951_, lean_object* v_inst_2952_, lean_object* v_currNamespace_2953_){
_start:
{
lean_object* v_name_2954_; lean_object* v_findLocalDecl_x3f_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2958_; 
v_name_2954_ = lean_ctor_get(v_view_2942_, 0);
lean_inc(v_name_2954_);
v_findLocalDecl_x3f_2955_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__3), 6, 5);
lean_closure_set(v_findLocalDecl_x3f_2955_, 0, v_matchLocalDecl_x3f_2943_);
lean_closure_set(v_findLocalDecl_x3f_2955_, 1, v___f_2944_);
lean_closure_set(v_findLocalDecl_x3f_2955_, 2, v_auxDeclToFullName_2945_);
lean_closure_set(v_findLocalDecl_x3f_2955_, 3, v_currNamespace_2953_);
lean_closure_set(v_findLocalDecl_x3f_2955_, 4, v_decls_2946_);
v___x_2956_ = lean_box(0);
v___x_2957_ = lean_box(0);
v___x_2958_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(v_inst_2947_, v_inst_2948_, v_inst_2949_, v_inst_2950_, v_inst_2951_, v_inst_2952_, v_view_2942_, v_findLocalDecl_x3f_2955_, v_name_2954_, v___x_2956_, v___x_2957_);
return v___x_2958_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg(lean_object* v_inst_2961_, lean_object* v_inst_2962_, lean_object* v_inst_2963_, lean_object* v_inst_2964_, lean_object* v_inst_2965_, lean_object* v_inst_2966_, lean_object* v_view_2967_, lean_object* v_decls_2968_, lean_object* v_auxDeclToFullName_2969_){
_start:
{
lean_object* v_toBind_2970_; lean_object* v_getCurrNamespace_2971_; lean_object* v___f_2972_; lean_object* v_matchLocalDecl_x3f_2973_; lean_object* v___f_2974_; lean_object* v___x_2975_; 
v_toBind_2970_ = lean_ctor_get(v_inst_2961_, 1);
lean_inc(v_toBind_2970_);
v_getCurrNamespace_2971_ = lean_ctor_get(v_inst_2962_, 0);
lean_inc(v_getCurrNamespace_2971_);
v___f_2972_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___closed__0));
v_matchLocalDecl_x3f_2973_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___closed__1));
v___f_2974_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__4), 12, 11);
lean_closure_set(v___f_2974_, 0, v_view_2967_);
lean_closure_set(v___f_2974_, 1, v_matchLocalDecl_x3f_2973_);
lean_closure_set(v___f_2974_, 2, v___f_2972_);
lean_closure_set(v___f_2974_, 3, v_auxDeclToFullName_2969_);
lean_closure_set(v___f_2974_, 4, v_decls_2968_);
lean_closure_set(v___f_2974_, 5, v_inst_2961_);
lean_closure_set(v___f_2974_, 6, v_inst_2962_);
lean_closure_set(v___f_2974_, 7, v_inst_2963_);
lean_closure_set(v___f_2974_, 8, v_inst_2964_);
lean_closure_set(v___f_2974_, 9, v_inst_2965_);
lean_closure_set(v___f_2974_, 10, v_inst_2966_);
v___x_2975_ = lean_apply_4(v_toBind_2970_, lean_box(0), lean_box(0), v_getCurrNamespace_2971_, v___f_2974_);
return v___x_2975_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore(lean_object* v_m_2976_, lean_object* v_inst_2977_, lean_object* v_inst_2978_, lean_object* v_inst_2979_, lean_object* v_inst_2980_, lean_object* v_inst_2981_, lean_object* v_inst_2982_, lean_object* v_view_2983_, lean_object* v_decls_2984_, lean_object* v_auxDeclToFullName_2985_){
_start:
{
lean_object* v___x_2986_; 
v___x_2986_ = l_Lean_resolveLocalNameCore___redArg(v_inst_2977_, v_inst_2978_, v_inst_2979_, v_inst_2980_, v_inst_2981_, v_inst_2982_, v_view_2983_, v_decls_2984_, v_auxDeclToFullName_2985_);
return v___x_2986_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg___lam__0(lean_object* v_n_2987_, lean_object* v_inst_2988_, lean_object* v_inst_2989_, lean_object* v_inst_2990_, lean_object* v_inst_2991_, lean_object* v_inst_2992_, lean_object* v_inst_2993_, lean_object* v_lctx_2994_){
_start:
{
lean_object* v_decls_2995_; lean_object* v_auxDeclToFullName_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; 
v_decls_2995_ = lean_ctor_get(v_lctx_2994_, 1);
lean_inc_ref(v_decls_2995_);
v_auxDeclToFullName_2996_ = lean_ctor_get(v_lctx_2994_, 2);
lean_inc(v_auxDeclToFullName_2996_);
lean_dec_ref(v_lctx_2994_);
v___x_2997_ = l_Lean_extractMacroScopes(v_n_2987_);
v___x_2998_ = l_Lean_resolveLocalNameCore___redArg(v_inst_2988_, v_inst_2989_, v_inst_2990_, v_inst_2991_, v_inst_2992_, v_inst_2993_, v___x_2997_, v_decls_2995_, v_auxDeclToFullName_2996_);
return v___x_2998_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg(lean_object* v_inst_2999_, lean_object* v_inst_3000_, lean_object* v_inst_3001_, lean_object* v_inst_3002_, lean_object* v_inst_3003_, lean_object* v_inst_3004_, lean_object* v_inst_3005_, lean_object* v_n_3006_){
_start:
{
lean_object* v_toBind_3007_; lean_object* v___f_3008_; lean_object* v___x_3009_; 
v_toBind_3007_ = lean_ctor_get(v_inst_2999_, 1);
lean_inc(v_toBind_3007_);
v___f_3008_ = lean_alloc_closure((void*)(l_Lean_resolveLocalName___redArg___lam__0), 8, 7);
lean_closure_set(v___f_3008_, 0, v_n_3006_);
lean_closure_set(v___f_3008_, 1, v_inst_2999_);
lean_closure_set(v___f_3008_, 2, v_inst_3000_);
lean_closure_set(v___f_3008_, 3, v_inst_3001_);
lean_closure_set(v___f_3008_, 4, v_inst_3002_);
lean_closure_set(v___f_3008_, 5, v_inst_3003_);
lean_closure_set(v___f_3008_, 6, v_inst_3004_);
v___x_3009_ = lean_apply_4(v_toBind_3007_, lean_box(0), lean_box(0), v_inst_3005_, v___f_3008_);
return v___x_3009_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName(lean_object* v_m_3010_, lean_object* v_inst_3011_, lean_object* v_inst_3012_, lean_object* v_inst_3013_, lean_object* v_inst_3014_, lean_object* v_inst_3015_, lean_object* v_inst_3016_, lean_object* v_inst_3017_, lean_object* v_n_3018_){
_start:
{
lean_object* v___x_3019_; 
v___x_3019_ = l_Lean_resolveLocalName___redArg(v_inst_3011_, v_inst_3012_, v_inst_3013_, v_inst_3014_, v_inst_3015_, v_inst_3016_, v_inst_3017_, v_n_3018_);
return v___x_3019_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0(lean_object* v_toPure_3020_, uint8_t v_____do__lift_3021_){
_start:
{
lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; 
v___x_3022_ = lean_box(v_____do__lift_3021_);
v___x_3023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3023_, 0, v___x_3022_);
v___x_3024_ = lean_apply_2(v_toPure_3020_, lean_box(0), v___x_3023_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0___boxed(lean_object* v_toPure_3025_, lean_object* v_____do__lift_3026_){
_start:
{
uint8_t v_____do__lift_604__boxed_3027_; lean_object* v_res_3028_; 
v_____do__lift_604__boxed_3027_ = lean_unbox(v_____do__lift_3026_);
v_res_3028_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0(v_toPure_3025_, v_____do__lift_604__boxed_3027_);
return v_res_3028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__1(lean_object* v_toPure_3029_, lean_object* v___y_3030_, lean_object* v_____do__lift_3031_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3031_))
{
lean_object* v___x_3035_; uint8_t v_isShared_3036_; uint8_t v_isSharedCheck_3041_; 
v_isSharedCheck_3041_ = !lean_is_exclusive(v_____do__lift_3031_);
if (v_isSharedCheck_3041_ == 0)
{
lean_object* v_unused_3042_; 
v_unused_3042_ = lean_ctor_get(v_____do__lift_3031_, 0);
lean_dec(v_unused_3042_);
v___x_3035_ = v_____do__lift_3031_;
v_isShared_3036_ = v_isSharedCheck_3041_;
goto v_resetjp_3034_;
}
else
{
lean_dec(v_____do__lift_3031_);
v___x_3035_ = lean_box(0);
v_isShared_3036_ = v_isSharedCheck_3041_;
goto v_resetjp_3034_;
}
v_resetjp_3034_:
{
lean_object* v___x_3038_; 
if (v_isShared_3036_ == 0)
{
lean_ctor_set(v___x_3035_, 0, v___y_3030_);
v___x_3038_ = v___x_3035_;
goto v_reusejp_3037_;
}
else
{
lean_object* v_reuseFailAlloc_3040_; 
v_reuseFailAlloc_3040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3040_, 0, v___y_3030_);
v___x_3038_ = v_reuseFailAlloc_3040_;
goto v_reusejp_3037_;
}
v_reusejp_3037_:
{
lean_object* v___x_3039_; 
v___x_3039_ = lean_apply_2(v_toPure_3029_, lean_box(0), v___x_3038_);
return v___x_3039_;
}
}
}
else
{
lean_object* v___x_3032_; lean_object* v___x_3033_; 
lean_dec(v___y_3030_);
v___x_3032_ = lean_box(0);
v___x_3033_ = lean_apply_2(v_toPure_3029_, lean_box(0), v___x_3032_);
return v___x_3033_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2(lean_object* v_toPure_3045_, lean_object* v_toBind_3046_, lean_object* v___f_3047_, lean_object* v_____do__lift_3048_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3048_))
{
lean_object* v_val_3051_; uint8_t v___x_3052_; 
v_val_3051_ = lean_ctor_get(v_____do__lift_3048_, 0);
v___x_3052_ = lean_unbox(v_val_3051_);
if (v___x_3052_ == 0)
{
lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; 
v___x_3053_ = lean_box(0);
v___x_3054_ = lean_apply_2(v_toPure_3045_, lean_box(0), v___x_3053_);
v___x_3055_ = lean_apply_4(v_toBind_3046_, lean_box(0), lean_box(0), v___x_3054_, v___f_3047_);
return v___x_3055_;
}
else
{
lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3056_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
v___x_3057_ = lean_apply_2(v_toPure_3045_, lean_box(0), v___x_3056_);
v___x_3058_ = lean_apply_4(v_toBind_3046_, lean_box(0), lean_box(0), v___x_3057_, v___f_3047_);
return v___x_3058_;
}
}
else
{
lean_object* v___x_3049_; lean_object* v___x_3050_; 
lean_dec(v___f_3047_);
lean_dec(v_toBind_3046_);
v___x_3049_ = lean_box(0);
v___x_3050_ = lean_apply_2(v_toPure_3045_, lean_box(0), v___x_3049_);
return v___x_3050_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___boxed(lean_object* v_toPure_3059_, lean_object* v_toBind_3060_, lean_object* v___f_3061_, lean_object* v_____do__lift_3062_){
_start:
{
lean_object* v_res_3063_; 
v_res_3063_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2(v_toPure_3059_, v_toBind_3060_, v___f_3061_, v_____do__lift_3062_);
lean_dec(v_____do__lift_3062_);
return v_res_3063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3(lean_object* v_toPure_3064_, lean_object* v_filter_3065_, lean_object* v___y_3066_, lean_object* v_toBind_3067_, lean_object* v___f_3068_, lean_object* v___f_3069_, lean_object* v_____do__lift_3070_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3070_))
{
lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; 
lean_dec(v_toPure_3064_);
v___x_3073_ = lean_apply_1(v_filter_3065_, v___y_3066_);
lean_inc(v_toBind_3067_);
v___x_3074_ = lean_apply_4(v_toBind_3067_, lean_box(0), lean_box(0), v___x_3073_, v___f_3068_);
v___x_3075_ = lean_apply_4(v_toBind_3067_, lean_box(0), lean_box(0), v___x_3074_, v___f_3069_);
return v___x_3075_;
}
else
{
lean_object* v___x_3071_; lean_object* v___x_3072_; 
lean_dec(v___f_3069_);
lean_dec(v___f_3068_);
lean_dec(v_toBind_3067_);
lean_dec(v___y_3066_);
lean_dec(v_filter_3065_);
v___x_3071_ = lean_box(0);
v___x_3072_ = lean_apply_2(v_toPure_3064_, lean_box(0), v___x_3071_);
return v___x_3072_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3___boxed(lean_object* v_toPure_3076_, lean_object* v_filter_3077_, lean_object* v___y_3078_, lean_object* v_toBind_3079_, lean_object* v___f_3080_, lean_object* v___f_3081_, lean_object* v_____do__lift_3082_){
_start:
{
lean_object* v_res_3083_; 
v_res_3083_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3(v_toPure_3076_, v_filter_3077_, v___y_3078_, v_toBind_3079_, v___f_3080_, v___f_3081_, v_____do__lift_3082_);
lean_dec(v_____do__lift_3082_);
return v_res_3083_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4(lean_object* v_toPure_3084_, lean_object* v_n_u2080_3085_, lean_object* v_toBind_3086_, lean_object* v___f_3087_, lean_object* v_____do__lift_3088_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3088_))
{
lean_object* v_val_3094_; 
v_val_3094_ = lean_ctor_get(v_____do__lift_3088_, 0);
if (lean_obj_tag(v_val_3094_) == 1)
{
lean_object* v_tail_3095_; 
v_tail_3095_ = lean_ctor_get(v_val_3094_, 1);
if (lean_obj_tag(v_tail_3095_) == 0)
{
lean_object* v_head_3096_; lean_object* v_fst_3097_; uint8_t v___x_3098_; 
v_head_3096_ = lean_ctor_get(v_val_3094_, 0);
v_fst_3097_ = lean_ctor_get(v_head_3096_, 0);
v___x_3098_ = lean_name_eq(v_fst_3097_, v_n_u2080_3085_);
if (v___x_3098_ == 0)
{
lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; 
v___x_3099_ = lean_box(0);
v___x_3100_ = lean_apply_2(v_toPure_3084_, lean_box(0), v___x_3099_);
v___x_3101_ = lean_apply_4(v_toBind_3086_, lean_box(0), lean_box(0), v___x_3100_, v___f_3087_);
return v___x_3101_;
}
else
{
lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3102_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
v___x_3103_ = lean_apply_2(v_toPure_3084_, lean_box(0), v___x_3102_);
v___x_3104_ = lean_apply_4(v_toBind_3086_, lean_box(0), lean_box(0), v___x_3103_, v___f_3087_);
return v___x_3104_;
}
}
else
{
lean_dec(v___f_3087_);
lean_dec(v_toBind_3086_);
goto v___jp_3089_;
}
}
else
{
lean_dec(v___f_3087_);
lean_dec(v_toBind_3086_);
goto v___jp_3089_;
}
}
else
{
lean_object* v___x_3092_; lean_object* v___x_3093_; 
lean_dec(v___f_3087_);
lean_dec(v_toBind_3086_);
v___x_3092_ = lean_box(0);
v___x_3093_ = lean_apply_2(v_toPure_3084_, lean_box(0), v___x_3092_);
return v___x_3093_;
}
v___jp_3089_:
{
lean_object* v___x_3090_; lean_object* v___x_3091_; 
v___x_3090_ = lean_box(0);
v___x_3091_ = lean_apply_2(v_toPure_3084_, lean_box(0), v___x_3090_);
return v___x_3091_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4___boxed(lean_object* v_toPure_3105_, lean_object* v_n_u2080_3106_, lean_object* v_toBind_3107_, lean_object* v___f_3108_, lean_object* v_____do__lift_3109_){
_start:
{
lean_object* v_res_3110_; 
v_res_3110_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4(v_toPure_3105_, v_n_u2080_3106_, v_toBind_3107_, v___f_3108_, v_____do__lift_3109_);
lean_dec(v_____do__lift_3109_);
lean_dec(v_n_u2080_3106_);
return v_res_3110_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(lean_object* v_inst_3111_, lean_object* v_inst_3112_, lean_object* v_inst_3113_, lean_object* v_inst_3114_, lean_object* v_inst_3115_, lean_object* v_inst_3116_, lean_object* v_n_u2080_3117_, lean_object* v_filter_3118_, lean_object* v_view_x3f_3119_, lean_object* v_n_3120_){
_start:
{
lean_object* v___f_3121_; lean_object* v___f_3122_; lean_object* v___f_3123_; lean_object* v___f_3124_; lean_object* v___f_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v_toApplicative_3133_; lean_object* v_getEnv_3134_; lean_object* v_modifyEnv_3135_; lean_object* v___x_3137_; uint8_t v_isShared_3138_; uint8_t v_isSharedCheck_3173_; 
lean_inc_ref_n(v_inst_3111_, 8);
v___f_3121_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_3121_, 0, v_inst_3111_);
v___f_3122_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_3122_, 0, v_inst_3111_);
v___f_3123_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__6), 5, 1);
lean_closure_set(v___f_3123_, 0, v_inst_3111_);
v___f_3124_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_3124_, 0, v_inst_3111_);
v___f_3125_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__11), 5, 1);
lean_closure_set(v___f_3125_, 0, v_inst_3111_);
v___x_3126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3126_, 0, v___f_3121_);
lean_ctor_set(v___x_3126_, 1, v___f_3122_);
v___x_3127_ = lean_alloc_closure((void*)(l_OptionT_pure), 4, 2);
lean_closure_set(v___x_3127_, 0, lean_box(0));
lean_closure_set(v___x_3127_, 1, v_inst_3111_);
v___x_3128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3128_, 0, v___x_3126_);
lean_ctor_set(v___x_3128_, 1, v___x_3127_);
lean_ctor_set(v___x_3128_, 2, v___f_3123_);
lean_ctor_set(v___x_3128_, 3, v___f_3124_);
lean_ctor_set(v___x_3128_, 4, v___f_3125_);
v___x_3129_ = lean_alloc_closure((void*)(l_OptionT_bind), 6, 2);
lean_closure_set(v___x_3129_, 0, lean_box(0));
lean_closure_set(v___x_3129_, 1, v_inst_3111_);
v___x_3130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3130_, 0, v___x_3128_);
lean_ctor_set(v___x_3130_, 1, v___x_3129_);
v___x_3131_ = lean_alloc_closure((void*)(l_OptionT_lift), 4, 2);
lean_closure_set(v___x_3131_, 0, lean_box(0));
lean_closure_set(v___x_3131_, 1, v_inst_3111_);
lean_inc_ref(v___x_3131_);
v___x_3132_ = l_Lean_instMonadResolveNameOfMonadLift___redArg(v___x_3131_, v_inst_3112_);
v_toApplicative_3133_ = lean_ctor_get(v_inst_3111_, 0);
lean_inc_ref(v_toApplicative_3133_);
v_getEnv_3134_ = lean_ctor_get(v_inst_3113_, 0);
v_modifyEnv_3135_ = lean_ctor_get(v_inst_3113_, 1);
v_isSharedCheck_3173_ = !lean_is_exclusive(v_inst_3113_);
if (v_isSharedCheck_3173_ == 0)
{
v___x_3137_ = v_inst_3113_;
v_isShared_3138_ = v_isSharedCheck_3173_;
goto v_resetjp_3136_;
}
else
{
lean_inc(v_modifyEnv_3135_);
lean_inc(v_getEnv_3134_);
lean_dec(v_inst_3113_);
v___x_3137_ = lean_box(0);
v_isShared_3138_ = v_isSharedCheck_3173_;
goto v_resetjp_3136_;
}
v_resetjp_3136_:
{
lean_object* v_toBind_3139_; lean_object* v_toPure_3140_; lean_object* v___f_3141_; lean_object* v___f_3142_; lean_object* v___f_3143_; lean_object* v___x_3144_; lean_object* v___x_3146_; 
v_toBind_3139_ = lean_ctor_get(v_inst_3111_, 1);
lean_inc_n(v_toBind_3139_, 2);
lean_dec_ref(v_inst_3111_);
v_toPure_3140_ = lean_ctor_get(v_toApplicative_3133_, 1);
lean_inc_n(v_toPure_3140_, 3);
lean_dec_ref(v_toApplicative_3133_);
lean_inc_ref(v___x_3131_);
v___f_3141_ = lean_alloc_closure((void*)(l_Lean_instMonadEnvOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3141_, 0, v_modifyEnv_3135_);
lean_closure_set(v___f_3141_, 1, v___x_3131_);
v___f_3142_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3142_, 0, v_toPure_3140_);
v___f_3143_ = lean_alloc_closure((void*)(l_OptionT_lift___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3143_, 0, v_toPure_3140_);
v___x_3144_ = lean_apply_4(v_toBind_3139_, lean_box(0), lean_box(0), v_getEnv_3134_, v___f_3143_);
if (v_isShared_3138_ == 0)
{
lean_ctor_set(v___x_3137_, 1, v___f_3141_);
lean_ctor_set(v___x_3137_, 0, v___x_3144_);
v___x_3146_ = v___x_3137_;
goto v_reusejp_3145_;
}
else
{
lean_object* v_reuseFailAlloc_3172_; 
v_reuseFailAlloc_3172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3172_, 0, v___x_3144_);
lean_ctor_set(v_reuseFailAlloc_3172_, 1, v___f_3141_);
v___x_3146_ = v_reuseFailAlloc_3172_;
goto v_reusejp_3145_;
}
v_reusejp_3145_:
{
lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___f_3149_; lean_object* v___y_3151_; 
lean_inc_ref_n(v___x_3131_, 2);
v___x_3147_ = l_Lean_instMonadOptionsOfMonadLift___redArg(v___x_3131_, v_inst_3114_);
v___x_3148_ = l_Lean_instMonadLogOfMonadLift___redArg(v___x_3131_, v_inst_3115_);
v___f_3149_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3149_, 0, v_inst_3116_);
lean_closure_set(v___f_3149_, 1, v___x_3131_);
if (lean_obj_tag(v_view_x3f_3119_) == 1)
{
lean_object* v_val_3159_; lean_object* v_imported_3160_; lean_object* v_ctx_3161_; lean_object* v_scopes_3162_; lean_object* v___x_3164_; uint8_t v_isShared_3165_; uint8_t v_isSharedCheck_3170_; 
v_val_3159_ = lean_ctor_get(v_view_x3f_3119_, 0);
lean_inc(v_val_3159_);
lean_dec_ref_known(v_view_x3f_3119_, 1);
v_imported_3160_ = lean_ctor_get(v_val_3159_, 1);
v_ctx_3161_ = lean_ctor_get(v_val_3159_, 2);
v_scopes_3162_ = lean_ctor_get(v_val_3159_, 3);
v_isSharedCheck_3170_ = !lean_is_exclusive(v_val_3159_);
if (v_isSharedCheck_3170_ == 0)
{
lean_object* v_unused_3171_; 
v_unused_3171_ = lean_ctor_get(v_val_3159_, 0);
lean_dec(v_unused_3171_);
v___x_3164_ = v_val_3159_;
v_isShared_3165_ = v_isSharedCheck_3170_;
goto v_resetjp_3163_;
}
else
{
lean_inc(v_scopes_3162_);
lean_inc(v_ctx_3161_);
lean_inc(v_imported_3160_);
lean_dec(v_val_3159_);
v___x_3164_ = lean_box(0);
v_isShared_3165_ = v_isSharedCheck_3170_;
goto v_resetjp_3163_;
}
v_resetjp_3163_:
{
lean_object* v___x_3167_; 
if (v_isShared_3165_ == 0)
{
lean_ctor_set(v___x_3164_, 0, v_n_3120_);
v___x_3167_ = v___x_3164_;
goto v_reusejp_3166_;
}
else
{
lean_object* v_reuseFailAlloc_3169_; 
v_reuseFailAlloc_3169_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3169_, 0, v_n_3120_);
lean_ctor_set(v_reuseFailAlloc_3169_, 1, v_imported_3160_);
lean_ctor_set(v_reuseFailAlloc_3169_, 2, v_ctx_3161_);
lean_ctor_set(v_reuseFailAlloc_3169_, 3, v_scopes_3162_);
v___x_3167_ = v_reuseFailAlloc_3169_;
goto v_reusejp_3166_;
}
v_reusejp_3166_:
{
lean_object* v___x_3168_; 
v___x_3168_ = l_Lean_MacroScopesView_review(v___x_3167_);
v___y_3151_ = v___x_3168_;
goto v___jp_3150_;
}
}
}
else
{
lean_dec(v_view_x3f_3119_);
v___y_3151_ = v_n_3120_;
goto v___jp_3150_;
}
v___jp_3150_:
{
lean_object* v___f_3152_; lean_object* v___f_3153_; lean_object* v___f_3154_; lean_object* v___f_3155_; uint8_t v___x_3156_; lean_object* v___x_3157_; lean_object* v___x_3158_; 
lean_inc_n(v___y_3151_, 2);
lean_inc_n(v_toPure_3140_, 3);
v___f_3152_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3152_, 0, v_toPure_3140_);
lean_closure_set(v___f_3152_, 1, v___y_3151_);
lean_inc_n(v_toBind_3139_, 3);
v___f_3153_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_3153_, 0, v_toPure_3140_);
lean_closure_set(v___f_3153_, 1, v_toBind_3139_);
lean_closure_set(v___f_3153_, 2, v___f_3152_);
v___f_3154_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_3154_, 0, v_toPure_3140_);
lean_closure_set(v___f_3154_, 1, v_filter_3118_);
lean_closure_set(v___f_3154_, 2, v___y_3151_);
lean_closure_set(v___f_3154_, 3, v_toBind_3139_);
lean_closure_set(v___f_3154_, 4, v___f_3142_);
lean_closure_set(v___f_3154_, 5, v___f_3153_);
v___f_3155_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4___boxed), 5, 4);
lean_closure_set(v___f_3155_, 0, v_toPure_3140_);
lean_closure_set(v___f_3155_, 1, v_n_u2080_3117_);
lean_closure_set(v___f_3155_, 2, v_toBind_3139_);
lean_closure_set(v___f_3155_, 3, v___f_3154_);
v___x_3156_ = 0;
v___x_3157_ = l_Lean_resolveGlobalName___redArg(v___x_3130_, v___x_3132_, v___x_3146_, v___x_3147_, v___x_3148_, v___f_3149_, v___y_3151_, v___x_3156_);
v___x_3158_ = lean_apply_4(v_toBind_3139_, lean_box(0), lean_box(0), v___x_3157_, v___f_3155_);
return v___x_3158_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve(lean_object* v_m_3174_, lean_object* v_inst_3175_, lean_object* v_inst_3176_, lean_object* v_inst_3177_, lean_object* v_inst_3178_, lean_object* v_inst_3179_, lean_object* v_inst_3180_, lean_object* v_n_u2080_3181_, lean_object* v_filter_3182_, lean_object* v_view_x3f_3183_, lean_object* v_n_3184_){
_start:
{
lean_object* v___x_3185_; 
v___x_3185_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3175_, v_inst_3176_, v_inst_3177_, v_inst_3178_, v_inst_3179_, v_inst_3180_, v_n_u2080_3181_, v_filter_3182_, v_view_x3f_3183_, v_n_3184_);
return v___x_3185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__0(lean_object* v_toPure_3186_, lean_object* v_____do__lift_3187_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3187_))
{
lean_object* v_val_3190_; lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3198_; 
v_val_3190_ = lean_ctor_get(v_____do__lift_3187_, 0);
v_isSharedCheck_3198_ = !lean_is_exclusive(v_____do__lift_3187_);
if (v_isSharedCheck_3198_ == 0)
{
v___x_3192_ = v_____do__lift_3187_;
v_isShared_3193_ = v_isSharedCheck_3198_;
goto v_resetjp_3191_;
}
else
{
lean_inc(v_val_3190_);
lean_dec(v_____do__lift_3187_);
v___x_3192_ = lean_box(0);
v_isShared_3193_ = v_isSharedCheck_3198_;
goto v_resetjp_3191_;
}
v_resetjp_3191_:
{
lean_object* v___x_3195_; 
if (v_isShared_3193_ == 0)
{
v___x_3195_ = v___x_3192_;
goto v_reusejp_3194_;
}
else
{
lean_object* v_reuseFailAlloc_3197_; 
v_reuseFailAlloc_3197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3197_, 0, v_val_3190_);
v___x_3195_ = v_reuseFailAlloc_3197_;
goto v_reusejp_3194_;
}
v_reusejp_3194_:
{
lean_object* v___x_3196_; 
v___x_3196_ = lean_apply_2(v_toPure_3186_, lean_box(0), v___x_3195_);
return v___x_3196_;
}
}
}
else
{
lean_object* v___x_3188_; lean_object* v___x_3189_; 
v___x_3188_ = lean_box(0);
v___x_3189_ = lean_apply_2(v_toPure_3186_, lean_box(0), v___x_3188_);
return v___x_3189_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1(lean_object* v_toPure_3203_, lean_object* v_____x_3204_){
_start:
{
if (!lean_is_scalar(v_____x_3204_))
{
lean_object* v___x_3207_; 
v___x_3207_ = lean_apply_2(v_toPure_3203_, lean_box(0), v_____x_3204_);
return v___x_3207_;
}
else
{
lean_object* v___x_3205_; lean_object* v___x_3206_; 
v___x_3205_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__1));
v___x_3206_ = lean_apply_2(v_toPure_3203_, lean_box(0), v___x_3205_);
return v___x_3206_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__2(lean_object* v_toPure_3208_, lean_object* v_____do__lift_3209_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3209_))
{
lean_object* v_val_3212_; lean_object* v___x_3214_; uint8_t v_isShared_3215_; uint8_t v_isSharedCheck_3221_; 
v_val_3212_ = lean_ctor_get(v_____do__lift_3209_, 0);
v_isSharedCheck_3221_ = !lean_is_exclusive(v_____do__lift_3209_);
if (v_isSharedCheck_3221_ == 0)
{
v___x_3214_ = v_____do__lift_3209_;
v_isShared_3215_ = v_isSharedCheck_3221_;
goto v_resetjp_3213_;
}
else
{
lean_inc(v_val_3212_);
lean_dec(v_____do__lift_3209_);
v___x_3214_ = lean_box(0);
v_isShared_3215_ = v_isSharedCheck_3221_;
goto v_resetjp_3213_;
}
v_resetjp_3213_:
{
lean_object* v___x_3216_; lean_object* v___x_3218_; 
v___x_3216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3216_, 0, v_val_3212_);
if (v_isShared_3215_ == 0)
{
lean_ctor_set(v___x_3214_, 0, v___x_3216_);
v___x_3218_ = v___x_3214_;
goto v_reusejp_3217_;
}
else
{
lean_object* v_reuseFailAlloc_3220_; 
v_reuseFailAlloc_3220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3220_, 0, v___x_3216_);
v___x_3218_ = v_reuseFailAlloc_3220_;
goto v_reusejp_3217_;
}
v_reusejp_3217_:
{
lean_object* v___x_3219_; 
v___x_3219_ = lean_apply_2(v_toPure_3208_, lean_box(0), v___x_3218_);
return v___x_3219_;
}
}
}
else
{
lean_object* v___x_3210_; lean_object* v___x_3211_; 
v___x_3210_ = lean_box(0);
v___x_3211_ = lean_apply_2(v_toPure_3208_, lean_box(0), v___x_3210_);
return v___x_3211_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__3(lean_object* v_toPure_3222_, lean_object* v___x_3223_, lean_object* v_____do__lift_3224_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3224_))
{
lean_object* v_val_3226_; lean_object* v_fst_3227_; lean_object* v___x_3228_; 
lean_dec(v___x_3223_);
v_val_3226_ = lean_ctor_get(v_____do__lift_3224_, 0);
lean_inc(v_val_3226_);
lean_dec_ref_known(v_____do__lift_3224_, 1);
v_fst_3227_ = lean_ctor_get(v_val_3226_, 0);
lean_inc(v_fst_3227_);
lean_dec(v_val_3226_);
v___x_3228_ = lean_apply_2(v_toPure_3222_, lean_box(0), v_fst_3227_);
return v___x_3228_;
}
else
{
lean_object* v___x_3225_; 
v___x_3225_ = lean_apply_2(v_toPure_3222_, lean_box(0), v___x_3223_);
return v___x_3225_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__4(lean_object* v_toPure_3229_, lean_object* v_recur_3230_, lean_object* v_it_3231_, lean_object* v_____do__lift_3232_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3232_))
{
lean_object* v_val_3235_; lean_object* v___x_3237_; uint8_t v_isShared_3238_; uint8_t v_isSharedCheck_3246_; 
v_val_3235_ = lean_ctor_get(v_____do__lift_3232_, 0);
v_isSharedCheck_3246_ = !lean_is_exclusive(v_____do__lift_3232_);
if (v_isSharedCheck_3246_ == 0)
{
v___x_3237_ = v_____do__lift_3232_;
v_isShared_3238_ = v_isSharedCheck_3246_;
goto v_resetjp_3236_;
}
else
{
lean_inc(v_val_3235_);
lean_dec(v_____do__lift_3232_);
v___x_3237_ = lean_box(0);
v_isShared_3238_ = v_isSharedCheck_3246_;
goto v_resetjp_3236_;
}
v_resetjp_3236_:
{
if (lean_obj_tag(v_val_3235_) == 0)
{
lean_object* v_a_3239_; lean_object* v___x_3241_; 
lean_dec(v_it_3231_);
lean_dec(v_recur_3230_);
v_a_3239_ = lean_ctor_get(v_val_3235_, 0);
lean_inc(v_a_3239_);
lean_dec_ref_known(v_val_3235_, 1);
if (v_isShared_3238_ == 0)
{
lean_ctor_set(v___x_3237_, 0, v_a_3239_);
v___x_3241_ = v___x_3237_;
goto v_reusejp_3240_;
}
else
{
lean_object* v_reuseFailAlloc_3243_; 
v_reuseFailAlloc_3243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3243_, 0, v_a_3239_);
v___x_3241_ = v_reuseFailAlloc_3243_;
goto v_reusejp_3240_;
}
v_reusejp_3240_:
{
lean_object* v___x_3242_; 
v___x_3242_ = lean_apply_2(v_toPure_3229_, lean_box(0), v___x_3241_);
return v___x_3242_;
}
}
else
{
lean_object* v_a_3244_; lean_object* v___x_3245_; 
lean_del_object(v___x_3237_);
lean_dec(v_toPure_3229_);
v_a_3244_ = lean_ctor_get(v_val_3235_, 0);
lean_inc(v_a_3244_);
lean_dec_ref_known(v_val_3235_, 1);
v___x_3245_ = lean_apply_4(v_recur_3230_, v_it_3231_, v_a_3244_, lean_box(0), lean_box(0));
return v___x_3245_;
}
}
}
else
{
lean_object* v___x_3233_; lean_object* v___x_3234_; 
lean_dec(v_it_3231_);
lean_dec(v_recur_3230_);
v___x_3233_ = lean_box(0);
v___x_3234_ = lean_apply_2(v_toPure_3229_, lean_box(0), v___x_3233_);
return v___x_3234_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__5(lean_object* v_toPure_3247_, lean_object* v___x_3248_, lean_object* v___x_3249_, lean_object* v_____do__lift_3250_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3250_))
{
lean_object* v_val_3253_; lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3284_; 
v_val_3253_ = lean_ctor_get(v_____do__lift_3250_, 0);
v_isSharedCheck_3284_ = !lean_is_exclusive(v_____do__lift_3250_);
if (v_isSharedCheck_3284_ == 0)
{
v___x_3255_ = v_____do__lift_3250_;
v_isShared_3256_ = v_isSharedCheck_3284_;
goto v_resetjp_3254_;
}
else
{
lean_inc(v_val_3253_);
lean_dec(v_____do__lift_3250_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3284_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
if (lean_obj_tag(v_val_3253_) == 0)
{
lean_object* v_a_3257_; lean_object* v___x_3259_; uint8_t v_isShared_3260_; uint8_t v_isSharedCheck_3270_; 
lean_dec(v___x_3249_);
v_a_3257_ = lean_ctor_get(v_val_3253_, 0);
v_isSharedCheck_3270_ = !lean_is_exclusive(v_val_3253_);
if (v_isSharedCheck_3270_ == 0)
{
v___x_3259_ = v_val_3253_;
v_isShared_3260_ = v_isSharedCheck_3270_;
goto v_resetjp_3258_;
}
else
{
lean_inc(v_a_3257_);
lean_dec(v_val_3253_);
v___x_3259_ = lean_box(0);
v_isShared_3260_ = v_isSharedCheck_3270_;
goto v_resetjp_3258_;
}
v_resetjp_3258_:
{
lean_object* v___x_3262_; 
if (v_isShared_3256_ == 0)
{
lean_ctor_set(v___x_3255_, 0, v_a_3257_);
v___x_3262_ = v___x_3255_;
goto v_reusejp_3261_;
}
else
{
lean_object* v_reuseFailAlloc_3269_; 
v_reuseFailAlloc_3269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3269_, 0, v_a_3257_);
v___x_3262_ = v_reuseFailAlloc_3269_;
goto v_reusejp_3261_;
}
v_reusejp_3261_:
{
lean_object* v___x_3263_; lean_object* v___x_3265_; 
v___x_3263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3263_, 0, v___x_3262_);
lean_ctor_set(v___x_3263_, 1, v___x_3248_);
if (v_isShared_3260_ == 0)
{
lean_ctor_set(v___x_3259_, 0, v___x_3263_);
v___x_3265_ = v___x_3259_;
goto v_reusejp_3264_;
}
else
{
lean_object* v_reuseFailAlloc_3268_; 
v_reuseFailAlloc_3268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3268_, 0, v___x_3263_);
v___x_3265_ = v_reuseFailAlloc_3268_;
goto v_reusejp_3264_;
}
v_reusejp_3264_:
{
lean_object* v___x_3266_; lean_object* v___x_3267_; 
v___x_3266_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3266_, 0, v___x_3265_);
v___x_3267_ = lean_apply_2(v_toPure_3247_, lean_box(0), v___x_3266_);
return v___x_3267_;
}
}
}
}
else
{
lean_object* v___x_3272_; uint8_t v_isShared_3273_; uint8_t v_isSharedCheck_3282_; 
v_isSharedCheck_3282_ = !lean_is_exclusive(v_val_3253_);
if (v_isSharedCheck_3282_ == 0)
{
lean_object* v_unused_3283_; 
v_unused_3283_ = lean_ctor_get(v_val_3253_, 0);
lean_dec(v_unused_3283_);
v___x_3272_ = v_val_3253_;
v_isShared_3273_ = v_isSharedCheck_3282_;
goto v_resetjp_3271_;
}
else
{
lean_dec(v_val_3253_);
v___x_3272_ = lean_box(0);
v_isShared_3273_ = v_isSharedCheck_3282_;
goto v_resetjp_3271_;
}
v_resetjp_3271_:
{
lean_object* v___x_3274_; lean_object* v___x_3276_; 
v___x_3274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3274_, 0, v___x_3249_);
lean_ctor_set(v___x_3274_, 1, v___x_3248_);
if (v_isShared_3273_ == 0)
{
lean_ctor_set(v___x_3272_, 0, v___x_3274_);
v___x_3276_ = v___x_3272_;
goto v_reusejp_3275_;
}
else
{
lean_object* v_reuseFailAlloc_3281_; 
v_reuseFailAlloc_3281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3281_, 0, v___x_3274_);
v___x_3276_ = v_reuseFailAlloc_3281_;
goto v_reusejp_3275_;
}
v_reusejp_3275_:
{
lean_object* v___x_3278_; 
if (v_isShared_3256_ == 0)
{
lean_ctor_set(v___x_3255_, 0, v___x_3276_);
v___x_3278_ = v___x_3255_;
goto v_reusejp_3277_;
}
else
{
lean_object* v_reuseFailAlloc_3280_; 
v_reuseFailAlloc_3280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3280_, 0, v___x_3276_);
v___x_3278_ = v_reuseFailAlloc_3280_;
goto v_reusejp_3277_;
}
v_reusejp_3277_:
{
lean_object* v___x_3279_; 
v___x_3279_ = lean_apply_2(v_toPure_3247_, lean_box(0), v___x_3278_);
return v___x_3279_;
}
}
}
}
}
}
else
{
lean_object* v___x_3251_; lean_object* v___x_3252_; 
lean_dec(v___x_3249_);
lean_dec(v___x_3248_);
v___x_3251_ = lean_box(0);
v___x_3252_ = lean_apply_2(v_toPure_3247_, lean_box(0), v___x_3251_);
return v___x_3252_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6(lean_object* v_toPure_3285_, lean_object* v___x_3286_, lean_object* v_inst_3287_, lean_object* v_inst_3288_, lean_object* v_inst_3289_, lean_object* v_inst_3290_, lean_object* v_inst_3291_, lean_object* v_inst_3292_, lean_object* v_n_u2080_3293_, lean_object* v_filter_3294_, lean_object* v_view_x3f_3295_, lean_object* v_toBind_3296_, lean_object* v___f_3297_, lean_object* v___f_3298_, lean_object* v___f_3299_, lean_object* v___x_3300_, lean_object* v_it_3301_, lean_object* v_acc_3302_, lean_object* v_hP_3303_, lean_object* v_recur_3304_){
_start:
{
lean_object* v_it_3306_; lean_object* v_out_3307_; 
switch(lean_obj_tag(v_it_3301_))
{
case 0:
{
lean_object* v___x_3318_; lean_object* v___x_3319_; 
lean_dec(v_recur_3304_);
lean_dec(v___x_3300_);
lean_dec(v___f_3299_);
lean_dec(v___f_3298_);
lean_dec(v___f_3297_);
lean_dec(v_toBind_3296_);
lean_dec(v_view_x3f_3295_);
lean_dec(v_filter_3294_);
lean_dec(v_n_u2080_3293_);
lean_dec(v_inst_3292_);
lean_dec_ref(v_inst_3291_);
lean_dec_ref(v_inst_3290_);
lean_dec_ref(v_inst_3289_);
lean_dec_ref(v_inst_3288_);
lean_dec_ref(v_inst_3287_);
lean_dec(v___x_3286_);
v___x_3318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3318_, 0, v_acc_3302_);
v___x_3319_ = lean_apply_2(v_toPure_3285_, lean_box(0), v___x_3318_);
return v___x_3319_;
}
case 1:
{
lean_object* v_pre_3320_; lean_object* v_str_3321_; lean_object* v___x_3322_; 
v_pre_3320_ = lean_ctor_get(v_it_3301_, 0);
lean_inc(v_pre_3320_);
v_str_3321_ = lean_ctor_get(v_it_3301_, 1);
lean_inc_ref(v_str_3321_);
lean_dec_ref_known(v_it_3301_, 2);
v___x_3322_ = l_Lean_Name_str___override(v___x_3300_, v_str_3321_);
v_it_3306_ = v_pre_3320_;
v_out_3307_ = v___x_3322_;
goto v___jp_3305_;
}
case 2:
{
lean_object* v_pre_3323_; lean_object* v_i_3324_; lean_object* v___x_3325_; 
v_pre_3323_ = lean_ctor_get(v_it_3301_, 0);
lean_inc(v_pre_3323_);
v_i_3324_ = lean_ctor_get(v_it_3301_, 1);
lean_inc(v_i_3324_);
lean_dec_ref_known(v_it_3301_, 2);
v___x_3325_ = l_Lean_Name_num___override(v___x_3300_, v_i_3324_);
v_it_3306_ = v_pre_3323_;
v_out_3307_ = v___x_3325_;
goto v___jp_3305_;
}
default: LEAN_UNREACHABLE();
}
v___jp_3305_:
{
lean_object* v_snd_3308_; lean_object* v___f_3309_; lean_object* v___x_3310_; lean_object* v___f_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; 
v_snd_3308_ = lean_ctor_get(v_acc_3302_, 1);
lean_inc(v_snd_3308_);
lean_dec_ref(v_acc_3302_);
lean_inc(v_toPure_3285_);
v___f_3309_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__4), 4, 3);
lean_closure_set(v___f_3309_, 0, v_toPure_3285_);
lean_closure_set(v___f_3309_, 1, v_recur_3304_);
lean_closure_set(v___f_3309_, 2, v_it_3306_);
v___x_3310_ = l_Lean_Name_appendCore(v_out_3307_, v_snd_3308_);
lean_dec(v_out_3307_);
lean_inc(v___x_3310_);
v___f_3311_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__5), 4, 3);
lean_closure_set(v___f_3311_, 0, v_toPure_3285_);
lean_closure_set(v___f_3311_, 1, v___x_3310_);
lean_closure_set(v___f_3311_, 2, v___x_3286_);
v___x_3312_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3287_, v_inst_3288_, v_inst_3289_, v_inst_3290_, v_inst_3291_, v_inst_3292_, v_n_u2080_3293_, v_filter_3294_, v_view_x3f_3295_, v___x_3310_);
lean_inc_n(v_toBind_3296_, 4);
v___x_3313_ = lean_apply_4(v_toBind_3296_, lean_box(0), lean_box(0), v___x_3312_, v___f_3297_);
v___x_3314_ = lean_apply_4(v_toBind_3296_, lean_box(0), lean_box(0), v___x_3313_, v___f_3298_);
v___x_3315_ = lean_apply_4(v_toBind_3296_, lean_box(0), lean_box(0), v___x_3314_, v___f_3311_);
v___x_3316_ = lean_apply_4(v_toBind_3296_, lean_box(0), lean_box(0), v___x_3315_, v___f_3299_);
v___x_3317_ = lean_apply_4(v_toBind_3296_, lean_box(0), lean_box(0), v___x_3316_, v___f_3309_);
return v___x_3317_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_toPure_3326_ = _args[0];
lean_object* v___x_3327_ = _args[1];
lean_object* v_inst_3328_ = _args[2];
lean_object* v_inst_3329_ = _args[3];
lean_object* v_inst_3330_ = _args[4];
lean_object* v_inst_3331_ = _args[5];
lean_object* v_inst_3332_ = _args[6];
lean_object* v_inst_3333_ = _args[7];
lean_object* v_n_u2080_3334_ = _args[8];
lean_object* v_filter_3335_ = _args[9];
lean_object* v_view_x3f_3336_ = _args[10];
lean_object* v_toBind_3337_ = _args[11];
lean_object* v___f_3338_ = _args[12];
lean_object* v___f_3339_ = _args[13];
lean_object* v___f_3340_ = _args[14];
lean_object* v___x_3341_ = _args[15];
lean_object* v_it_3342_ = _args[16];
lean_object* v_acc_3343_ = _args[17];
lean_object* v_hP_3344_ = _args[18];
lean_object* v_recur_3345_ = _args[19];
_start:
{
lean_object* v_res_3346_; 
v_res_3346_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6(v_toPure_3326_, v___x_3327_, v_inst_3328_, v_inst_3329_, v_inst_3330_, v_inst_3331_, v_inst_3332_, v_inst_3333_, v_n_u2080_3334_, v_filter_3335_, v_view_x3f_3336_, v_toBind_3337_, v___f_3338_, v___f_3339_, v___f_3340_, v___x_3341_, v_it_3342_, v_acc_3343_, v_hP_3344_, v_recur_3345_);
return v_res_3346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7(lean_object* v_toPure_3350_, lean_object* v_n_3351_, lean_object* v_inst_3352_, lean_object* v_inst_3353_, lean_object* v_inst_3354_, lean_object* v_inst_3355_, lean_object* v_inst_3356_, lean_object* v_inst_3357_, lean_object* v_n_u2080_3358_, lean_object* v_filter_3359_, lean_object* v_view_x3f_3360_, lean_object* v_toBind_3361_, lean_object* v___f_3362_, lean_object* v___f_3363_, lean_object* v___f_3364_, lean_object* v_____do__lift_3365_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3365_))
{
lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v___f_3372_; lean_object* v___f_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; 
v___x_3368_ = l_Lean_privateToUserName(v_n_3351_);
v___x_3369_ = lean_box(0);
v___x_3370_ = l_Lean_Name_revIter(v___x_3368_);
lean_dec(v___x_3368_);
v___x_3371_ = lean_box(0);
lean_inc(v_toPure_3350_);
v___f_3372_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3372_, 0, v_toPure_3350_);
lean_closure_set(v___f_3372_, 1, v___x_3371_);
lean_inc(v_toBind_3361_);
v___f_3373_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6___boxed), 20, 16);
lean_closure_set(v___f_3373_, 0, v_toPure_3350_);
lean_closure_set(v___f_3373_, 1, v___x_3371_);
lean_closure_set(v___f_3373_, 2, v_inst_3352_);
lean_closure_set(v___f_3373_, 3, v_inst_3353_);
lean_closure_set(v___f_3373_, 4, v_inst_3354_);
lean_closure_set(v___f_3373_, 5, v_inst_3355_);
lean_closure_set(v___f_3373_, 6, v_inst_3356_);
lean_closure_set(v___f_3373_, 7, v_inst_3357_);
lean_closure_set(v___f_3373_, 8, v_n_u2080_3358_);
lean_closure_set(v___f_3373_, 9, v_filter_3359_);
lean_closure_set(v___f_3373_, 10, v_view_x3f_3360_);
lean_closure_set(v___f_3373_, 11, v_toBind_3361_);
lean_closure_set(v___f_3373_, 12, v___f_3362_);
lean_closure_set(v___f_3373_, 13, v___f_3363_);
lean_closure_set(v___f_3373_, 14, v___f_3364_);
lean_closure_set(v___f_3373_, 15, v___x_3369_);
v___x_3374_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___closed__0));
v___x_3375_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_3373_, v___x_3370_, v___x_3374_, lean_box(0));
v___x_3376_ = lean_apply_4(v_toBind_3361_, lean_box(0), lean_box(0), v___x_3375_, v___f_3372_);
return v___x_3376_;
}
else
{
lean_object* v___x_3366_; lean_object* v___x_3367_; 
lean_dec(v___f_3364_);
lean_dec(v___f_3363_);
lean_dec(v___f_3362_);
lean_dec(v_toBind_3361_);
lean_dec(v_view_x3f_3360_);
lean_dec(v_filter_3359_);
lean_dec(v_n_u2080_3358_);
lean_dec(v_inst_3357_);
lean_dec_ref(v_inst_3356_);
lean_dec_ref(v_inst_3355_);
lean_dec_ref(v_inst_3354_);
lean_dec_ref(v_inst_3353_);
lean_dec_ref(v_inst_3352_);
lean_dec(v_n_3351_);
v___x_3366_ = lean_box(0);
v___x_3367_ = lean_apply_2(v_toPure_3350_, lean_box(0), v___x_3366_);
return v___x_3367_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___boxed(lean_object* v_toPure_3377_, lean_object* v_n_3378_, lean_object* v_inst_3379_, lean_object* v_inst_3380_, lean_object* v_inst_3381_, lean_object* v_inst_3382_, lean_object* v_inst_3383_, lean_object* v_inst_3384_, lean_object* v_n_u2080_3385_, lean_object* v_filter_3386_, lean_object* v_view_x3f_3387_, lean_object* v_toBind_3388_, lean_object* v___f_3389_, lean_object* v___f_3390_, lean_object* v___f_3391_, lean_object* v_____do__lift_3392_){
_start:
{
lean_object* v_res_3393_; 
v_res_3393_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7(v_toPure_3377_, v_n_3378_, v_inst_3379_, v_inst_3380_, v_inst_3381_, v_inst_3382_, v_inst_3383_, v_inst_3384_, v_n_u2080_3385_, v_filter_3386_, v_view_x3f_3387_, v_toBind_3388_, v___f_3389_, v___f_3390_, v___f_3391_, v_____do__lift_3392_);
lean_dec(v_____do__lift_3392_);
return v_res_3393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(lean_object* v_inst_3394_, lean_object* v_inst_3395_, lean_object* v_inst_3396_, lean_object* v_inst_3397_, lean_object* v_inst_3398_, lean_object* v_inst_3399_, lean_object* v_n_u2080_3400_, lean_object* v_filter_3401_, lean_object* v_view_x3f_3402_, lean_object* v_n_3403_){
_start:
{
lean_object* v___y_3405_; uint8_t v___x_3414_; 
v___x_3414_ = l_Lean_Name_hasMacroScopes(v_n_3403_);
if (v___x_3414_ == 0)
{
lean_object* v_toApplicative_3415_; lean_object* v_toPure_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; 
v_toApplicative_3415_ = lean_ctor_get(v_inst_3394_, 0);
v_toPure_3416_ = lean_ctor_get(v_toApplicative_3415_, 1);
v___x_3417_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
lean_inc(v_toPure_3416_);
v___x_3418_ = lean_apply_2(v_toPure_3416_, lean_box(0), v___x_3417_);
v___y_3405_ = v___x_3418_;
goto v___jp_3404_;
}
else
{
lean_object* v_toApplicative_3419_; lean_object* v_toPure_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; 
v_toApplicative_3419_ = lean_ctor_get(v_inst_3394_, 0);
v_toPure_3420_ = lean_ctor_get(v_toApplicative_3419_, 1);
v___x_3421_ = lean_box(0);
lean_inc(v_toPure_3420_);
v___x_3422_ = lean_apply_2(v_toPure_3420_, lean_box(0), v___x_3421_);
v___y_3405_ = v___x_3422_;
goto v___jp_3404_;
}
v___jp_3404_:
{
lean_object* v_toApplicative_3406_; lean_object* v_toBind_3407_; lean_object* v_toPure_3408_; lean_object* v___f_3409_; lean_object* v___f_3410_; lean_object* v___f_3411_; lean_object* v___f_3412_; lean_object* v___x_3413_; 
v_toApplicative_3406_ = lean_ctor_get(v_inst_3394_, 0);
v_toBind_3407_ = lean_ctor_get(v_inst_3394_, 1);
lean_inc_n(v_toBind_3407_, 2);
v_toPure_3408_ = lean_ctor_get(v_toApplicative_3406_, 1);
lean_inc_n(v_toPure_3408_, 4);
v___f_3409_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3409_, 0, v_toPure_3408_);
v___f_3410_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1), 2, 1);
lean_closure_set(v___f_3410_, 0, v_toPure_3408_);
v___f_3411_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3411_, 0, v_toPure_3408_);
v___f_3412_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___boxed), 16, 15);
lean_closure_set(v___f_3412_, 0, v_toPure_3408_);
lean_closure_set(v___f_3412_, 1, v_n_3403_);
lean_closure_set(v___f_3412_, 2, v_inst_3394_);
lean_closure_set(v___f_3412_, 3, v_inst_3395_);
lean_closure_set(v___f_3412_, 4, v_inst_3396_);
lean_closure_set(v___f_3412_, 5, v_inst_3397_);
lean_closure_set(v___f_3412_, 6, v_inst_3398_);
lean_closure_set(v___f_3412_, 7, v_inst_3399_);
lean_closure_set(v___f_3412_, 8, v_n_u2080_3400_);
lean_closure_set(v___f_3412_, 9, v_filter_3401_);
lean_closure_set(v___f_3412_, 10, v_view_x3f_3402_);
lean_closure_set(v___f_3412_, 11, v_toBind_3407_);
lean_closure_set(v___f_3412_, 12, v___f_3411_);
lean_closure_set(v___f_3412_, 13, v___f_3410_);
lean_closure_set(v___f_3412_, 14, v___f_3409_);
v___x_3413_ = lean_apply_4(v_toBind_3407_, lean_box(0), lean_box(0), v___y_3405_, v___f_3412_);
return v___x_3413_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore(lean_object* v_m_3423_, lean_object* v_inst_3424_, lean_object* v_inst_3425_, lean_object* v_inst_3426_, lean_object* v_inst_3427_, lean_object* v_inst_3428_, lean_object* v_inst_3429_, lean_object* v_n_u2080_3430_, lean_object* v_filter_3431_, lean_object* v_view_x3f_3432_, lean_object* v_n_3433_){
_start:
{
lean_object* v___x_3434_; 
v___x_3434_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(v_inst_3424_, v_inst_3425_, v_inst_3426_, v_inst_3427_, v_inst_3428_, v_inst_3429_, v_n_u2080_3430_, v_filter_3431_, v_view_x3f_3432_, v_n_3433_);
return v___x_3434_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0(lean_object* v_n_u2081_3435_, lean_object* v_x1_3436_, lean_object* v_x2_3437_){
_start:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; uint8_t v___x_3440_; 
v___x_3438_ = l_Lean_Name_getPrefix(v_x2_3437_);
v___x_3439_ = l_Lean_Name_getPrefix(v_n_u2081_3435_);
v___x_3440_ = l_Lean_Name_isPrefixOf(v___x_3438_, v___x_3439_);
lean_dec(v___x_3439_);
lean_dec(v___x_3438_);
if (v___x_3440_ == 0)
{
lean_dec(v_x2_3437_);
return v_x1_3436_;
}
else
{
lean_object* v___x_3441_; 
v___x_3441_ = lean_array_push(v_x1_3436_, v_x2_3437_);
return v___x_3441_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0___boxed(lean_object* v_n_u2081_3442_, lean_object* v_x1_3443_, lean_object* v_x2_3444_){
_start:
{
lean_object* v_res_3445_; 
v_res_3445_ = l_Lean_unresolveNameGlobal_x3f___redArg___lam__0(v_n_u2081_3442_, v_x1_3443_, v_x2_3444_);
lean_dec(v_n_u2081_3442_);
return v_res_3445_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__1(lean_object* v_view_3446_, lean_object* v_n_u2081_3447_, lean_object* v_inst_3448_, lean_object* v_inst_3449_, lean_object* v_inst_3450_, lean_object* v_inst_3451_, lean_object* v_inst_3452_, lean_object* v_inst_3453_, lean_object* v_n_u2080_3454_, lean_object* v_filter_3455_, lean_object* v_toPure_3456_, lean_object* v_____do__lift_3457_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3457_))
{
lean_object* v___x_3462_; 
lean_dec(v_filter_3455_);
lean_dec(v_n_u2080_3454_);
lean_dec(v_inst_3453_);
lean_dec_ref(v_inst_3452_);
lean_dec_ref(v_inst_3451_);
lean_dec_ref(v_inst_3450_);
lean_dec_ref(v_inst_3449_);
lean_dec_ref(v_inst_3448_);
lean_dec(v_n_u2081_3447_);
lean_dec_ref(v_view_3446_);
v___x_3462_ = lean_apply_2(v_toPure_3456_, lean_box(0), v_____do__lift_3457_);
return v___x_3462_;
}
else
{
lean_object* v___x_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; 
lean_dec(v_toPure_3456_);
v___x_3458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3458_, 0, v_view_3446_);
v___x_3459_ = l_Lean_rootNamespace;
v___x_3460_ = l_Lean_Name_append(v___x_3459_, v_n_u2081_3447_);
v___x_3461_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(v_inst_3448_, v_inst_3449_, v_inst_3450_, v_inst_3451_, v_inst_3452_, v_inst_3453_, v_n_u2080_3454_, v_filter_3455_, v___x_3458_, v___x_3460_);
return v___x_3461_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2(lean_object* v_toPure_3463_, lean_object* v_inst_3464_, lean_object* v_inst_3465_, lean_object* v_inst_3466_, lean_object* v_inst_3467_, lean_object* v_inst_3468_, lean_object* v_inst_3469_, lean_object* v_n_u2080_3470_, lean_object* v_filter_3471_, lean_object* v___x_3472_, lean_object* v_toBind_3473_, lean_object* v___f_3474_, uint8_t v_allowHorizAliases_3475_, lean_object* v___f_3476_, lean_object* v_____do__lift_3477_){
_start:
{
lean_object* v_aliases_3479_; 
if (!lean_is_scalar(v_____do__lift_3477_))
{
lean_object* v_val_3487_; lean_object* v___x_3488_; lean_object* v___x_3489_; 
lean_dec(v_toPure_3463_);
v_val_3487_ = lean_ctor_get(v_____do__lift_3477_, 0);
lean_inc(v_n_u2080_3470_);
v___x_3488_ = l_Lean_getRevAliases(v_val_3487_, v_n_u2080_3470_);
v___x_3489_ = lean_array_mk(v___x_3488_);
if (v_allowHorizAliases_3475_ == 0)
{
lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; uint8_t v___x_3494_; 
v___x_3490_ = lean_unsigned_to_nat(0u);
v___x_3491_ = lean_array_get_size(v___x_3489_);
v___x_3492_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
v___x_3493_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9));
v___x_3494_ = lean_nat_dec_lt(v___x_3490_, v___x_3491_);
if (v___x_3494_ == 0)
{
lean_dec_ref(v___x_3489_);
lean_dec_ref(v___f_3476_);
v_aliases_3479_ = v___x_3492_;
goto v___jp_3478_;
}
else
{
size_t v___x_3495_; size_t v___x_3496_; lean_object* v___x_3497_; 
v___x_3495_ = ((size_t)0ULL);
v___x_3496_ = lean_usize_of_nat(v___x_3491_);
v___x_3497_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3493_, v___f_3476_, v___x_3489_, v___x_3495_, v___x_3496_, v___x_3492_);
v_aliases_3479_ = v___x_3497_;
goto v___jp_3478_;
}
}
else
{
lean_dec_ref(v___f_3476_);
v_aliases_3479_ = v___x_3489_;
goto v___jp_3478_;
}
}
else
{
lean_object* v___x_3485_; lean_object* v___x_3486_; 
lean_dec_ref(v___f_3476_);
lean_dec(v___f_3474_);
lean_dec(v_toBind_3473_);
lean_dec_ref(v___x_3472_);
lean_dec(v_filter_3471_);
lean_dec(v_n_u2080_3470_);
lean_dec(v_inst_3469_);
lean_dec_ref(v_inst_3468_);
lean_dec_ref(v_inst_3467_);
lean_dec_ref(v_inst_3466_);
lean_dec_ref(v_inst_3465_);
lean_dec_ref(v_inst_3464_);
v___x_3485_ = lean_box(0);
v___x_3486_ = lean_apply_2(v_toPure_3463_, lean_box(0), v___x_3485_);
return v___x_3486_;
}
v___jp_3478_:
{
lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; 
v___x_3480_ = lean_box(0);
v___x_3481_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore), 11, 10);
lean_closure_set(v___x_3481_, 0, lean_box(0));
lean_closure_set(v___x_3481_, 1, v_inst_3464_);
lean_closure_set(v___x_3481_, 2, v_inst_3465_);
lean_closure_set(v___x_3481_, 3, v_inst_3466_);
lean_closure_set(v___x_3481_, 4, v_inst_3467_);
lean_closure_set(v___x_3481_, 5, v_inst_3468_);
lean_closure_set(v___x_3481_, 6, v_inst_3469_);
lean_closure_set(v___x_3481_, 7, v_n_u2080_3470_);
lean_closure_set(v___x_3481_, 8, v_filter_3471_);
lean_closure_set(v___x_3481_, 9, v___x_3480_);
v___x_3482_ = lean_unsigned_to_nat(0u);
v___x_3483_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_box(0), lean_box(0), lean_box(0), v___x_3472_, v___x_3481_, v_aliases_3479_, v___x_3482_);
v___x_3484_ = lean_apply_4(v_toBind_3473_, lean_box(0), lean_box(0), v___x_3483_, v___f_3474_);
return v___x_3484_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2___boxed(lean_object* v_toPure_3498_, lean_object* v_inst_3499_, lean_object* v_inst_3500_, lean_object* v_inst_3501_, lean_object* v_inst_3502_, lean_object* v_inst_3503_, lean_object* v_inst_3504_, lean_object* v_n_u2080_3505_, lean_object* v_filter_3506_, lean_object* v___x_3507_, lean_object* v_toBind_3508_, lean_object* v___f_3509_, lean_object* v_allowHorizAliases_3510_, lean_object* v___f_3511_, lean_object* v_____do__lift_3512_){
_start:
{
uint8_t v_allowHorizAliases_boxed_3513_; lean_object* v_res_3514_; 
v_allowHorizAliases_boxed_3513_ = lean_unbox(v_allowHorizAliases_3510_);
v_res_3514_ = l_Lean_unresolveNameGlobal_x3f___redArg___lam__2(v_toPure_3498_, v_inst_3499_, v_inst_3500_, v_inst_3501_, v_inst_3502_, v_inst_3503_, v_inst_3504_, v_n_u2080_3505_, v_filter_3506_, v___x_3507_, v_toBind_3508_, v___f_3509_, v_allowHorizAliases_boxed_3513_, v___f_3511_, v_____do__lift_3512_);
lean_dec(v_____do__lift_3512_);
return v_res_3514_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__3(lean_object* v_toPure_3515_, lean_object* v_____do__lift_3516_){
_start:
{
lean_object* v___x_3517_; lean_object* v___x_3518_; 
v___x_3517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3517_, 0, v_____do__lift_3516_);
v___x_3518_ = lean_apply_2(v_toPure_3515_, lean_box(0), v___x_3517_);
return v___x_3518_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__4(lean_object* v_n_u2081_3519_, lean_object* v_inst_3520_, lean_object* v_inst_3521_, lean_object* v_inst_3522_, lean_object* v_inst_3523_, lean_object* v_inst_3524_, lean_object* v_inst_3525_, lean_object* v_n_u2080_3526_, lean_object* v_filter_3527_, lean_object* v___x_3528_, lean_object* v_toPure_3529_, lean_object* v_____do__lift_3530_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3530_))
{
lean_object* v___x_3534_; 
lean_dec(v___x_3528_);
lean_dec(v_filter_3527_);
lean_dec(v_n_u2080_3526_);
lean_dec(v_inst_3525_);
lean_dec_ref(v_inst_3524_);
lean_dec_ref(v_inst_3523_);
lean_dec_ref(v_inst_3522_);
lean_dec_ref(v_inst_3521_);
lean_dec_ref(v_inst_3520_);
lean_dec(v_n_u2081_3519_);
v___x_3534_ = lean_apply_2(v_toPure_3529_, lean_box(0), v_____do__lift_3530_);
return v___x_3534_;
}
else
{
lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; 
lean_dec(v_toPure_3529_);
v___x_3531_ = l_Lean_rootNamespace;
v___x_3532_ = l_Lean_Name_append(v___x_3531_, v_n_u2081_3519_);
v___x_3533_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3520_, v_inst_3521_, v_inst_3522_, v_inst_3523_, v_inst_3524_, v_inst_3525_, v_n_u2080_3526_, v_filter_3527_, v___x_3528_, v___x_3532_);
return v___x_3533_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg(lean_object* v_inst_3535_, lean_object* v_inst_3536_, lean_object* v_inst_3537_, lean_object* v_inst_3538_, lean_object* v_inst_3539_, lean_object* v_inst_3540_, lean_object* v_n_u2080_3541_, uint8_t v_fullNames_3542_, uint8_t v_allowHorizAliases_3543_, lean_object* v_filter_3544_){
_start:
{
lean_object* v_view_3545_; lean_object* v_name_3546_; lean_object* v_n_u2081_3547_; lean_object* v___x_3548_; 
lean_inc(v_n_u2080_3541_);
v_view_3545_ = l_Lean_extractMacroScopes(v_n_u2080_3541_);
v_name_3546_ = lean_ctor_get(v_view_3545_, 0);
lean_inc(v_name_3546_);
v_n_u2081_3547_ = l_Lean_privateToUserName(v_name_3546_);
lean_inc_ref(v_inst_3535_);
v___x_3548_ = l_OptionT_instAlternative___redArg(v_inst_3535_);
if (v_fullNames_3542_ == 0)
{
lean_object* v_toApplicative_3549_; lean_object* v_getEnv_3550_; lean_object* v_toBind_3551_; lean_object* v_toPure_3552_; lean_object* v___f_3553_; lean_object* v___f_3554_; lean_object* v___x_3555_; lean_object* v___f_3556_; lean_object* v___f_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; 
v_toApplicative_3549_ = lean_ctor_get(v_inst_3535_, 0);
v_getEnv_3550_ = lean_ctor_get(v_inst_3537_, 0);
lean_inc(v_getEnv_3550_);
v_toBind_3551_ = lean_ctor_get(v_inst_3535_, 1);
lean_inc_n(v_toBind_3551_, 3);
v_toPure_3552_ = lean_ctor_get(v_toApplicative_3549_, 1);
lean_inc_n(v_toPure_3552_, 3);
lean_inc(v_n_u2081_3547_);
v___f_3553_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3553_, 0, v_n_u2081_3547_);
lean_inc(v_filter_3544_);
lean_inc(v_n_u2080_3541_);
lean_inc(v_inst_3540_);
lean_inc_ref(v_inst_3539_);
lean_inc_ref(v_inst_3538_);
lean_inc_ref(v_inst_3537_);
lean_inc_ref(v_inst_3536_);
lean_inc_ref(v_inst_3535_);
v___f_3554_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__1), 12, 11);
lean_closure_set(v___f_3554_, 0, v_view_3545_);
lean_closure_set(v___f_3554_, 1, v_n_u2081_3547_);
lean_closure_set(v___f_3554_, 2, v_inst_3535_);
lean_closure_set(v___f_3554_, 3, v_inst_3536_);
lean_closure_set(v___f_3554_, 4, v_inst_3537_);
lean_closure_set(v___f_3554_, 5, v_inst_3538_);
lean_closure_set(v___f_3554_, 6, v_inst_3539_);
lean_closure_set(v___f_3554_, 7, v_inst_3540_);
lean_closure_set(v___f_3554_, 8, v_n_u2080_3541_);
lean_closure_set(v___f_3554_, 9, v_filter_3544_);
lean_closure_set(v___f_3554_, 10, v_toPure_3552_);
v___x_3555_ = lean_box(v_allowHorizAliases_3543_);
v___f_3556_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__2___boxed), 15, 14);
lean_closure_set(v___f_3556_, 0, v_toPure_3552_);
lean_closure_set(v___f_3556_, 1, v_inst_3535_);
lean_closure_set(v___f_3556_, 2, v_inst_3536_);
lean_closure_set(v___f_3556_, 3, v_inst_3537_);
lean_closure_set(v___f_3556_, 4, v_inst_3538_);
lean_closure_set(v___f_3556_, 5, v_inst_3539_);
lean_closure_set(v___f_3556_, 6, v_inst_3540_);
lean_closure_set(v___f_3556_, 7, v_n_u2080_3541_);
lean_closure_set(v___f_3556_, 8, v_filter_3544_);
lean_closure_set(v___f_3556_, 9, v___x_3548_);
lean_closure_set(v___f_3556_, 10, v_toBind_3551_);
lean_closure_set(v___f_3556_, 11, v___f_3554_);
lean_closure_set(v___f_3556_, 12, v___x_3555_);
lean_closure_set(v___f_3556_, 13, v___f_3553_);
v___f_3557_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3557_, 0, v_toPure_3552_);
v___x_3558_ = lean_apply_4(v_toBind_3551_, lean_box(0), lean_box(0), v_getEnv_3550_, v___f_3557_);
v___x_3559_ = lean_apply_4(v_toBind_3551_, lean_box(0), lean_box(0), v___x_3558_, v___f_3556_);
return v___x_3559_;
}
else
{
lean_object* v_toApplicative_3560_; lean_object* v_toBind_3561_; lean_object* v_toPure_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___f_3565_; lean_object* v___x_3566_; 
lean_dec_ref(v___x_3548_);
v_toApplicative_3560_ = lean_ctor_get(v_inst_3535_, 0);
v_toBind_3561_ = lean_ctor_get(v_inst_3535_, 1);
lean_inc(v_toBind_3561_);
v_toPure_3562_ = lean_ctor_get(v_toApplicative_3560_, 1);
lean_inc(v_toPure_3562_);
v___x_3563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3563_, 0, v_view_3545_);
lean_inc(v_n_u2081_3547_);
lean_inc_ref(v___x_3563_);
lean_inc(v_filter_3544_);
lean_inc(v_n_u2080_3541_);
lean_inc(v_inst_3540_);
lean_inc_ref(v_inst_3539_);
lean_inc_ref(v_inst_3538_);
lean_inc_ref(v_inst_3537_);
lean_inc_ref(v_inst_3536_);
lean_inc_ref(v_inst_3535_);
v___x_3564_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3535_, v_inst_3536_, v_inst_3537_, v_inst_3538_, v_inst_3539_, v_inst_3540_, v_n_u2080_3541_, v_filter_3544_, v___x_3563_, v_n_u2081_3547_);
v___f_3565_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__4), 12, 11);
lean_closure_set(v___f_3565_, 0, v_n_u2081_3547_);
lean_closure_set(v___f_3565_, 1, v_inst_3535_);
lean_closure_set(v___f_3565_, 2, v_inst_3536_);
lean_closure_set(v___f_3565_, 3, v_inst_3537_);
lean_closure_set(v___f_3565_, 4, v_inst_3538_);
lean_closure_set(v___f_3565_, 5, v_inst_3539_);
lean_closure_set(v___f_3565_, 6, v_inst_3540_);
lean_closure_set(v___f_3565_, 7, v_n_u2080_3541_);
lean_closure_set(v___f_3565_, 8, v_filter_3544_);
lean_closure_set(v___f_3565_, 9, v___x_3563_);
lean_closure_set(v___f_3565_, 10, v_toPure_3562_);
v___x_3566_ = lean_apply_4(v_toBind_3561_, lean_box(0), lean_box(0), v___x_3564_, v___f_3565_);
return v___x_3566_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___boxed(lean_object* v_inst_3567_, lean_object* v_inst_3568_, lean_object* v_inst_3569_, lean_object* v_inst_3570_, lean_object* v_inst_3571_, lean_object* v_inst_3572_, lean_object* v_n_u2080_3573_, lean_object* v_fullNames_3574_, lean_object* v_allowHorizAliases_3575_, lean_object* v_filter_3576_){
_start:
{
uint8_t v_fullNames_boxed_3577_; uint8_t v_allowHorizAliases_boxed_3578_; lean_object* v_res_3579_; 
v_fullNames_boxed_3577_ = lean_unbox(v_fullNames_3574_);
v_allowHorizAliases_boxed_3578_ = lean_unbox(v_allowHorizAliases_3575_);
v_res_3579_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3567_, v_inst_3568_, v_inst_3569_, v_inst_3570_, v_inst_3571_, v_inst_3572_, v_n_u2080_3573_, v_fullNames_boxed_3577_, v_allowHorizAliases_boxed_3578_, v_filter_3576_);
return v_res_3579_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f(lean_object* v_m_3580_, lean_object* v_inst_3581_, lean_object* v_inst_3582_, lean_object* v_inst_3583_, lean_object* v_inst_3584_, lean_object* v_inst_3585_, lean_object* v_inst_3586_, lean_object* v_n_u2080_3587_, uint8_t v_fullNames_3588_, uint8_t v_allowHorizAliases_3589_, lean_object* v_filter_3590_){
_start:
{
lean_object* v___x_3591_; 
v___x_3591_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3581_, v_inst_3582_, v_inst_3583_, v_inst_3584_, v_inst_3585_, v_inst_3586_, v_n_u2080_3587_, v_fullNames_3588_, v_allowHorizAliases_3589_, v_filter_3590_);
return v___x_3591_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___boxed(lean_object* v_m_3592_, lean_object* v_inst_3593_, lean_object* v_inst_3594_, lean_object* v_inst_3595_, lean_object* v_inst_3596_, lean_object* v_inst_3597_, lean_object* v_inst_3598_, lean_object* v_n_u2080_3599_, lean_object* v_fullNames_3600_, lean_object* v_allowHorizAliases_3601_, lean_object* v_filter_3602_){
_start:
{
uint8_t v_fullNames_boxed_3603_; uint8_t v_allowHorizAliases_boxed_3604_; lean_object* v_res_3605_; 
v_fullNames_boxed_3603_ = lean_unbox(v_fullNames_3600_);
v_allowHorizAliases_boxed_3604_ = lean_unbox(v_allowHorizAliases_3601_);
v_res_3605_ = l_Lean_unresolveNameGlobal_x3f(v_m_3592_, v_inst_3593_, v_inst_3594_, v_inst_3595_, v_inst_3596_, v_inst_3597_, v_inst_3598_, v_n_u2080_3599_, v_fullNames_boxed_3603_, v_allowHorizAliases_boxed_3604_, v_filter_3602_);
return v_res_3605_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___lam__0(lean_object* v_toPure_3606_, lean_object* v_n_u2080_3607_, lean_object* v_n_x3f_3608_){
_start:
{
if (!lean_is_scalar(v_n_x3f_3608_))
{
lean_object* v_val_3610_; lean_object* v___x_3611_; 
lean_dec(v_n_u2080_3607_);
v_val_3610_ = lean_ctor_get(v_n_x3f_3608_, 0);
lean_inc(v_val_3610_);
lean_dec_ref_known(v_n_x3f_3608_, 1);
v___x_3611_ = lean_apply_2(v_toPure_3606_, lean_box(0), v_val_3610_);
return v___x_3611_;
}
else
{
lean_object* v___x_3609_; 
v___x_3609_ = lean_apply_2(v_toPure_3606_, lean_box(0), v_n_u2080_3607_);
return v___x_3609_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg(lean_object* v_inst_3612_, lean_object* v_inst_3613_, lean_object* v_inst_3614_, lean_object* v_inst_3615_, lean_object* v_inst_3616_, lean_object* v_inst_3617_, lean_object* v_n_u2080_3618_, uint8_t v_fullNames_3619_, uint8_t v_allowHorizAliases_3620_, lean_object* v_filter_3621_){
_start:
{
lean_object* v_toApplicative_3622_; lean_object* v_toBind_3623_; lean_object* v_toPure_3624_; lean_object* v___x_3625_; lean_object* v___f_3626_; lean_object* v___x_3627_; 
v_toApplicative_3622_ = lean_ctor_get(v_inst_3612_, 0);
v_toBind_3623_ = lean_ctor_get(v_inst_3612_, 1);
lean_inc(v_toBind_3623_);
v_toPure_3624_ = lean_ctor_get(v_toApplicative_3622_, 1);
lean_inc(v_toPure_3624_);
lean_inc(v_n_u2080_3618_);
v___x_3625_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3612_, v_inst_3613_, v_inst_3614_, v_inst_3615_, v_inst_3616_, v_inst_3617_, v_n_u2080_3618_, v_fullNames_3619_, v_allowHorizAliases_3620_, v_filter_3621_);
v___f_3626_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3626_, 0, v_toPure_3624_);
lean_closure_set(v___f_3626_, 1, v_n_u2080_3618_);
v___x_3627_ = lean_apply_4(v_toBind_3623_, lean_box(0), lean_box(0), v___x_3625_, v___f_3626_);
return v___x_3627_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___boxed(lean_object* v_inst_3628_, lean_object* v_inst_3629_, lean_object* v_inst_3630_, lean_object* v_inst_3631_, lean_object* v_inst_3632_, lean_object* v_inst_3633_, lean_object* v_n_u2080_3634_, lean_object* v_fullNames_3635_, lean_object* v_allowHorizAliases_3636_, lean_object* v_filter_3637_){
_start:
{
uint8_t v_fullNames_boxed_3638_; uint8_t v_allowHorizAliases_boxed_3639_; lean_object* v_res_3640_; 
v_fullNames_boxed_3638_ = lean_unbox(v_fullNames_3635_);
v_allowHorizAliases_boxed_3639_ = lean_unbox(v_allowHorizAliases_3636_);
v_res_3640_ = l_Lean_unresolveNameGlobal___redArg(v_inst_3628_, v_inst_3629_, v_inst_3630_, v_inst_3631_, v_inst_3632_, v_inst_3633_, v_n_u2080_3634_, v_fullNames_boxed_3638_, v_allowHorizAliases_boxed_3639_, v_filter_3637_);
return v_res_3640_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal(lean_object* v_m_3641_, lean_object* v_inst_3642_, lean_object* v_inst_3643_, lean_object* v_inst_3644_, lean_object* v_inst_3645_, lean_object* v_inst_3646_, lean_object* v_inst_3647_, lean_object* v_n_u2080_3648_, uint8_t v_fullNames_3649_, uint8_t v_allowHorizAliases_3650_, lean_object* v_filter_3651_){
_start:
{
lean_object* v___x_3652_; 
v___x_3652_ = l_Lean_unresolveNameGlobal___redArg(v_inst_3642_, v_inst_3643_, v_inst_3644_, v_inst_3645_, v_inst_3646_, v_inst_3647_, v_n_u2080_3648_, v_fullNames_3649_, v_allowHorizAliases_3650_, v_filter_3651_);
return v___x_3652_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___boxed(lean_object* v_m_3653_, lean_object* v_inst_3654_, lean_object* v_inst_3655_, lean_object* v_inst_3656_, lean_object* v_inst_3657_, lean_object* v_inst_3658_, lean_object* v_inst_3659_, lean_object* v_n_u2080_3660_, lean_object* v_fullNames_3661_, lean_object* v_allowHorizAliases_3662_, lean_object* v_filter_3663_){
_start:
{
uint8_t v_fullNames_boxed_3664_; uint8_t v_allowHorizAliases_boxed_3665_; lean_object* v_res_3666_; 
v_fullNames_boxed_3664_ = lean_unbox(v_fullNames_3661_);
v_allowHorizAliases_boxed_3665_ = lean_unbox(v_allowHorizAliases_3662_);
v_res_3666_ = l_Lean_unresolveNameGlobal(v_m_3653_, v_inst_3654_, v_inst_3655_, v_inst_3656_, v_inst_3657_, v_inst_3658_, v_inst_3659_, v_n_u2080_3660_, v_fullNames_boxed_3664_, v_allowHorizAliases_boxed_3665_, v_filter_3663_);
return v_res_3666_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0(lean_object* v_toFunctor_3668_, lean_object* v_inst_3669_, lean_object* v_inst_3670_, lean_object* v_inst_3671_, lean_object* v_inst_3672_, lean_object* v_inst_3673_, lean_object* v_inst_3674_, lean_object* v_inst_3675_, lean_object* v_n_3676_){
_start:
{
lean_object* v_map_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; 
v_map_3677_ = lean_ctor_get(v_toFunctor_3668_, 0);
lean_inc(v_map_3677_);
lean_dec_ref(v_toFunctor_3668_);
v___x_3678_ = ((lean_object*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0___closed__0));
v___x_3679_ = l_Lean_resolveLocalName___redArg(v_inst_3669_, v_inst_3670_, v_inst_3671_, v_inst_3672_, v_inst_3673_, v_inst_3674_, v_inst_3675_, v_n_3676_);
v___x_3680_ = lean_apply_4(v_map_3677_, lean_box(0), lean_box(0), v___x_3678_, v___x_3679_);
return v___x_3680_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(lean_object* v_inst_3681_, lean_object* v_inst_3682_, lean_object* v_inst_3683_, lean_object* v_inst_3684_, lean_object* v_inst_3685_, lean_object* v_inst_3686_, lean_object* v_inst_3687_, lean_object* v_n_u2080_3688_, uint8_t v_fullNames_3689_){
_start:
{
lean_object* v_toApplicative_3690_; lean_object* v_toFunctor_3691_; uint8_t v___x_3692_; lean_object* v___f_3693_; lean_object* v___x_3694_; 
v_toApplicative_3690_ = lean_ctor_get(v_inst_3681_, 0);
v_toFunctor_3691_ = lean_ctor_get(v_toApplicative_3690_, 0);
v___x_3692_ = 0;
lean_inc(v_inst_3686_);
lean_inc_ref(v_inst_3685_);
lean_inc_ref(v_inst_3684_);
lean_inc_ref(v_inst_3683_);
lean_inc_ref(v_inst_3682_);
lean_inc_ref(v_inst_3681_);
lean_inc_ref(v_toFunctor_3691_);
v___f_3693_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0), 9, 8);
lean_closure_set(v___f_3693_, 0, v_toFunctor_3691_);
lean_closure_set(v___f_3693_, 1, v_inst_3681_);
lean_closure_set(v___f_3693_, 2, v_inst_3682_);
lean_closure_set(v___f_3693_, 3, v_inst_3683_);
lean_closure_set(v___f_3693_, 4, v_inst_3684_);
lean_closure_set(v___f_3693_, 5, v_inst_3685_);
lean_closure_set(v___f_3693_, 6, v_inst_3686_);
lean_closure_set(v___f_3693_, 7, v_inst_3687_);
v___x_3694_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3681_, v_inst_3682_, v_inst_3683_, v_inst_3684_, v_inst_3685_, v_inst_3686_, v_n_u2080_3688_, v_fullNames_3689_, v___x_3692_, v___f_3693_);
return v___x_3694_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___boxed(lean_object* v_inst_3695_, lean_object* v_inst_3696_, lean_object* v_inst_3697_, lean_object* v_inst_3698_, lean_object* v_inst_3699_, lean_object* v_inst_3700_, lean_object* v_inst_3701_, lean_object* v_n_u2080_3702_, lean_object* v_fullNames_3703_){
_start:
{
uint8_t v_fullNames_boxed_3704_; lean_object* v_res_3705_; 
v_fullNames_boxed_3704_ = lean_unbox(v_fullNames_3703_);
v_res_3705_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3695_, v_inst_3696_, v_inst_3697_, v_inst_3698_, v_inst_3699_, v_inst_3700_, v_inst_3701_, v_n_u2080_3702_, v_fullNames_boxed_3704_);
return v_res_3705_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f(lean_object* v_m_3706_, lean_object* v_inst_3707_, lean_object* v_inst_3708_, lean_object* v_inst_3709_, lean_object* v_inst_3710_, lean_object* v_inst_3711_, lean_object* v_inst_3712_, lean_object* v_inst_3713_, lean_object* v_n_u2080_3714_, uint8_t v_fullNames_3715_){
_start:
{
lean_object* v___x_3716_; 
v___x_3716_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3707_, v_inst_3708_, v_inst_3709_, v_inst_3710_, v_inst_3711_, v_inst_3712_, v_inst_3713_, v_n_u2080_3714_, v_fullNames_3715_);
return v___x_3716_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___boxed(lean_object* v_m_3717_, lean_object* v_inst_3718_, lean_object* v_inst_3719_, lean_object* v_inst_3720_, lean_object* v_inst_3721_, lean_object* v_inst_3722_, lean_object* v_inst_3723_, lean_object* v_inst_3724_, lean_object* v_n_u2080_3725_, lean_object* v_fullNames_3726_){
_start:
{
uint8_t v_fullNames_boxed_3727_; lean_object* v_res_3728_; 
v_fullNames_boxed_3727_ = lean_unbox(v_fullNames_3726_);
v_res_3728_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f(v_m_3717_, v_inst_3718_, v_inst_3719_, v_inst_3720_, v_inst_3721_, v_inst_3722_, v_inst_3723_, v_inst_3724_, v_n_u2080_3725_, v_fullNames_boxed_3727_);
return v_res_3728_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg(lean_object* v_inst_3729_, lean_object* v_inst_3730_, lean_object* v_inst_3731_, lean_object* v_inst_3732_, lean_object* v_inst_3733_, lean_object* v_inst_3734_, lean_object* v_inst_3735_, lean_object* v_n_u2080_3736_, uint8_t v_fullNames_3737_){
_start:
{
lean_object* v_toApplicative_3738_; lean_object* v_toBind_3739_; lean_object* v_toPure_3740_; lean_object* v___x_3741_; lean_object* v___f_3742_; lean_object* v___x_3743_; 
v_toApplicative_3738_ = lean_ctor_get(v_inst_3729_, 0);
v_toBind_3739_ = lean_ctor_get(v_inst_3729_, 1);
lean_inc(v_toBind_3739_);
v_toPure_3740_ = lean_ctor_get(v_toApplicative_3738_, 1);
lean_inc(v_toPure_3740_);
lean_inc(v_n_u2080_3736_);
v___x_3741_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3729_, v_inst_3730_, v_inst_3731_, v_inst_3732_, v_inst_3733_, v_inst_3734_, v_inst_3735_, v_n_u2080_3736_, v_fullNames_3737_);
v___f_3742_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3742_, 0, v_toPure_3740_);
lean_closure_set(v___f_3742_, 1, v_n_u2080_3736_);
v___x_3743_ = lean_apply_4(v_toBind_3739_, lean_box(0), lean_box(0), v___x_3741_, v___f_3742_);
return v___x_3743_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg___boxed(lean_object* v_inst_3744_, lean_object* v_inst_3745_, lean_object* v_inst_3746_, lean_object* v_inst_3747_, lean_object* v_inst_3748_, lean_object* v_inst_3749_, lean_object* v_inst_3750_, lean_object* v_n_u2080_3751_, lean_object* v_fullNames_3752_){
_start:
{
uint8_t v_fullNames_boxed_3753_; lean_object* v_res_3754_; 
v_fullNames_boxed_3753_ = lean_unbox(v_fullNames_3752_);
v_res_3754_ = l_Lean_unresolveNameGlobalAvoidingLocals___redArg(v_inst_3744_, v_inst_3745_, v_inst_3746_, v_inst_3747_, v_inst_3748_, v_inst_3749_, v_inst_3750_, v_n_u2080_3751_, v_fullNames_boxed_3753_);
return v_res_3754_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals(lean_object* v_m_3755_, lean_object* v_inst_3756_, lean_object* v_inst_3757_, lean_object* v_inst_3758_, lean_object* v_inst_3759_, lean_object* v_inst_3760_, lean_object* v_inst_3761_, lean_object* v_inst_3762_, lean_object* v_n_u2080_3763_, uint8_t v_fullNames_3764_){
_start:
{
lean_object* v___x_3765_; 
v___x_3765_ = l_Lean_unresolveNameGlobalAvoidingLocals___redArg(v_inst_3756_, v_inst_3757_, v_inst_3758_, v_inst_3759_, v_inst_3760_, v_inst_3761_, v_inst_3762_, v_n_u2080_3763_, v_fullNames_3764_);
return v___x_3765_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___boxed(lean_object* v_m_3766_, lean_object* v_inst_3767_, lean_object* v_inst_3768_, lean_object* v_inst_3769_, lean_object* v_inst_3770_, lean_object* v_inst_3771_, lean_object* v_inst_3772_, lean_object* v_inst_3773_, lean_object* v_n_u2080_3774_, lean_object* v_fullNames_3775_){
_start:
{
uint8_t v_fullNames_boxed_3776_; lean_object* v_res_3777_; 
v_fullNames_boxed_3776_ = lean_unbox(v_fullNames_3775_);
v_res_3777_ = l_Lean_unresolveNameGlobalAvoidingLocals(v_m_3766_, v_inst_3767_, v_inst_3768_, v_inst_3769_, v_inst_3770_, v_inst_3771_, v_inst_3772_, v_inst_3773_, v_n_u2080_3774_, v_fullNames_boxed_3776_);
return v_res_3777_;
}
}
lean_object* runtime_initialize_Lean_Modifiers(uint8_t builtin);
lean_object* runtime_initialize_Lean_Exception(uint8_t builtin);
lean_object* runtime_initialize_Lean_Namespace(uint8_t builtin);
lean_object* runtime_initialize_Lean_Log(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_ResolveName(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Modifiers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Exception(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Namespace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_aliasExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_aliasExtension);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_ResolveName_backward_privateInPublic = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_ResolveName_backward_privateInPublic);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_ResolveName_backward_privateInPublic_warn = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_ResolveName_backward_privateInPublic_warn);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_ResolveName(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Modifiers(uint8_t builtin);
lean_object* initialize_Lean_Exception(uint8_t builtin);
lean_object* initialize_Lean_Namespace(uint8_t builtin);
lean_object* initialize_Lean_Log(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_ResolveName(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Modifiers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Exception(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Namespace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ResolveName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_ResolveName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_ResolveName(builtin);
}
#ifdef __cplusplus
}
#endif
